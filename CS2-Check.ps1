# CS2-Check | Windows PowerShell 5.1 or PowerShell 7 on Windows
# Run normally, or paste the whole file into an interactive PowerShell window.
# No elevation, installer, policy changes, networking, process stops or reboot.
# Writes a single text report in TEMP and opens it with Windows Notepad.
& {
    $Days = 30
    $now = Get-Date
    $since = $now.AddDays(-$Days)
    $lines = New-Object 'System.Collections.Generic.List[string]'
    $notes = New-Object 'System.Collections.Generic.List[string]'
    $items = New-Object 'System.Collections.Generic.List[object]'
    $ErrorActionPreference = 'Stop'

    function Line([string]$s) { $lines.Add($s) }
    function Note([string]$s) { if (-not $notes.Contains($s)) { $notes.Add($s) } }
    function Value($v) {
        if ($null -eq $v -or [string]::IsNullOrWhiteSpace([string]$v)) { return 'unknown' }
        return (([string]$v -replace '\s+', ' ').Trim())
    }
    function Stamp($v) {
        if ($null -eq $v) { return 'unknown' }
        try {
            if (($v -is [long] -or $v -is [uint64]) -and $v -gt 0) {
                $d = [datetime]::FromFileTimeUtc([long]$v)
            } else { $d = [datetime]$v }
            if ($d.Year -lt 1980) { return 'unknown' }
            if ($d.Kind -eq [DateTimeKind]::Utc) { $d = $d.ToLocalTime() }
            return $d.ToString('yyyy-MM-dd HH:mm:ss')
        } catch { return 'unknown' }
    }
    function GiB($b) {
        if ($null -eq $b) { return 'unknown' }
        return ('{0:0.0} GiB' -f ([double]$b / 1GB))
    }
    function Hardware([string]$cls, [string]$filter = '') {
        try {
            $p = @{ClassName=$cls; OperationTimeoutSec=12; ErrorAction='Stop'}
            if ($filter) { $p.Filter = $filter }
            Get-CimInstance @p
        } catch { Note "Could not read $cls." }
    }
    function Evidence($when,[string]$kind,[string]$detail) {
        if ($null -ne $when -and $when -ge $since) {
            $items.Add([pscustomobject]@{When=[datetime]$when; Kind=$kind; Detail=$detail})
        }
    }
    function EventFields($eventRecord) {
        $fields = @{}
        try {
            $doc = [xml]$eventRecord.ToXml()
            $n = 0
            foreach ($node in $doc.Event.EventData.Data) {
                if ($node -is [System.Xml.XmlElement]) {
                    $key = $node.GetAttribute('Name')
                    if ($key) { $fields[$key] = $node.InnerText }
                    $fields["_$n"] = $node.InnerText
                } else { $fields["_$n"] = [string]$node }
                $n++
            }
        } catch { Note 'Some event fields were unavailable.' }
        return $fields
    }
    function ReadEvents([string]$log,[string]$query,[int]$limit,[string]$label) {
        $ms = [int64]($Days * 86400000.0)
        $xpath = "*[System[TimeCreated[timediff(@SystemTime) <= $ms] and ($query)]]"
        try {
            $result = @(Get-WinEvent -LogName $log -FilterXPath $xpath -MaxEvents $limit -ErrorAction Stop)
            if ($result.Count -eq $limit) { Note "$label reached the $limit record limit. Older entries may be missing." }
            $result
        } catch {
            if ($_.FullyQualifiedErrorId -notlike 'NoMatchingEventsFound*') {
                Note "$label could not be queried. It may be missing, disabled or restricted."
            }
        }
    }
    # Keep only short fields, never whole event messages, command lines or user paths.
    function Token($v) {
        $s = [string]$v
        if ($s -match '^[a-zA-Z0-9_.+(): -]{1,96}$') { return $s }
        return '?'
    }
    function Leaf($path) { return (Token (([string]$path -split '[\\/]')[-1])) }

    Write-Host 'Reading PC and display information...'
    Line 'CS2 | Windows diagnostic report'
    Line "Local time $(Stamp $now)  |  UTC offset $($now.ToString('zzz'))  |  History from $(Stamp $since)"
    Line 'Live values reflect collection time, not conditions during an earlier match.'
    Line ''
    Line 'PC AND STORAGE'
    $os = Hardware 'Win32_OperatingSystem'
    $pc = Hardware 'Win32_ComputerSystem'
    $board = Hardware 'Win32_BaseBoard' | Select-Object -First 1
    $bios = Hardware 'Win32_BIOS' | Select-Object -First 1
    Line "Windows  $(Value $os.Caption) $($os.Version) | build $(Value $os.BuildNumber) | last boot $(Stamp $os.LastBootUpTime)"
    Line "System   $(Value $pc.Manufacturer) $(Value $pc.Model)"
    Line "Board    $(Value $board.Manufacturer) $(Value $board.Product) | BIOS $(Value $bios.SMBIOSBIOSVersion) $(Stamp $bios.ReleaseDate)"
    foreach ($cpu in (Hardware 'Win32_Processor')) {
        Line "CPU      $(Value $cpu.Name) | $($cpu.NumberOfCores) cores / $($cpu.NumberOfLogicalProcessors) threads"
    }
    Line "RAM      $(GiB $pc.TotalPhysicalMemory) usable"
    if ($os) { Line "Free RAM $(GiB ([double]$os.FreePhysicalMemory * 1KB)) now" }
    foreach ($mem in (Hardware 'Win32_PhysicalMemory')) {
        Line "Module   $(GiB $mem.Capacity) | configured speed $(Value $mem.ConfiguredClockSpeed) (SMBIOS)"
    }
    $fixed = @(Hardware 'Win32_LogicalDisk' 'DriveType=3')
    foreach ($disk in $fixed) { Line "$($disk.DeviceID)       $(GiB $disk.FreeSpace) free of $(GiB $disk.Size)" }

    Line ''
    Line 'DISPLAY ADAPTERS AND DRIVERS'
    Line 'Package date is supplied by the driver INF. Device install/update is the last Windows device installation.'
    $gpus = @(Hardware 'Win32_VideoController')
    $gpuIDs = @{}
    if (-not $gpus.Count) { Line 'No display adapter information available.' }
    foreach ($gpu in $gpus) {
        $instance = $gpu.PNPDeviceID
        $reg = $null
        $props = @{}
        if ($instance) {
            $gpuIDs[$instance] = $gpu.Name
            try {
                $key = (Get-ItemProperty -LiteralPath "HKLM:\SYSTEM\CurrentControlSet\Enum\$instance" -Name Driver).Driver
                if ($key -match '^\{[0-9a-f-]+\}\\[0-9]+$') {
                    $reg = Get-ItemProperty -LiteralPath "HKLM:\SYSTEM\CurrentControlSet\Control\Class\$key"
                }
            } catch { Note 'Some display registry metadata was inaccessible.' }
            foreach ($keyName in @('DEVPKEY_Device_InstallDate','DEVPKEY_Device_FirstInstallDate')) {
                try {
                    $prop = Get-PnpDeviceProperty -InstanceId $instance -KeyName $keyName -ErrorAction Stop
                    $props[$keyName] = $prop.Data
                } catch { Note 'Some adapter installation properties are unavailable. Check the GPU configuration records below.' }
            }
            try {
                $keys = @('DEVPKEY_Device_DriverProvider','DEVPKEY_Device_DriverInfPath')
                foreach ($prop in (Get-PnpDeviceProperty -InstanceId $instance -KeyName $keys -ErrorAction Stop)) {
                    $props[$prop.KeyName] = $prop.Data
                }
            } catch { Note 'Some driver metadata was unavailable. Using registry values where possible.' }
        }
        $provider = $props['DEVPKEY_Device_DriverProvider']
        if (-not $provider) { $provider = $reg.ProviderName }
        $inf = $props['DEVPKEY_Device_DriverInfPath']
        if (-not $inf) { $inf = $reg.InfPath }
        $package = $reg.DriverDate
        if (-not $package -and $gpu.DriverDate) {
            try { $package = ([datetime]$gpu.DriverDate).ToUniversalTime().ToString('yyyy-MM-dd') } catch {}
        }
        # AdapterRAM is a 32-bit field and can truncate modern VRAM capacities.
        $memory = 'not reported'
        try {
            $bytes = $reg.'HardwareInformation.qwMemorySize'
            if ($bytes -is [byte[]]) { $bytes = [BitConverter]::ToUInt64($bytes,0) }
            if ([double]$bytes -gt 0) { $memory = GiB $bytes }
        } catch {}
        Line ''
        Line "GPU      $(Value $gpu.Name) | adapter memory (driver reported) $memory"
        Line "Driver   $(Value $provider) $(Value $gpu.DriverVersion) | INF $(Value $inf) | package date $(Value $package)"
        Line "Device install/update   $(Stamp $props['DEVPKEY_Device_InstallDate'])"
        Line "Device first installed  $(Stamp $props['DEVPKEY_Device_FirstInstallDate'])"
        Line "Status   $(Value $gpu.Status) | device problem code $(Value $gpu.ConfigManagerErrorCode)"
        if ($gpu.CurrentHorizontalResolution) {
            Line "Display  $($gpu.CurrentHorizontalResolution) x $($gpu.CurrentVerticalResolution) | reported refresh $(Value $gpu.CurrentRefreshRate) Hz"
        }
    }
    if ($gpus.Name -match 'NVIDIA') {
        # Only query a locally installed NVIDIA utility at its normal absolute path.
        $smi = @("$env:SystemRoot\System32\nvidia-smi.exe","$env:ProgramFiles\NVIDIA Corporation\NVSMI\nvidia-smi.exe") |
            Where-Object { Test-Path -LiteralPath $_ -PathType Leaf -ErrorAction SilentlyContinue } | Select-Object -First 1
        if ($smi) {
            try {
                $readings = & $smi '--query-gpu=name,driver_version,memory.total,temperature.gpu,utilization.gpu' '--format=csv,noheader' 2>$null
                if ($LASTEXITCODE -eq 0 -and $readings) {
                    Line 'NVIDIA   model, NVIDIA driver, VRAM, current temperature, current utilization'
                    foreach ($reading in $readings) { Line "         $reading" }
                } else { Note 'NVIDIA live readings were unavailable.' }
            } catch { Note 'NVIDIA live readings were unavailable.' }
        } else { Note 'NVIDIA utility not found in its standard locations. Using Windows driver data.' }
    }

    Write-Host 'Checking Windows records for game errors, driver resets and system events...'
    $configs = ReadEvents 'Microsoft-Windows-Kernel-PnP/Configuration' 'EventID=400' 500 'Device configuration log'
    foreach ($ev in $configs) {
        $f = EventFields $ev
        $instance = [string]$f.DeviceInstanceId
        if ($instance -and $gpuIDs.ContainsKey($instance)) {
            Evidence $ev.TimeCreated 'GPU config' "$($gpuIDs[$instance]) configured | $(Token $f.DriverVersion) $(Leaf $f.DriverName) | PnP 400"
        }
    }
    $apps = ReadEvents 'Application' 'EventID=1000 or EventID=1001 or EventID=1002' 1500 'Application errors'
    foreach ($ev in $apps) {
        if ($ev.ProviderName -notin @('Application Error','Application Hang','Windows Error Reporting')) { continue }
        $f = EventFields $ev
        $t = $ev.TimeCreated
        if ($ev.Id -eq 1001) {
            if ($f.EventName -in @('LiveKernelEvent','BlueScreen')) {
                Evidence $t 'Kernel report' "$(Token $f.EventName) code=$(Token $f.P1) | WER 1001"
            } elseif ($f.P1 -match '^(cs2|steam)\.exe$') {
                $kind = if ($f.P1 -ieq 'cs2.exe') { 'CS2 WER' } else { 'Steam' }
                $detail = "$(Token $f.P1) $(Token $f.EventName) | WER 1001"
                if ($f.EventName -match '^(APPCRASH|BEX|BEX64)$') { $detail += " | module=$(Leaf $f.P4) code=$(Token $f.P7)" }
                Evidence $t $kind $detail
            }
        } else {
            $app = $f.AppName
            if (-not $app) { $app = $f._0 }
            if ($app -notmatch '^(cs2|steam)\.exe$') { continue }
            $kind = if ($app -ieq 'cs2.exe') { 'CS2' } else { 'Steam' }
            if ($ev.Id -eq 1002) {
                Evidence $t $kind "$app hang | Application Hang 1002"
            } else {
                $module = $f.ModuleName
                if (-not $module) { $module = $f._3 }
                $code = $f.ExceptionCode
                if (-not $code) { $code = $f._6 }
                Evidence $t $kind "$app crash | version=$(Token $f.AppVersion) module=$(Leaf $module) moduleVersion=$(Token $f.ModuleVersion) exception=$(Token $code) | Application Error 1000"
            }
        }
    }
    $systemQuery = 'EventID=41 or EventID=42 or EventID=6008 or EventID=1074 or EventID=1001 or EventID=2004 or EventID=12 or EventID=4101 or EventID=86'
    foreach ($ev in (ReadEvents 'System' $systemQuery 800 'Power, startup and system events')) {
        $t = $ev.TimeCreated
        $src = $ev.ProviderName
        $f = EventFields $ev
        switch ("$src/$($ev.Id)") {
            'Microsoft-Windows-Kernel-Power/41' {
                Evidence $t 'Power' "Started after an unclean shutdown | Kernel-Power 41 bugcheck (decimal)=$(Token $f.BugcheckCode)"
            }
            'Microsoft-Windows-Kernel-Power/42' { Evidence $t 'Sleep' 'Entering sleep | Kernel-Power 42' }
            'Microsoft-Windows-Kernel-Power/86' { Evidence $t 'Power' 'Critical thermal shutdown reported | Kernel-Power 86' }
            'Microsoft-Windows-Kernel-General/12' { Evidence $t 'Boot' 'Operating system started | Kernel-General 12' }
            'EventLog/6008' { Evidence $t 'Power' 'Previous shutdown was unexpected | EventLog 6008' }
            'User32/1074' { Evidence $t 'Power' 'Shutdown or restart requested | User32 1074' }
            'Microsoft-Windows-WER-SystemErrorReporting/1001' {
                $stop = [regex]::Match([string]$f.param1,'(?i)0x[0-9a-f]+').Value
                Evidence $t 'Bugcheck' "Windows bugcheck report $(Token $stop) | System 1001"
            }
            'Microsoft-Windows-Resource-Exhaustion-Detector/2004' { Evidence $t 'Memory' 'Low virtual memory | Resource-Exhaustion-Detector 2004' }
            'Display/4101' { Evidence $t 'Display' "Display driver stopped responding and recovered | $(Token $f._0) | Display 4101" }
        }
    }
    $graphicsQuery = "(Level=1 or Level=2 or Level=3) and (Provider[@Name='nvlddmkm'] or Provider[@Name='amdkmdag'] or Provider[@Name='amdwddmg'] or Provider[@Name='igfx'] or Provider[@Name='igfxn'] or Provider[@Name='Microsoft-Windows-DxgKrnl'])"
    foreach ($ev in (ReadEvents 'System' $graphicsQuery 250 'Graphics driver warnings')) {
        Evidence $ev.TimeCreated 'Graphics' "$($ev.ProviderName) event $($ev.Id) | level $($ev.Level)"
    }
    foreach ($ev in (ReadEvents 'System' "Provider[@Name='Microsoft-Windows-WHEA-Logger']" 250 'Hardware records')) {
        $f = EventFields $ev
        $info = "WHEA-Logger $($ev.Id) | level $($ev.Level)"
        foreach ($key in @('ErrorSource','ErrorType','ApicId','VendorID','DeviceID')) {
            if ($f[$key]) { $info += " $key=$(Token $f[$key])" }
        }
        Evidence $ev.TimeCreated 'Hardware' $info
    }
    $ioQuery = '(Level=1 or Level=2 or Level=3) and (EventID=7 or EventID=11 or EventID=51 or EventID=55 or EventID=129 or EventID=153 or EventID=157)'
    foreach ($ev in (ReadEvents 'System' $ioQuery 300 'Storage warnings')) {
        if ($ev.ProviderName -match '^(disk|storahci|stornvme|storport|iaStor\w*|Ntfs|Microsoft-Windows-(Ntfs|StorPort|StorNVMe))$') {
            Evidence $ev.TimeCreated 'Storage' "$($ev.ProviderName) event $($ev.Id) | level $($ev.Level)"
        }
    }

    Write-Host 'Checking dump timestamps and CS2 update counters...'
    # Do not open memory dumps or enumerate the game directory recursively.
    function DumpTimes($folder,$pattern,$kind,$label) {
        try {
            $entries = Get-ChildItem -LiteralPath $folder -File -Filter '*.dmp' -ErrorAction Stop
            foreach ($entry in $entries) {
                if ($entry.Name -match $pattern) { Evidence $entry.LastWriteTime $kind "$label | last written (contents not read)" }
            }
        } catch {
            if ($_.CategoryInfo.Category -ne 'ObjectNotFound') { Note "$label folder could not be checked." }
        }
    }
    DumpTimes "$env:LOCALAPPDATA\CrashDumps" '^cs2[._-]' 'CS2 dump' 'Local CS2 dump'
    DumpTimes "$env:SystemRoot\Minidump" '.' 'Windows dump' 'Windows minidump'
    DumpTimes "$env:SystemRoot\LiveKernelReports\WATCHDOG" '.' 'Windows dump' 'WATCHDOG dump'
    $steam = $null
    try { $steam = (Get-ItemProperty -LiteralPath 'HKCU:\Software\Valve\Steam' -Name SteamPath).SteamPath } catch {}
    if (-not $steam) { $steam = "${env:ProgramFiles(x86)}\Steam" }
    function LocalPath($path) {
        if ($path -notmatch '^[a-z]:[\\/]') { return $false }
        return ($fixed.DeviceID -contains $path.Substring(0,2))
    }
    function ManifestNumber($s,$key) {
        if ($s -match ('"' + $key + '"\s+"([0-9]+)"')) { return $Matches[1] }
        return '?'
    }
    Line ''
    Line 'CS2 UPDATE | saved Steam manifest counters may lag a running download'
    $found = $false
    if (LocalPath $steam) {
        DumpTimes "$steam\dumps" '(^|[_-])cs2[._-]' 'CS2 dump' 'Steam CS2 dump'
        $libraries = @($steam)
        try {
            $vdf = Get-Content -LiteralPath "$steam\steamapps\libraryfolders.vdf" -Encoding UTF8
            foreach ($row in $vdf) {
                if ($row -match '^\s*"path"\s+"([^"]+)"') {
                    $library = $Matches[1].Replace('\\','\')
                    if (LocalPath $library) { $libraries += $library }
                }
            }
        } catch {}
        foreach ($root in ($libraries | Select-Object -Unique)) {
            try {
                $acf = Get-Content -LiteralPath "$root\steamapps\appmanifest_730.acf" -Encoding UTF8 -Raw
                if ((ManifestNumber $acf 'appid') -ne '730') { continue }
                $found = $true
                Line "Drive $($root.Substring(0,2)) | recorded build $(ManifestNumber $acf 'buildid')"
                Line "Downloaded $(ManifestNumber $acf 'BytesDownloaded') of $(ManifestNumber $acf 'BytesToDownload') bytes | staged $(ManifestNumber $acf 'BytesStaged') of $(ManifestNumber $acf 'BytesToStage') bytes"
                break
            } catch {}
        }
    }
    if (-not $found) { Line 'Manifest unavailable in detected local Steam libraries. No inference about update progress.' }

    $all = @($items | Sort-Object When -Descending)
    $game = @($all | Where-Object { $_.Kind -like 'CS2*' })
    Line ''
    Line "CS2 RECORDS | last $Days days | newest first"
    Line 'A crash, a dump and a WER report may all refer to one incident. Timestamps are record times.'
    if (-not $game.Count) { Line 'No CS2 records found in the sources checked. A silent exit or disconnect may leave none.' }
    foreach ($row in ($game | Select-Object -First 15)) { Line "$(Stamp $row.When) | $($row.Kind) | $($row.Detail)" }
    Line ''
    Line 'SYSTEM CONTEXT | records near CS2 are marked * (within 5 minutes either way)'
    Line 'Nearby events are clues only. Shutdown records 41/6008 can appear at the next boot. Level 1/2/3 = critical/error/warning.'
    $context = @($all | Where-Object { $_.Kind -notlike 'CS2*' })
    if (-not $context.Count) { Line 'No matching system or Steam records found in the sources checked.' }
    $selected = foreach ($group in ($context | Group-Object Kind)) {
        $near = 0
        $other = 0
        foreach ($row in $group.Group) {
            $mark = ' '
            foreach ($g in $game) {
                if ([math]::Abs(($row.When - $g.When).TotalSeconds) -le 300) { $mark = '*'; break }
            }
            if ($mark -eq '*') { $near++; if ($near -gt 10) { continue } }
            else { $other++; if ($other -gt 6) { continue } }
            [pscustomobject]@{When=$row.When; Text="$mark $(Stamp $row.When) | $($row.Kind) | $($row.Detail)"}
        }
        if ($near -gt 10 -or $other -gt 6) { Note "$($group.Name) has $($group.Count) records. Showing up to 10 close to CS2 and 6 others." }
    }
    foreach ($row in ($selected | Sort-Object When -Descending)) { Line $row.Text }
    Line ''
    Line 'COVERAGE'
    Line "Showing $([Math]::Min(15, $game.Count)) of $($game.Count) CS2 records. Log retention and access rights may limit history. A faulting module alone does not establish the cause."
    foreach ($msg in $notes) { Line "- $msg" }
    try {
        $outputFile = Join-Path ([IO.Path]::GetTempPath()) ('CS2-Check-' + (Get-Date -Format 'yyyyMMdd-HHmmss-fff') + '.txt')
        $lines | Out-File -LiteralPath $outputFile -Encoding utf8 -NoClobber -Width 1024
        Write-Host "Report saved at $outputFile" -ForegroundColor Green
        try { Start-Process -FilePath "$env:SystemRoot\System32\notepad.exe" -ArgumentList ('"' + $outputFile + '"') }
        catch { $lines }
    } catch {
        Write-Warning 'Could not save to TEMP. Copy the following report from this window.'
        $lines
    }
}
