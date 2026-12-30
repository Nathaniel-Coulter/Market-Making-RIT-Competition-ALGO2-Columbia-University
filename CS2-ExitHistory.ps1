# CS2 | Windows PowerShell 5.1+, no elevation needed.
# Read-only. Only console output. No Steam actions, uploads, downloads or setting changes.
& {
    $ErrorActionPreference = 'Stop'
    function Section($title) { Write-Host ([Environment]::NewLine + $title) -ForegroundColor Cyan }
    function Stamp($time) { $time.ToString('yyyy-MM-dd HH:mm:ss') }
    function Records($filter, $limit) {
        try { Get-WinEvent -FilterHashtable $filter -MaxEvents $limit -ErrorAction Stop }
        catch {
            if ($_.FullyQualifiedErrorId -notlike 'NoMatchingEventsFound*') {
                Write-Host "Could not read $($filter.LogName) events for this check."
            }
        }
    }
    Section 'LOCAL TIME AND RECENT WINDOWS STARTS'
    Get-Date -Format 'yyyy-MM-dd HH:mm:ss zzz'
    $boots = @(Records @{LogName='System';ProviderName='Microsoft-Windows-Kernel-General';Id=12} 4)
    foreach ($ev in $boots) { "Windows start  $(Stamp $ev.TimeCreated)" }
    foreach ($ev in (Records @{LogName='System';ProviderName='EventLog';Id=6008} 2)) {
        "Logged $(Stamp $ev.TimeCreated) | $($ev.Message)"
    }
    Section 'NETWORK LINKS NOW AND GAME DRIVE'
    try {
        Get-NetAdapter -Physical | Format-Table InterfaceDescription,Status,LinkSpeed -AutoSize
    } catch { 'Adapter status unavailable.' }
    try {
        $part = Get-Partition -DriveLetter E
        $disk = Get-Disk -Number $part.DiskNumber
        "E:  $($disk.FriendlyName)  |  health $($disk.HealthStatus)"
    } catch { 'Drive E: mapping unavailable.' }

    Section 'RECENT STEAM APP 730 ACTIVITY (saved log order, local clock assumed)'
    $steam = $null
    try { $steam = (Get-ItemProperty -LiteralPath 'HKCU:\Software\Valve\Steam' -Name SteamPath).SteamPath } catch {}
    if (-not $steam) { $steam = "${env:ProgramFiles(x86)}\Steam" }
    $processes = @{}
    $rows = New-Object 'System.Collections.Generic.List[object]'
    # Never print command lines, paths, account identifiers, network addresses or other games.
    foreach ($name in @('gameprocess_log.previous.txt','gameprocess_log.txt')) {
        $file = Join-Path $steam "logs\$name"
        if (-not (Test-Path -LiteralPath $file -PathType Leaf -ErrorAction SilentlyContinue)) { continue }
        try {
            foreach ($line in (Get-Content -LiteralPath $file -Tail 25000 -Encoding UTF8)) {
                if ($line -notmatch '^\[(\d{4}-\d\d-\d\d \d\d:\d\d:\d\d)\]\s+AppID\s+730\s+(adding|no longer tracking) PID (\d+)\b(.*)$') { continue }
                $stampText = $Matches[1]
                $action = $Matches[2]
                $proc = $Matches[3]
                $tail = $Matches[4]
                $when = [datetime]::ParseExact($stampText,'yyyy-MM-dd HH:mm:ss',[cultureinfo]::InvariantCulture)
                if ($action -eq 'adding') {
                    $processes[$proc] = ($tail -match '(?:^|[\\/"\s])cs2\.exe\b')
                    if ($processes[$proc]) { $rows.Add([pscustomobject]@{Time=$when;Text="cs2.exe started  PID $proc"}) }
                } else {
                    $label = if ($processes[$proc]) { 'cs2.exe' } else { 'App 730 process (EXE unconfirmed)' }
                    $code = if ($tail -match 'exit code\s+(-?\d+)') { $Matches[1] } else { 'unknown' }
                    $rows.Add([pscustomobject]@{Time=$when;Text="$label  PID $proc  tracking ended, exit code $code"})
                    $processes.Remove($proc)
                }
            }
        } catch { "Unable to finish reading $name." }
    }
    foreach ($row in ($rows | Select-Object -Last 14)) { "$(Stamp $row.Time) | $($row.Text)" }
    if (-not $rows.Count) { 'No matching Steam records in the available log tails. This does not rule out an exit.' }

    Section 'RECENT WINDOWS APP ERRORS OR HANGS FOR CS2 (no 30-day cutoff)'
    $matchesFound = 0
    $apps = Records @{LogName='Application';Id=1000,1001,1002} 2000
    foreach ($ev in $apps) {
        if ($ev.ProviderName -notin @('Application Error','Application Hang','Windows Error Reporting')) { continue }
        try {
            $f = @{}
            foreach ($node in ([xml]$ev.ToXml()).Event.EventData.Data) {
                if ($node -is [System.Xml.XmlElement]) { $f[$node.GetAttribute('Name')] = $node.InnerText }
            }
            if ($f.AppName -ine 'cs2.exe' -and $f.P1 -ine 'cs2.exe') { continue }
            $details = ''
            $fields = if ($ev.Id -eq 1001) { @('EventName','P4','P7') } else { @('ModuleName','ExceptionCode') }
            foreach ($key in $fields) { if ($f[$key] -match '^[a-z0-9._-]{1,65}$') { $details += " $key=$($f[$key])" } }
            "$(Stamp $ev.TimeCreated) | $($ev.ProviderName) $($ev.Id)$details"
            $matchesFound++
            if ($matchesFound -ge 6) { break }
        } catch { continue }
    }
    if (-not $matchesFound) { 'No CS2 matches in up to 2,000 retained application error/report records.' }

    Section 'SYSTEM AND NETWORK EVENTS NEAR STEAM ACTIVITY (within 3 minutes)'
    $times = @($rows | Select-Object -Last 14 | ForEach-Object { $_.Time })
    if (-not $times.Count) { 'No Steam times to compare.'; return }
    $windows = @()
    foreach ($time in ($times | Sort-Object -Descending)) {
        if ($windows.Count -and $time.AddMinutes(3) -ge $windows[-1].StartTime) {
            $windows[-1].StartTime = $time.AddMinutes(-3)
        } else {
            $windows += @{ StartTime=$time.AddMinutes(-3); EndTime=$time.AddMinutes(3) }
        }
    }
    $seen = 0
    foreach ($period in ($windows | Select-Object -First 6)) {
        $nearby = foreach ($log in @('System','Microsoft-Windows-NetworkProfile/Operational','Microsoft-Windows-WLAN-AutoConfig/Operational')) {
            $period.LogName = $log
            $period.Id = switch ($log) {
                'System' { @(12,17,18,19,41,42,86,1001,2004,4101,6008,10400,10401) }
                'Microsoft-Windows-NetworkProfile/Operational' { @(10000,10001) }
                default { @(8001,8003) }
            }
            Records $period 200
        }
        foreach ($ev in ($nearby | Sort-Object TimeCreated -Descending)) {
            if ($ev.ProviderName -notmatch '^(Display|EventLog|Microsoft-Windows-(NetworkProfile|WLAN-AutoConfig|NDIS|WHEA-Logger|Kernel-General|Kernel-Power|WER-SystemErrorReporting|Resource-Exhaustion-Detector))$') { continue }
            "$(Stamp $ev.TimeCreated) | $($ev.ProviderName) $($ev.Id)"
            $seen++
            if ($seen -ge 25) { break }
        }
        if ($seen -ge 25) { 'Showing 25 matching events.'; break }
    }
    if (-not $seen) { 'No matching events in the selected windows. This cannot exclude a brief network drop.' }
    'Nearby events can be coincidental. Steam may track several processes for one game.'
}
