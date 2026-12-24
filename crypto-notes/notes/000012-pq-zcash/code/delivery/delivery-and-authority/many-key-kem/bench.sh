# Times on one core, in microseconds. Each entry is the median of three runs of bin/bench: sh bench.sh > bench.out
cd "$(dirname "$0")" || exit
[ -x bin/bench ] || sh build.sh || exit 1
[ -x bin/bench ] || { echo "bin/bench missing" >&2; exit 1; }
grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
runs=$(bin/bench && bin/bench && bin/bench) || exit 1
echo "$runs" | python3 -c '
import re, sys
lines = sys.stdin.read().splitlines()
n = len(lines) // 3
for three in zip(lines[:n], lines[n:2 * n], lines[2 * n:]):
    cells = zip(*(re.findall(r"\s*\S+", x) for x in three))
    print("".join(sorted(c, key=lambda x: (len(x.strip()), x.strip()))[1] for c in cells))'
