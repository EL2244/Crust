#!/bin/bash
# barrier.sh DIR: barrier.c by the compilers in CCS (gcc clang) at four levels, after run.sh DIR; one line a build, with the scans in which a branch or address depends on the secret.
# Exit status 1 if the scan with a barrier on each mask is among them.
cd "$(dirname "$0")"; dir=$(realpath $1); status=0
echo "# bash barrier.sh on x86-64: compiler, level, scans of barrier.c that are reported"
for cc in ${CCS:-gcc clang}; do for level in -O1 -O2 -O3 -Os; do
    $cc $level -g -shared -fPIC -Wl,-z,now -o $dir/barrier.so barrier.c || exit 2
    found=$(python3 steptaint.py --build $dir $dir/barrier.so | sed -n -E 's/^FAIL scan P-384 (\w+): .*/\1/p' | sort | xargs)
    echo "$cc $level: ${found:--}"; [ "${found/on_mask}" = "$found" ] || status=1
done; done
exit $status
