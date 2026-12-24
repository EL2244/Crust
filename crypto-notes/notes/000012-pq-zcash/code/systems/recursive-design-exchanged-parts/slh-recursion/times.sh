#!/bin/sh
# times.sh: after run.sh for both variants, the times of the steps
here=$(cd "$(dirname "$0")" && pwd)
grep -m1 "model name" /proc/cpuinfo
for v in seeded cube-root; do echo $v; "$here/target/release/run" "${1:-$here/work}/$v" times; done
