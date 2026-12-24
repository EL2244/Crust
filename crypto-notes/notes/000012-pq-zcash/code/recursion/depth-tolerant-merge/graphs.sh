#!/bin/sh
# runs the six graphs, and checks their objects in processes that see only the bytes
cd "$(dirname "$0")"
set -e
{
  echo "One core of $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | cut -c2-), $(g++ --version | head -1)"
  bin/leaf_test 200 times 2>&1 > /dev/null
  bin/phases
} > graphs_times.out
for g in chain:4096 blocks:4096 tree:4096 random:4096 overlap:2560 cuts:2560; do
  o=objects/${g%:*}
  bin/graphs ${g%:*} ${g#*:}
  bin/objects verify $o/open
  bin/objects verify $o/sealed
  bin/objects merge $o/a $o/b $o/merged
  bin/objects verify $o/merged 2> /dev/null
  bin/objects seal $o/open $o/again
  diff -r $o/sealed $o/again
done > graphs.out 2>> graphs_times.out
