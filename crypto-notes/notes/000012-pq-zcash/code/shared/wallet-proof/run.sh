#!/bin/bash
# run.sh tests|taint|times [folder] : the folder holds V.circ, V.tab, S.circ and S.tab (circuit files and honest tables). Without it, a
# sample circuit in the shape of V is used. "times" should run on one idle core.
set -e; cd "$(dirname "$0")"; [ -x bin/test ] || bash build.sh; D=$2; names="V S"
declare -A shape=([V]=1,25,10,1,177,1878,13,8,15,1,1 [S]=1,25,10,1,187,1985,15,10,15,1,1)
[ -n "$D" ] || { D=bin; names=V; python3 sample.py 625 8 8 bin/V.circ bin/V.tab; }
for x in $names; do
  a="$D/$x.circ ${shape[$x]}"; echo "== $x"; bin/emit $a bin/$x.prog > bin/$x.emit
  case $1 in
  tests)
    cat bin/$x.emit
    for part in honest retry cheats checks flips masks chi ranks patched calls decoder; do bin/test $a $D/$x.tab bin/$x.prog $part > bin/$x.$part 2> /dev/null & done; wait
    for part in honest retry cheats checks flips masks chi ranks patched calls decoder; do cat bin/$x.$part; done
    for p in bin/prove bin/prove-{threads,avx2,sse,plain}; do [ ! -x $p ] || { $p $a $D/$x.tab 2 bin/$x.rec > /dev/null; sha256sum < bin/$x.rec; }; done | sort | uniq -c |
      awk '{ print $1 " builds give the same two records" }'
    [ $x = S ] || { echo "== V with 32 blocks a coefficient and 84 points"
      for part in honest cheats checks; do bin/test $D/V.circ 5,84,8,1,24,16300,15,8,15,1,1 $D/V.tab - $part > bin/wide.$part & done; wait; cat bin/wide.{honest,cheats,checks}; } ;;
  taint)
    for control in "" 1; do echo "${control:+control: }$(env ${control:+CONTROL=1} valgrind bin/prove-taint $a $D/$x.tab 1 bin/$x.rec 2>&1 | grep -o 'ERROR SUMMARY: .* contexts')"; done ;;
  times)
    for p in prove prove-avx2 prove-sse; do echo "$p: $(/usr/bin/time -f 'peak %M kB' bin/$p $a $D/$x.tab 24 bin/$x.rec 2>&1 | tail -2 | tr '\n' ' ')"; done
    echo "check: $(bin/check bin/$x.prog -t bin/$x.rec 10)"
    echo "$(bin/test $a $D/$x.tab bin/$x.prog decoder 2>&1 > /dev/null | sed -n 2p) with r wrong columns" ;;
  esac
done
