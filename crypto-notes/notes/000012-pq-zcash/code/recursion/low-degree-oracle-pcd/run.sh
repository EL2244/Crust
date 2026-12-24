#!/bin/bash
# bash run.sh NAME [layers] [threads]: runs one test and writes its .out (after build.sh two and build.sh four);
# fails if a program fails or a count of accepted, refused or expected outcomes falls short
# PIN is an optional prefix for the timed runs, such as 'taskset -c 2'
cd "$(dirname "$0")"; ulimit -s unlimited; set -e; L=${2:-11}; T=${3:-$(nproc)}; a=bin/two; b=bin/four
d=node; [ ! -f checks/$1.cpp ] || d=checks
grep -q "^ $1) " run.sh || { echo "no test named '$1'" >&2; exit 1; }
( echo "layers $L"; case $1 in
 tree)      $a/tests 1 $L $T 8;;
 chain)     $a/tests 2 $L $T 12;;
 cheats)    $a/tests 3 $L $T 7;;
 extractor) $a/tests 4 $L $T 8;;
 payments)  $a/tests 5 $L $T 5;;
 blocks)    $a/tests 6 $L $T;;
 final_cheats)  $a/tests 7 $L $T 97; $b/tests 7 $L $T 97;;
 single_checks) $a/tests 8 $L $T; $b/tests 8 $L $T;;
 four_cheats)   $b/tests 3 $L $T 7;;
 four_payments) $b/tests 5 $L $T 4; $b/tests 6 $L $T; $b/tests 4 $L $T 6;;
 queries)     echo two children; $a/queries $L; echo four children; $b/queries $L;;
 bench_times) lscpu | grep 'Model name'; ${CXX:-g++} --version | head -1; echo one core, medians of 5 runs
   echo two children; $PIN $a/bench $L 1 5; echo four children; $PIN $b/bench $L 1 5; echo portable; $PIN $a/bench_portable $L 1 3 1;;
 coin_calls)  $a/coin_calls $L; $b/coin_calls $L;;
 layout)      $b/layout $L;;
 join_cheats) for p in 1 2 3; do $b/join_cheats $p $L $T; done;;
 list_cheats) $a/list_cheats 1 $L $T; $b/list_cheats 1 $L $T; $b/list_cheats 2 $L $T;;
 plain_verifier) mkdir -p bin/proofs; cd bin/proofs; ../two/dump_index $L; DUMP= ../two/bench $L $T 1 > /dev/null
   ../two/plain_verifier $L $(LC_ALL=C ls *.st | grep -v terminal | sed 's/st$/bin/'); TERMINAL=1 ../two/plain_verifier $L terminal.bin;;
esac ) > $d/$1.out
awk '/^FAIL|bin: result [1-9]|order 0|name 0|val 0/ || /^validator/ && !/: accept; .*: accept; .*: name/ { bad = 1 } match($0, /[0-9]+ of [0-9]+ (accepted|as expected)|rejected [0-9]+ of [0-9]+/) {
  s = substr($0, RSTART, RLENGTH); sub(/rejected /, "", s); split(s, n, " "); if (n[1] != n[3]) bad = 1 } END { exit bad }' $d/$1.out
