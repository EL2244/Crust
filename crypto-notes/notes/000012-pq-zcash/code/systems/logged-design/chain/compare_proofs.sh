# compare_proofs.sh [mutants|times] : the second validator, with its own check of all proofs, on the blocks that the first one judged: altered blocks, cheating provers and the suites.
# mutants: its tests switched off one at a time. times: its milliseconds on blocks of 1, 16, 75 and 910 payments.
cd "$(dirname "$0")"; ulimit -s 262144; export REAL=lans THR=${THR:-2} FILES=$PWD/build/files QUIET=1; D=$PWD/build/judged; P=python3; set -o pipefail
[ -x build/validate ] || { echo "run build.sh first" >&2; exit 1; }
all() { xargs -P ${J:-2} -n 1 build/validate | awk '/DIFFER/; /^same/{s+=$2; d+=$4; k+=$6; t+=$8} END{print "blocks",s+d,"taken",t,"without a parent",k; print "verdicts that differ:",d}'; }
case $1 in
times) for p in Q M; do D=$PWD/build/timed$p; [ -d $D ] || { mkdir -p $D; SZ=1,16,75,910 BR=0:$p:256 DUMP=$D $P blocks.py blocks | grep ^BLOCK | sed 's/BLOCK //; s/ bytes.*//' > $D/names; }
  TIMES=1 build/validate $D/*.ch | grep ' ms ' | paste -d' ' $D/names - | sed "s/^/$p /"; done;;
mutants) cd build || exit; $P ../validator/proofs/mutants.py judged/altered-0:M:64-*.ch judged/altered*.ch judged/suite-{caps,validator}*.ch;;
*) rm -rf "$D" build/lie; mkdir -p $D build/log build/lie/lib; export DUMP=$D; cp -p build/lib/lib* build/lie/lib
  g++ -std=c++17 -O3 -march=native -fno-strict-aliasing -w -shared -fPIC -fvisibility=hidden -include seal/cheats.h seal/{library,back}.cpp -o build/lie/lib/libseal.so -pthread -ldl || exit 1
  printf '%s\n' 0:Q:64 0:M:64 0:M:64+256 "0:Q:64 one" "0:Q:64 five" "0:M:64 merged" "0:M:64 lifted" | xargs -P ${J:-2} -L 1 sh -c \
    '[ "$1" ] && export LD=$PWD/build/lie/lib; BR=$0 LIES=$1 python3 altered.py $0$1 > build/log/altered$0$1' || exit 1
  for f in build/log/altered*; do echo $(basename $f); cat $f; done
  bash forged.sh > build/log/forged.out 2>&1 & F=$!
  { bash scripted.sh; bash walks.sh; $P smoke.py; $P rivals.py; $P steps.py; BR=0:Q:64+256 $P steps.py; RG=16 $P blocks.py ring; SW=16 $P blocks.py switch; $P edges.py M; $P edges.py Q; } > build/log/judged.out 2>&1; wait $F || exit 1
  build/test_proofs $D/altered-0:M:64-*.ch && ls $D/*.ch | all && echo "stacked classes with their words listed:" && ls $D/altered*.ch | PLAIN=1 all;;
esac
