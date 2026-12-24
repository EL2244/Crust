#!/bin/bash
# costs.sh FILES BLOCKS RECORDS [part..] : sizes, times and memory on real payments. parts: sizes, batches, position, remake
# FILES: the parts and the image of the circuit file; BLOCKS: batch.0 .. batch.5 and statement.6144; RECORDS: the
# 6,144 pairs of wallet proofs (systems/tower-specification/proofs makes all three). CORES threads (1); TIMER is put
# before every timed command. A block proof is timed on its second run in a process, and the median of three processes is printed.
H=$(realpath "$(dirname "$0")"); F=$(realpath $1); K=$(realpath $2); REC=$(realpath $3); shift 3
mkdir -p $H/work; cd "$H/work" || exit; export OMP_NUM_THREADS=${CORES:-1} RUNS=2; ulimit -s 65536
B=$H/bin; PROVE=$H/../../shared/wallet-proof/batch/bin/prove
[ -x $B/block-proof ] && [ -x $PROVE ] || { echo "run build.sh first" >&2; exit 1; }
median() { awk '{ for (i = 1; i < NF; i++) if ($(i + 1) == "ms" ) { print $i, $0; break } }' | sort -n | sed -n 2p | cut -d' ' -f2-; }
batches() { for ((i = 0; i < ($1 + 1023) / 1024; i++)); do echo $K/batch.$((i % 6)); done; }
block() { # image, statement, batches
  local c=$1 s=$2; shift 2
  for i in 1 2 3; do $TIMER $B/block-proof prove $c $s $s.proof "$@" | tail -1; done | median
  echo "  check: $($TIMER $B/block-proof verify $c $s $s.proof 100); portable: $($TIMER $B/verify-portable verify $c $s $s.proof 50)"
}
size=$(od -An -tu4 -j12 -N4 $F/union.prog)
batch() { python3 $H/rebatch.py select $K $REC $size all:$1 > /dev/null; prove_part 0; }
prove_part() { prove_records $1; python3 $H/rebatch.py cells $K new.$1; }
prove_records() { (cd "$F" || exit; SEED=1 $TIMER $PROVE batch.kf $H/work/part.$1 $H/work/new.$1 3 2>&1 | grep -o 'median [^;]*\|peak memory.*' | paste -sd,); }
for p in ${@:-sizes position remake}; do echo "== $p, $OMP_NUM_THREADS cores"; case $p in
 sizes) for n in 1 75 512 910 1024 1025 1536 3072 4096 6144 12288 24576 49152; do
     python3 $H/statements.py $K/statement.6144 s$n first:$n; echo "$n payments"; block $F/image s$n $(batches $n); done;;
 batches) for n in 1 75 512 910 1024; do echo "$n payments: $(batch $n)"; done;;
 position) mkdir -p position; cp $F/top.prog position; python3 $H/make_formats.py $H/../folded-tower-openings/levels.tsv $F/top.prog position/top.fmt position
   for n in 1024 2048 4096 8192; do python3 $H/statements.py $K/statement.6144 p$n first:$n; echo "$n payments"; block position p$n $(batches $n); done;;
 remake) for k in 99 75 51; do python3 $H/statements.py $K/statement.6144 r$k keep:$k; echo "$k% of 6,144 payments are left"; block $F/image r$k $(batches 6144); done
   echo "75 of the 6,144 payments come in a new batch"; python3 $H/rebatch.py select $K $REC $size all:75 > /dev/null; echo "  batch: $(prove_part 0)"
   python3 $H/statements.py $K/statement.6144 a first:6144; block $F/image a $(batches 6144) new.0
   echo "40% are left: two batches stay, and the other payments go into new ones"; python3 $H/statements.py $K/statement.6144 r40 keep:40
   for i in $(python3 $H/rebatch.py select $K $REC $size r40); do echo "  batch: $(prove_part $i)"; done
   block $F/image r40 $K/batch.0 $K/batch.1 new.0 new.1;;
esac; done
