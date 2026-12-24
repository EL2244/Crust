#!/bin/bash
# blocks.sh DIR [part..] : tagged proofs on blocks of wallet proofs (build all the targets of build.sh first).
# DIR holds the batch format batch.kf with its program, reg.txt, tag and batches b0, b1, ... ROOMS limits the capacities, BLOCKS is the number of blocks in a mean.
# parts: fast, middle, slow, one-hidden-layer, twelve-rounds, first-slots (sizes and times; the last for a block that uses a batch's slots in their order), census (hypothesis (G) on the four programs, with two faulty images as controls), reader (on the prover's tag queries, then on a log of G), cheats, controls (single checks deleted), hostile (weakened parameter files), reduction (Theorem 6, with 8-bit digests), avx2 (checks by the two AVX2 builds)
H=$(realpath "$(dirname "$0")"); B=$H/bin; S=$H/../../shared/terminal-common; cd "$1" || exit 1; shift
ulimit -s 65536; export OMP_STACKSIZE=64M SECRET=secret SEED=1 TABLE=table; [ -f secret ] || head -c 32 /dev/urandom > secret
N=${BLOCKS:-5}; SRC=$(ls $H/terminal/*)
block() { [ -f list-$1.$((N - 1)) ] || python3 $S/blocks.py . $1 $(grep -o 'kc=[0-9]*' $H/shapes/four-actions-fast-$1.txt | cut -d= -f2) $N; }
program() { [ -f tagged-$1 ] || $B/compile-batch batch.kf tagged-$1 13 tag 16 s $(($1 / 128)) 14214 > tagged-$1.counts; }
# speed name binary rooms.. : one image with a format for each room; each list is proved after one cold run, and the first proof is checked cold and twenty times warm
speed() { local n=$1 T=$B/$2 a= i=0; shift 2
  for r; do f=four-actions-$n-$r; program $r; python3 $S/refit.py $H/shapes/$f.txt tagged-$r.counts > $f.txt; ln -sf tagged-$r.ops tagged-ops$((i++)); a="$a tagged-$r $f.txt"
    echo "$f: $(python3 $H/bounds/round_errors.py $f.txt | tail -1); $(sed -n 2p $f.txt | cut -d' ' -f5-)"; done
  pin=$($T m tagged-$n.img 1 1 $# $a $SRC); echo "circuit files: ${pin:65} bytes"; pin=${pin:0:64}; o=tagged-ops; [ $# = 1 ] && o=tagged-ops0
  for r in ${ROOMS:-$@}; do block $r; a=; for l in list-$r.*; do a="$a in-$r $l"; done
    echo "room $r"; WARM=1 $T p tagged-$n.img $o proof $a | tail -1; $T v tagged-$n.img $pin list-$r.0 proof.0 20; done; }
# the fast format for 512 payments, compiled with check $1 deleted (-1: none)
single() { DEL=$1 $B/compile-batch-hooks batch.kf one 13 tag 16 s 4 14214 > one.counts; python3 $S/refit.py $H/shapes/four-actions-fast-512.txt one.counts > one.txt; $B/terminal-hooks m one.img 1 1 1 one one.txt $SRC > /dev/null; block 512; }
t() { $B/terminal-hooks $1 one.img one.ops in-512 list-512.0 "${@:2}" | sed '/^seed/d'; }
for p in ${@:-fast middle slow one-hidden-layer twelve-rounds first-slots census reader cheats controls hostile reduction avx2}; do echo "== $p"; case $p in
 fast|middle|slow) speed $p terminal 512 1536 3072;;
 one-hidden-layer) ROOMS=512 speed $p terminal 512;;
 twelve-rounds) ROOMS=512 speed $p terminal-12 512;;
 first-slots) block 512; $B/compile-batch batch.kf first 13 tag 1 > first.counts; python3 $S/refit.py $H/shapes/first-slots-1024.txt first.counts > first.txt
  echo "first-slots-1024: $(python3 $H/bounds/round_errors.py first.txt | tail -1)"; pin=$($B/terminal m first.img 1 1 1 first first.txt $SRC | cut -c1-64)
  WARM=1 $B/terminal p first.img first.ops proof $(yes in-first list-first | head -$N) | tail -1; $B/terminal v first.img $pin list-first proof.0 20;;
 hostile) single -1; python3 $H/terminal/hostile_files.py one one.txt in-512 list-512.0; rm hostile.*;;
 census) for d in -1 44 45; do single $d; echo "image fault $d: $($B/terminal-hooks e one.img one.ops 0 | tail -1)"; done
  program 1536; program 3072; $B/compile-batch batch.kf first 13 tag 1 > first.counts
  for x in tagged-1536,four-actions-fast-1536 tagged-3072,four-actions-fast-3072 first,first-slots-1024; do o=${x%,*}; python3 $S/refit.py $H/shapes/${x#*,}.txt $o.counts > one.txt
    $B/terminal-hooks m one.img 1 1 1 $o one.txt $SRC > /dev/null; echo "${x#*,}: $($B/terminal-hooks e one.img $o.ops 0 | tail -1)"; done;;
 reader) single -1; t k 1; t l 200 32 log; for j in "" 1; do env ${j:+JUNK=1} $B/terminal-hooks g one.img one.ops log.log list-512.0 1 log.pf read; done; rm -f log.log read.*;;
 cheats) single -1; t c 16383; t n 4 | awk '/^honest/ || !/accepted 0 of 0 false/'; t w 6000 | awk '!/no such word/ { a += /accepted$/; n++ } END { print "hidden words flipped and rehashed: accepted " a " of " n }';;
 controls) single -1; for m in 20,3072 22,128 23,542 24,256 25,4096 27,8192; do MOFF=${m%,*} t c ${m#*,} | tail -n +2; done
  for d in 40 41; do single $d; echo "look-up check $d deleted"; LIFT=1 t n 4 | grep 'accepted [1-9]'; done;;
 reduction) speed one-hidden-layer terminal 512 > /dev/null; for c in 2 0; do HB=8 CH=$c $B/terminal-toy F tagged-one-hidden-layer.img tagged-ops0 in-512 list-512.0 2; done;;
 avx2) program 512; speed fast terminal 512 > /dev/null; for v in avx2-gfni avx2; do echo "$v: $($B/terminal-$v v tagged-fast.img $pin list-512.0 proof.0 5)"; done;;
esac; done
