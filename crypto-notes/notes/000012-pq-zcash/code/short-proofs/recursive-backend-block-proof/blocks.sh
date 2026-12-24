#!/bin/bash
# blocks.sh DIR [part..] : terminals on blocks of wallet proofs (run build.sh first). DIR holds the batch format batch.kf
# with its program, reg.txt, tag and batches b0, b1, ... ROOMS limits the capacities, BLOCKS is the number of blocks in a mean.
# parts: fast, middle, slow (the tower's terminal), first-slots (a block that uses a batch's slots in their order), cheats, controls (checks deleted), children (false batches, from the wallet proofs in the file RECORDS), merged, merged-cheats, merged-controls,
# inner-top, inner-cheats, inner-controls, compare (programs against those of the top and the last merge), top, slow-top (the proof that is replaced),
# one-format (one proof under the fast format for 512 payments alone, for the verifier in Lean),
# avx2 (after fast and merged: checks by the two AVX2 builds). For the cycle, in a folder of its own: cycle, cycle-cheats, cycle-controls, cycle-avx2.
# The merged parts read what ranked/make.sh writes. Those on the top read top.prog and top.fmt, and use ../short-tower-block/bin.
H=$(realpath "$(dirname "$0")"); B=$H/bin; S=$H/../../shared/terminal-common; cd "$1" || exit 1; shift
ulimit -s 65536; export OMP_STACKSIZE=64M SECRET=secret SEED=1; [ -f secret ] || head -c 32 /dev/urandom > secret
ROOMS=${ROOMS:-512 1536 3072 6144 12288}; N=${BLOCKS:-5}; SRC=$(ls $H/terminal/*); GRIND=${GRIND:-18}
batches() { grep -o 'kc=[0-9]*' $H/shapes/tower-fast-$1.txt | cut -d= -f2; }
block() { [ -f list-$1.$((N - 1)) ] || python3 $S/blocks.py . $1 $2 $N; }
program() { [ -f tower-$1 ] || $B/compile-batch batch.kf tower-$1 13 tag 16 s $(($1 / 128)) 14214 > tower-$1.counts; }
fit() { python3 $S/refit.py $H/shapes/$1.txt $2.counts > $1.txt; echo "$1: $(python3 $H/bounds/round_errors.py $1.txt | tail -1); $(sed -n 2p $1.txt | cut -d' ' -f4-8)"; }
image() { local i=$1; shift; echo "circuit files: $($B/terminal m $i 1 1 "$@" $SRC | cut -c66-) bytes"; }
# measure image ops input list.. : proves each list after one cold run, then checks the first proof cold and twenty times warm
measure() { local i=$1 o=$2 x=$3 a= l; shift 3; for l; do a="$a $x $l"; done
  WARM=1 $B/terminal p $i $o proof $a | tail -1; $B/terminal v $i $($B/terminal i $i | head -1 | cut -c1-64) $1 proof.0 20; }
# other build image ops input list : the check by another build of the verifier
other() { $B/terminal p $2 $3 proof $4 $5 > /dev/null; echo "$1, $2, $5: $($B/terminal-$1 v $2 $($B/terminal i $2 | head -1 | cut -c1-64) $5 proof.0 5)"; }
tower() { local a= i=0; for r in 512 1536 3072 6144 12288; do program $r; fit tower-$1-$r tower-$r; ln -sf tower-$r.ops ops$((i++)); a="$a tower-$r tower-$1-$r.txt"; done
  image tower-$1.img 5 $a
  for r in $ROOMS; do block $r $(batches $r); echo "room $r"; TABLE=table measure tower-$1.img ops in-$r list-$r.*; done; }
# one format of the fast tower, compiled with check $1 deleted (-1: none)
single() { DEL=$1 $B/compile-batch-hooks batch.kf one 13 tag 16 s 4 14214 > one.counts; python3 $S/refit.py $H/shapes/tower-fast-512.txt one.counts > one.txt; $B/terminal-hooks m one.img 1 1 1 one one.txt $SRC > /dev/null; }
merged() { [ -f merged ] || { $B/compile-ranked M3.fm merged tag 13 2 0 - 22424 > merged.counts; OWN=1 $B/terminal a M3.fm merged > /dev/null; head -1 merged.counts; }
  fit merged-$1-layers merged; image merged-$1.img 1 merged merged-$1-layers.txt; }
# the inner top's seven formats; the first program carries the table of the top's program
inner() { local g=0; [ -f inner6 ] || while read levels; do $B/terminal h top.prog $g "$levels" inner.fmt > /dev/null; $B/compile-top top.prog inner.fmt inner$g 1 1 $GRIND > inner$g.counts
    echo "$levels: $(head -1 inner$g.counts); $($B/terminal t top.prog inner$g $((1 + !g)) | grep chain)"; g=$((g + 1)); done < $H/inner-top/top-levels.txt
  local a=; g=0; for r in 512 1536 3072 6144 12288 24576 49152; do fit inner-top-$1-layers-$r inner$g; a="$a inner$((g++)) inner-top-$1-layers-$r.txt"; done
  image inner-$1.img 7 $a; }
# top folder room : the tower's block proof on the same blocks; means of the second of two runs, less the prover's own check
top() { local T=$H/../short-tower-block/bin/block-proof n=$(ls b[0-9]* | wc -l) a=; for i in $(seq 0 $(($(batches $2) - 1))); do a="$a b$((i % n))"; done
  for s in statement-$2.*; do env -u SEED RUNS=2 $T prove $1 $s proof $a | tail -1; done |
    awk '{ b += $9; t += $11 - $23; n++ } END { printf "MEAN n %d bytes %.0f elapsed %.2f s\n", n, b / n, t / n / 1000 }'; $T verify $1 statement-$2.$((N - 1)) proof 21; }
# the cycle: DIR holds the circuit files c.*, key, tag, k, spec, tail, and lists N.list with the seal's assignments N.assignment
seal() { DEL=$2 $B/compile-seal$3 . $1 tag $(od -An -tx1 -v key | tr -d ' \n') 17 3 3 18 > $1.counts; }
cycle() { [ -f cycle ] || { seal cycle; head -1 cycle.counts; }; fit cycle-$1-layers cycle; image cycle-$1.img 1 cycle cycle-$1-layers.txt; }
# control shape program : cut.img, one format on a program with a check deleted
control() { python3 $S/refit.py $H/shapes/$1.txt $2.counts > cut.txt; $B/terminal-hooks m cut.img 1 1 1 $2 cut.txt $SRC > /dev/null; }
effective() { awk '/^honest/ || !/accepted 0 of 0 false/'; }
for p in ${@:-fast middle slow cheats controls}; do echo "== $p"; case $p in
 fast|middle|slow) tower $p;;
 cheats) block 512 1; single -1; export TABLE=table; $B/terminal-hooks n one.img one.ops in-512 list-512.0 4 | effective; $B/terminal-hooks f one.img one.ops in-512 list-512.0 300;;
 controls) block 512 1; export TABLE=table
  for d in 40 41; do single $d; echo "look-up check $d deleted"; LIFT=1 $B/terminal-hooks n one.img one.ops in-512 list-512.0 4 | grep 'accepted [1-9]'; done
  single 42; echo "look-up check 42 deleted"; $B/terminal-hooks n one.img one.ops in-512 list-512.0 2 | grep leafless
  single 43; echo "parity check 43 deleted"; PARITY=1 LIFT=1 $B/terminal-hooks n one.img one.ops in-512 list-512.0 4 | grep 'accepted [1-9]';;
 children) W=$H/../../shared/wallet-proof/batch/bin; F="python3 $H/tower/false_child.py"; export TABLE=table; $F $RECORDS false.records
  forced() { $F block false.batch b0 false; $B/terminal-hooks x one.img one.ops false false.list 0 | tail -1 | sed 's/honest run //'; }
  for g in "0:a signature item without a proof" "1:the same, with the batch's claim on its inputs adjusted"; do NOADM=1 CLOSE=${g%%:*} $W/prove_test batch.kf false.records false.batch > /dev/null 2>&1
   echo "${g#*:}"; for d in -1 21 22 23; do single $d; echo " check $d deleted: $(forced); program against the top's: $($B/check-program one top.prog tag 2 | grep -o 'C gives L.*\|FAIL.*')"; done; done
  echo "the same item, under a batch format whose verifier of wallet proofs lacks 60% of its constraints"
  mkdir -p hollow; cp union.prog tag table b0 false.records secret hollow; head -2 reg.txt > hollow/reg.txt; cd hollow || exit; $F hollow union.prog 0.4
  $W/format union.prog 7 21 23 4 "(1,32,20,111)(4,3,17,11)(4,5,17,11)(4,7,16,11)" batch.kf > /dev/null; NOADM=1 $W/prove_test batch.kf false.records false.batch > /dev/null 2>&1
  single -1; forced; cd ..; rm -r hollow false*;;
 inner-top) for l in two three; do inner $l; for r in $ROOMS; do block $r $(batches $r); echo "room $r"; FM=top.prog TABLE=table measure inner-$l.img inner in-$r list-$r.*; done; done;;
 inner-cheats) inner three > /dev/null; block 512 1; FM=top.prog TABLE=table $B/terminal-hooks n inner-three.img inner in-512 list-512.0 2 | effective;;
 inner-controls) block 512 1; $B/terminal h top.prog 0 "$(head -1 $H/inner-top/top-levels.txt)" inner.fmt > /dev/null
  for d in 4 6 30 31 32 33 34 50 51 52 53 54 99; do DEL=$d $B/compile-top-hooks top.prog inner.fmt cut0 1 1 $GRIND > cut0.counts; $B/terminal t top.prog cut0 2 > /dev/null
   control inner-top-three-layers-512 cut0; DL=$d FM=top.prog TABLE=table $B/terminal-hooks n cut.img cut in-512 list-512.0 1 | grep check; done;;
 merged-controls) export FM=M3.fm TABLE=anchor LIFT=1
  without() { DEL=$1 $B/compile-ranked-hooks M3.fm cut tag 13 2 0 - 22424 > cut.counts; OWN=1 $B/terminal a M3.fm cut > /dev/null; control merged-three-layers cut; }
  forged() { TABLE=forged-$1.anchor $B/terminal-hooks x cut.img cut forged-$1.in forged-$1.list 0 | tail -1 | sed 's/false rows [1-9][0-9]*/false rows/; s/honest run //'; }
  without -1; for d in 31 32 36 37 38 39; do echo "forgery against check $d: $(forged $d)"; done
  for d in 31 32 36 37 38 39; do without $d; echo "check $d deleted: $(forged $d)"; done
  for d in 50 51 53; do without $d
   echo "check $d deleted: $($B/terminal-hooks n cut.img cut merged.in list 1 | grep '0 false, accepted 1/1' | grep -v 'cheat 14' | sed 's/ (.*)//' | paste -sd';')"; done
  DEL=52 $B/compile-ranked-hooks M3.fm cut tag 13 2 0 - 22424 > /dev/null; echo "check 52 deleted: $(OWN=1 $B/terminal a M3.fm cut | tail -1)"; unset FM TABLE LIFT;;
 cycle-controls) for c in 50:1 51:6 1:7; do seal cut ${c%:*} -hooks; control cycle-three-layers cut
   echo "check ${c%:*} deleted: $($B/terminal-hooks c cut.img cut 0.assignment 0.list ${c#*:} 0.assignment 0.list | tail -1 | cut -d' ' -f2-)"; done
  for c in 1 52 60 61 62 64; do seal cut $c -hooks; echo "check $c deleted: $($B/check-seal-import . cut 16 | grep -o '[a-z]* [0-9]*/[0-9]*/[1-9][0-9]*\|FAIL.*\|NOT.*' | paste -sd' ')"; done;;
 top) for r in $ROOMS; do block $r $(batches $r); echo "room $r"; top . $r; done;;
 slow-top) block 512 1; for w in ${WORK:-5 11}; do mkdir -p slow; python3 $H/tower/slow_top.py $w | tee slow/levels; ln -sf ../top.prog slow
   python3 $H/../short-tower-block/make_formats.py slow/levels top.prog slow/top.fmt; top slow 512; done;;
 compare) for r in 512 12288; do program $r; $B/check-program tower-$r top.prog tag 4; done; echo "control, one product dropped:"; $B/check-program tower-512 top.prog tag 2 1000
  merged two > /dev/null; $B/terminal e merged-two.img M4.pg merged; echo "control, check 36 deleted:"; DEL=36 $B/compile-ranked-hooks M3.fm one tag 13 2 0 - 22424 > /dev/null
  OWN=1 $B/terminal a M3.fm one > /dev/null; $B/terminal m one.img 1 1 1 one merged-two-layers.txt $SRC > /dev/null; $B/terminal e one.img M4.pg one;;
 cycle) for l in two three; do cycle $l; for i in *.list; do echo $i; measure cycle-$l.img cycle ${i%.*}.assignment $(yes $i | head -$N); done; done;;
 cycle-cheats) cycle three; $B/check-seal-import . cycle 300; $B/check-seal-key cycle $(grep -o 'bytes [0-9]*' cycle.counts | cut -c7-) . spec tail preimage; python3 -c "import hashlib; print('registry key equal:', hashlib.blake2b(open('preimage', 'rb').read()[:-32], digest_size=32, person=b'pqreg').digest() == open('key', 'rb').read())"; $B/terminal-hooks n cycle-three.img cycle 0.assignment 0.list 2 | effective
  for c in 1 6 7 8; do $B/terminal-hooks c cycle-three.img cycle 0.assignment 0.list $c 0.assignment 0.list | tail -1; done
  for c in 50 51; do seal one $c -hooks; echo "control, check $c deleted: $($B/check-seal-import . one 16 | grep -o '[a-z]* [0-9]*/[0-9]*/[1-9][0-9]*\|FAIL.*\|NOT.*' | paste -sd' ')"; done;;
 avx2) for v in avx2-gfni avx2; do for r in 512 12288; do TABLE=table other $v tower-fast.img ops in-$r list-$r.0; done
   for l in two three; do FM=M3.fm TABLE=anchor other $v merged-$l.img merged merged.in list; done; done;;
 cycle-avx2) for v in avx2-gfni avx2; do for l in two three; do other $v cycle-$l.img cycle 0.assignment 0.list; done; done;;
 first-slots) block 512 1; $B/compile-batch batch.kf first 13 tag 1 > first.counts; sed s/room=512/room=1024/ $H/shapes/tower-fast-512.txt > first.shape; grep -q room=1024 first.shape || { echo "first.shape did not take its edit" >&2; exit 1; }
  python3 $S/refit.py first.shape first.counts > first.txt; echo "$(python3 $H/bounds/round_errors.py first.txt | tail -1)"; image first.img 1 first first.txt
  TABLE=table measure first.img first.ops in-first $(yes list-first | head -$N)
  mkdir -p position; ln -sf ../top.prog position; python3 $H/../short-tower-block/make_formats.py $H/../folded-tower-openings/levels.tsv top.prog position/top.fmt position
  env -u SEED RUNS=$N $H/../short-tower-block/bin/block-proof prove position statement-first proof b0 | tail -1; $H/../short-tower-block/bin/block-proof verify position statement-first proof 21
  echo "the top with slots in order, one core:"; env -u SEED RUNS=$N OMP_NUM_THREADS=1 $H/../short-tower-block/bin/block-proof prove position statement-first proof b0 | tail -1;;
 one-format) block 512 1; program 512; fit tower-fast-512 tower-512; image one-format.img 1 tower-512 tower-fast-512.txt
  TABLE=table $B/terminal p one-format.img tower-512.ops proof in-512 list-512.0 | tail -1;;
 merged) for l in two three; do merged $l; FM=M3.fm TABLE=anchor measure merged-$l.img merged merged.in $(yes list | head -$N); done;;
 merged-cheats) merged three; FM=M3.fm TABLE=anchor $B/terminal-hooks n merged-three.img merged merged.in list 2 | effective; FM=M3.fm TABLE=anchor $B/terminal-hooks u merged-three.img merged merged.in list 3;;
esac; done
