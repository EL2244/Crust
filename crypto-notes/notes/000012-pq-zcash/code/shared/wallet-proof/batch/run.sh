#!/bin/bash
# run.sh FILES RECORDS BATCH [VERIFY] : the tests, in work/.
# FILES holds the circuit files, RECORDS at least 1,032 pairs of wallet proofs, and BATCH the first batch over them as
# ../../../systems/tower-specification/proofs writes it. VERIFY is Lean's compiled check, whose verdict is then shown too.
here=$(cd "$(dirname "$0")"; pwd); B=$here/bin; files=$(realpath $1); records=$(realpath $2); batch=$(realpath $3); verify=${4:+$(realpath $4)}
[ -x $B/prove ] || { echo "run build.sh first" >&2; exit 1; }
mkdir -p $here/work; cd "$here/work" || exit; ulimit -s 65536; export SEED=0
cp $files/{V.prog,S.prog,reg.txt,tag.bin} .
levels="(1,32,20,111)(4,3,17,11)(4,5,17,11)(4,7,16,11)"
digest=$(od -An -tx1 -j360 -N32 $files/batch.kf | tr -d ' \n')

echo "== files"
$B/union join V.prog S.prog union.prog
$B/format union.prog 7 21 23 4 "$levels" batch.kf $digest tag.bin | grep -v ^FD
for f in union.prog union.prog.cov batch.kf; do cmp -s $f $files/$f && echo "$f: $(stat -c %s $f) B, as in the circuit files"; done
$B/compile batch.kf verifier | head -1 | grep -o 'calls.* (sp [0-9]*)'
echo "== schedules that the compiler refuses"
python3 $here/schedule_mutants.py . mutant

size=$(od -An -tu4 -j12 -N4 union.prog); v=$(od -An -tu4 -j12 -N4 V.prog)
head -c $((size * 1024)) $records > full
tail -c $((66 * 1024)) $batch > cells
: > lean
# verdict NAME : the verdict on the batch NAME, which is queued for Lean's check
verdict() { $B/check batch.kf verifier $1 $2; head -c 65536 $1 > $1.items; (tail -c +65537 $1; cat cells) > $1.sent; echo "batch $1.items $1.sent" >> lean; }
flip() { python3 -c "import sys; f = open(sys.argv[1], 'r+b'); f.seek(int(sys.argv[2])); b = f.read(1)[0]; f.seek(-1, 1); f.write(bytes([b ^ 4]))" $1 $2; }

echo "== honest batches"
$B/prove batch.kf full honest 2> /dev/null; verdict honest 300
for n in 1 16 17 75 512 513; do head -c $((size * n)) full > part; echo "$($B/prove batch.kf part few 2> /dev/null): $($B/check batch.kf verifier few)"; done
STOP=2 $B/prove_test batch.kf full third 2> /dev/null; verdict third
STOP=4 $B/prove_test batch.kf full none 2> /dev/null
echo "== admission"
$B/prove batch.kf full 2> /dev/null
: > empty; head -c $((size + 1)) full > long; for f in empty long; do $B/prove batch.kf $f; done
head -c $((size * 8)) full > eight; FLIP=11 $B/prove_test batch.kf eight
python3 - $size $v <<'E'
import sys
size, v = map(int, sys.argv[1:]); r = open('full', 'rb').read(2 * size); a, b = r[:size], r[size:]
open('mixed', 'wb').write(a[:32] + b[32:64] + a[64:32 + v] + b[32 + v:])
open('swapped', 'wb').write(a[32:64] + a[:32] + a[64:])
open('moved', 'wb').write(b[:64] + a[64:])
E
for g in "mixed:V of one group, S of another" "swapped:the two items change places" "moved:the items of another group"; do echo "${g#*:}: $($B/prove batch.kf ${g%%:*} 2> /dev/null)"; done

echo "== a false wallet proof in slot 3, in a queue of 1,032"
for g in 100:V-key 30000:V-message 60000:V-column 73320:V-path 80000:S-message 145000:S-path; do
  head -c $((size * 1032)) $records > queue; flip queue $((3 * size + ${g%:*})); n=${g#*:}
  echo "$n: admission on: $($B/prove batch.kf queue on 2> /dev/null | grep -o 'admitted.*read [0-9]*'), $($B/check batch.kf verifier on);" \
    "off: $(NOADM=1 $B/prove_test batch.kf queue $n > /dev/null 2>&1; verdict $n)"
done
echo "== cheating batch provers"
cheat() { echo "$1: $(env NOADM=1 $3 $B/prove_test batch.kf ${4:-full} $2 > /dev/null 2>&1; verdict $2)"; }
cheat "false wallet proof, claim on the inputs adjusted" adjusted CLOSE=1 queue
cheat "closing values shifted, their sum kept" shifted CLOSE=2
cheat "closing values shifted, the shift carried into the opening" opened CLOSE=3
cheat "no grinding" lazy LAZY=1 | cut -d: -f1,2
cheat "false input lane, later values follow" lane-early FAULT=1000,3,5,0
cheat "false input lane, its call's output follows" lane-late FAULT=1000,3,5,1
cheat "false hint, later values follow" hint-early FAULT=$((50 * 1323)),700,9,0
cheat "false hint alone" hint-late FAULT=$((50 * 1380 + 4)),700,9,1
cheat "false byte claim in layer 11" layer-bytes LAYER=11,1
cheat "false skip round in layer 23" layer-skip LAYER=23,2
cheat "false sum round in layer 0" layer-sum LAYER=0,3
cheat "false Laurent round after layer 5" layer-laurent LAYER=5,4
cheat "false round over the slots" slot-round LAYER=4,5
cheat "false wallet proof, error carried down the layers" carried "CLOSE=1 LAYER=-2,7" queue
for at in 70 65600 66000 200000 500000 623250 646000; do cp honest flip$at; flip flip$at $at; echo "byte $at flipped: $(verdict flip$at | cut -d: -f1)"; done
echo "== controls: the verifier without one check"
for g in "1 lazy ground bits" "21 S-path chi in a layer" "22 adjusted the closing values" "23 shifted the 32 values of a symbol" "10 opened the end of the opening" \
  "8 flip623250 a path to an inner node" "9 flip646000 a root"; do
  set -- $g; DEL=$1 $B/compile_test batch.kf without > /dev/null; echo "without the check of ${*:3}, $2: $($B/check batch.kf without $2)"
done
if [ -n "$verify" ]; then echo "== Lean's check"; (ulimit -s unlimited 2> /dev/null; $verify $files/image < lean 2> /dev/null | sed 's/batch \(.*\).items.*:/\1:/' | paste -sd' '); fi
