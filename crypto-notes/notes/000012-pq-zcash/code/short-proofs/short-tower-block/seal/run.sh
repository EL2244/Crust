#!/bin/bash
# run.sh FILES RECORDS VERIFY TEST : adds four seal formats to the circuit files in FILES, proves seals over RECORDS, and runs
# Lean's compiled check VERIFY on them, and its test TEST on the formats, in work/.
here=$(cd "$(dirname "$0")"; pwd); files=$(realpath $1); records=$(realpath $2); verify=$(realpath $3); test=$(realpath $4)
image=$here/../../../systems/proof-tower-machine-checks/image
mkdir -p $here/work; cd "$here/work" || exit; cp $files/* .; ulimit -s unlimited
$here/bin/seal formats . 4 "128:(1,64,21,11)(4,5,19,11)(4,7,18,11)" "256:(1,64,21,11)(4,4,20,11)(4,7,18,11)" \
  "512:(1,64,22,11)(4,4,20,11)(4,6,19,11)(4,8,18,11)" "1024:(1,64,22,11)(4,4,21,11)(4,6,20,11)(4,8,18,11)"
python3 $image/levels.py . | grep -c '^seal.* ok$' | sed 's/^/levels certified: /'
python3 $image/pack.py pack . image > /dev/null
size=$(od -An -tu4 -j12 -N4 union.prog)
flip() { python3 -c "import sys; f = open(sys.argv[1], 'r+b'); f.seek(int(sys.argv[2])); b = f.read(1)[0]; f.seek(-1, 1); f.write(bytes([b ^ 4]))" $1 $2; }
head -c $((size * 1024)) $records > full; : > lines
for g in 1:0 100:0 128:0 256:1 512:2 1024:3; do
  n=${g%:*}; head -c $((size * n)) $records > part
  $here/bin/seal prove . 1 part list$n seal$n 2> /dev/null; echo "top ${g#*:} 0 list$n seal$n" >> lines
done
head -c $((size * 128)) $records > part; flip part $((3 * size + 60000)); NOADM=1 $here/bin/seal prove . 1 part list false > /dev/null 2>&1
echo "top 0 0 list false" >> lines
head -c $((size * 129)) $records > part; EXTRA=1 $here/bin/seal prove . 1 part long unproved > /dev/null 2>&1
echo "top 0 0 long unproved" >> lines
for at in 5 40 1000 200000 300000 400000; do cp seal128 flip$at; flip flip$at $at; echo "top 0 0 list128 flip$at" >> lines; done
cp list128 other; flip other 70; echo "top 0 0 other seal128" >> lines
head -c $((64 * 127)) list128 > short; echo "top 0 0 short seal128" >> lines
echo "top 1 0 list128 seal128" >> lines
$verify image < lines 2> /dev/null
$test image . - hdLanes formats format0 format1 format2 format3 2> /dev/null | grep -v digest
