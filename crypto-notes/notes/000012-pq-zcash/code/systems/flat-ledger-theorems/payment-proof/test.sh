# test.sh sizes|two|middle|four|sha|deletions : builds, makes instances in build/d and prints test-NAME.out. Proof tests use 4-bit grinding
cd "$(dirname "$0")"; ulimit -s 262144; G="-DGS=4,4,4,4,4,4 -DTEST"; d=build/d; mkdir -p $d
b(){ sh build.sh "$@" & bp="$bp $!"; }; W(){ for p in $bp; do wait $p || exit 1; done; bp=; }; mk(){ o=$1; k=$2; shift 2; python3 instance.py $k $d/$o "$@"; }
n=0; r(){ n=$((n+1)); p=$1; shift; (echo "== $p $*"; build/$p "$@") > build/out.$$.$((100+n)) & }; show(){ wait; cat build/out.$$.*; rm build/out.$$.*; }
t(){ r $1 $2 $d/$3.stm $d/$3.wit $4; }
case $1 in
sizes) for k in 128 256 512; do b demo $k; mk k$k $k 5 $k 1 1 1 0 40; done; b demo 512 -DNIN=4 n; mk k512n 512 5 512 1 1 1 1 1 0 40 7 90; b demo 128 -DSHA2 s; ALG=SLH-DSA-SHA2-128f mk k128s 128 5 128 1 1 1 0 40; W
  for k in 128 256 512 512n 128s; do echo "demo$k:" $(build/demo$k 1 $d/k$k.stm $d/k$k.wit | grep -oE '^K .* profiles [0-9]+|^prove . check .|fold = definition .|symbols.h differs on [0-9]+|fast = slow bytes .'); done;;
two) b test_proof 64 "$G"; b simulator 64 -DTEST
  mk a 64 1 64 1 1 1 0 21; mk b 64 2 40 0 1 0 41 0; mk c 64 3 0 1 0 0 0 0; mk e 64 4 63 0 0 1 0 62; W
  t test_proof64 33 a 1000; t test_proof64 2 b 4; t test_proof64 12 c; t test_proof64 16 a 600; t test_proof64 16 e 600
  r simulator64 $d/a.stm $d/a.prt 50; show;;
middle) M=-DMIDDLE; for k in 128 256 512; do b demo $k $M m; mk k$k $k 5 $k 1 1 1 0 40; done; b test_proof 64 "$G $M" m; b simulator 64 "-DTEST $M" m; mk a 64 1 64 1 1 1 0 21; mk b 64 2 40 0 1 0 41 0; mk c 64 3 0 1 0 0 0 0; W
  for k in 128 256 512; do echo "demo$k:" $(build/demo${k}m 1 $d/k$k.stm $d/k$k.wit | grep -oE '^K .* B|^prove . check .|fold = definition .|fast = slow bytes .'); done
  t test_proof64m 33 a 1000; t test_proof64m 2 b 4; t test_proof64m 12 c; t test_proof64m 16 a 600; r simulator64m $d/a.stm $d/a.prt 50; show;;
four) b test_proof 64 "$G -DNIN=4" n; mk f 64 1 64 1 1 1 1 1 0 21 5 63; mk g 64 2 40 0 1 0 0 1 41 0 0 3; W
  t test_proof64n 17 f 600; t test_proof64n 16 g 600; t test_proof64n 6 g 3; show;;
sha) export ALG=SLH-DSA-SHA2-128f; b test_proof 64 "$G -DSHA2" s; b sha_deletions 64 "$G -DSHA2"; b sha_propagation 64 -DSHA2; b sha_test 64 -DSHA2; b unread_bits 64 -DSHA2 s
  mk s 64 1 64 1 1 1 0 21; mk u 64 2 40 0 1 0 41 0; mk v 64 4 63 0 0 1 0 62; W
  r sha_test64; r sha_propagation64; t test_proof64s 3 s 12; t test_proof64s 4 u; for x in s u v; do r sha_deletions64 $d/$x 0 0 1; done; show
  r unread_bits64s $d/s 3 5; show;;
deletions) b sha_deletions 64 "$G -DSHA2"; ALG=SLH-DSA-SHA2-128f mk w 64 3 0 1 0 0 0 0; W; for i in 0 1 2 3; do r sha_deletions64 $d/w 24 $i 4 forced; done; wait; show | grep -v '^  ';;
esac
