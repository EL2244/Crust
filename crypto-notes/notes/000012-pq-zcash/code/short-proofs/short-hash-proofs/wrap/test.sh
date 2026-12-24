#!/bin/bash
# test.sh: tests at small, uncertified shapes. Run build.sh and inputs.sh first.
cd "$(dirname "$0")"
export TOY=1
T="work/test.prog"; R="work/test.rec 0 1"
toy() { echo "lam=132 V=12 R=24 lag=1 $1"; echo "layer s=128 L=20 D=6 k=624 k2=13 eta=2 q=9 a=900 dep=13 iid=1 thrpin=1152921504606846976 thrgam=1152921504606846976 thrq=1152921504606846976 sig0=2 t=693 t0=200 m0=15,8,2 lw0=117"; }
echo "== the front ends alone"
bin/test_front $T work/test.rec 1 0 | grep 'end claim' | cut -d: -f2 | sort | uniq -c
bin/test_front work/test-exports.prog work/test.rec 1 0 3 | grep 'end claim' | cut -d: -f2 | sort | uniq -c
echo "== exported and forced bits"; bin/test_loader
echo "== the tables of the programs are tied to the programs; the last lines leave out one linear constraint"
for x in "test 16 0 -1" "test-exports 1 0 -1" "test-exports 1 0 3" "test-inner5 16 0 -1" "test-inner6 1 1 -1" "test-inner6 1 1 2" \
  "test 16 0 -1 1300" "test 16 0 -1 1374" "test-inner5 16 0 -1 5" "test-exports 1 0 3 500" "test-inner6 1 1 2 1000"; do
  echo "$x: $(bin/test_ties work/${x%% *}.prog ${x#* })"
done
echo "== Wrap, one test row"; bin/wrap-test t $T 36,9,6,12,40,900,1,0,9,12,10,0,0 $R 300
echo "== Wrap, two test rows and classes"; bin/wrap-test t $T 28,8,7,12,40,900,2,1,9,12,10,0,0 $R 100
I=38,9,6,12,40,900,1,0,9,12,10,1,0
echo "== inner wrap"; bin/wrap-test t $T $I $R 300
bin/wrap-test p $T $I $R work/toy > /dev/null
for d in 5 6; do echo "its verifier as a program, with $d nested products: $(bin/wrap-test e $T $I $d work/toy$d.prog work/toy.rec | tail -1)"; done
echo "== double Wrap"; bin/wrap-test t work/toy5.prog 24,9,4,12,40,900,1,0,9,12,10,2,0 work/toy.rec 0 0 300
for x in "Compress::test-exports.prog:$R" "Compress in units:units=8:test-exports.prog:$R" "double Compress:stage1=1:toy6.prog:work/toy.rec 0 0" \
  "double Compress in units:stage1=1 units=4:toy6.prog:work/toy.rec 0 0"; do
  IFS=: read name options program records <<< "$x"
  echo "== $name"; toy "$options" > work/toy.txt; bin/compress-test t work/$program work/toy.txt $records 200
done
echo "== what the loader and the provers refuse"
bin/test_formats
echo "an inner wrap of an inner wrap: $(bin/wrap-test e work/toy5.prog $I 5 work/x)"
echo "six nested products under Wrap: $(bin/wrap-test e work/toy6.prog 24,9,4,12,40,900,1,0,9,12,10,2,0 9 work/x)"
echo "a shape that is not certified: $(bin/wrap e $T $I 5 work/x)"
python3 -c "b = bytearray(open('work/test.rec', 'rb').read()); b[30000] ^= 1; open('work/false.rec', 'wb').write(b)"
echo "a false wallet proof: $(bin/wrap-test p $T $I work/false.rec 0 0 work/x)"
echo "== a check struck from the inner wrap's program lets the matching cheat through the program"
bin/wrap-test s $T $I $R
