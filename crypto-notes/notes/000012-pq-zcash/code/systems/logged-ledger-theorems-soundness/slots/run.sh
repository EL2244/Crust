# run.sh : after KS="128 256 512" bash build.sh in the chain's folder. The checks at three capacities, then six planted faults
cd "$(dirname "$0")" || exit; ulimit -s 262144; bash build.sh || exit 1
P=; for k in 128 256 512; do LD=$PWD/build/true python3 slots.py $k > build/$k.out & P="$P $!"; done; e=0; for p in $P; do wait $p || e=1; done; cat build/128.out build/256.out build/512.out; [ $e = 0 ] || exit 1
python3 calls.py || exit
plant() { rm -f "build/$1.out"; bash build.sh "$1" "$2" && echo "planted, $1: $(LD=$PWD/build/$1 python3 slots.py 128 quick 2>&1 | tail -1)" > "build/$1.out"; }
plant shared-local-monomial 's/RH(x),sLX)/RH(x),sUL)/g' &
plant zeros-not-forced 's/ S.tail(w\[i\]);//' &
plant shared-test-monomial 's/a2=SC(c,sLA+14)/a2=SC(c,sLA+13)/' &
plant digest-cut-short 's|1,0,s.wd/2,d)|1,0,s.wd/2-1,d)|' &
plant last-lane-untied 's/ul,1,26,s.p/ul,1,25,s.p/' &
plant wrong-gate 's/Q\[8\]={1,4,16,64,0x1b,0x6c,0xab,0x9a}/Q[8]={1,4,16,64,0x1b,0x6c,0xab,0x9b}/' & wait
for x in shared-local-monomial zeros-not-forced shared-test-monomial digest-cut-short last-lane-untied wrong-gate; do cat build/$x.out && ! grep -q "failed: none" build/$x.out || exit 1; done
