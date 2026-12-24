# scripted.sh : the scripted suite in both stages and on branch lists; REAL, LD, THR, SEED, J (processes) from the environment. Real runs use K 64 (one branch to 256)
export LC_ALL=C
cd "$(dirname "$0")" || exit 1; mkdir -p build/log || exit 1; ulimit -s 262144; export t=$REAL
[ -f "${LD:-build/lib}/libhash.so" ] || { echo "run build.sh first" >&2; exit 1; }
L="0:M:64/relation 0:M:64/validator 0:M:64/honest 0:Q:64/relation 0:Q:64/validator 0:M:64/device.windows.misc.once 0:Q:64/device.windows.misc.once 0:Q:64/honest 0:M:64/clear 0:Q:64/clear 0:M:64/host 0:Q:64/host 0:M:64/founding 0:Q:64/founding 0:M:64/caps 0:Q:64/caps 0:M:64/ranges 0:Q:64,40:M:64/branch 0:Q:64,40:Q:64:PRC=2:NSEAL=2/branch"
if [ "$(echo $REAL | tr -d a)" ]; then L="$L 0:M:64,40:M:256/branch"; for b in 0:Q:64,40:M:64 0:M:64,40:M:256; do BR=$b python3 -c "from ledger import *; lib(1); lib(2)" || exit 1; done; else L="$L 0:Q:64,49:M:64/branch 0:M:64,40:M:128/branch 0:M:2,54:M:4/branch 0:M:2+64+128/caps"; fi
echo $L | tr ' ' '\n' | xargs -P ${J:-2} -I{} bash -c 'x={}; [ ${x#*/} = ranges ] && unset DUMP; BR=${x%/*} SEC=$(echo ${x#*/} | tr . " ") python3 suite.py > build/log/suite$t-${x/\//-}.out 2>&1'; s=$?
F=$(for x in $L; do echo build/log/suite$t-${x/\//-}.out; done); grep -A3 "^FAIL\|^Trace\|^relation False" $F | grep -v "out-\(ok\|bit\|neg\|twice\) " | cut -c1-300; for k in ok bit neg twice FAIL COUNT; do echo -n "$k $(cat $F | grep -c "^$k ") "; done; echo "of $(echo $L | wc -w) runs;" $(grep -h ^flips $F)
grep -h ^IDLE $F | cut -c6- | tr ' ' '\n' | sort | uniq -c | awk -v n=$(echo $L | wc -w) '$1==n{printf "%s ",$2}END{print "(rules that no case bites in this mode; vcap.end: end_of_life.py)"}'
[ $s = 0 ] && ! grep -q ^FAIL $F
