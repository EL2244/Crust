# run.sh [STEP..] : the tests of both Lean validators against the prototype; each step writes STEP.out. Steps: chains busy shapes spoiled salted device claims limits scan times (default: all). J = processes
cd "$(dirname "$0")"; H=$PWD; C=$H/../logged-design/chain; R=$H/build/run; mkdir -p $R; ulimit -s 262144; export J=${J:-4} LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
[ -x build/column_tests ] || bash build.sh || exit 1; [ -f $C/build/lib/libseal.so ] || bash $C/build.sh || exit 1
set -E; trap bad=1 ERR      # the exit status is 1 if a command of a step fails
chains(){ rm -rf "$R/chains"; bash chains.sh $R/chains; bash compare.sh $R/chains; }
busy(){ rm -rf "$R/busy"; mkdir -p $R/busy; REAL=lans THR=$J SIZES=20,30 STOPS=8 LEN=44 python3 honest.py $R/busy/busy; python3 export_files.py $R/busy/busy.ch $R/busy/files; LEAN_NUM_THREADS=$J bash compare.sh $R/busy; }
shapes(){ rm -rf "$R/shapes"; mkdir -p $R/shapes; for k in 64 256; do BR=0:Q:$k THR=$J python3 shapes.py $R/shapes/$k.ch ${MAX:-2097152}; python3 export_files.py $R/shapes/$k.ch $R/shapes/files; done; J=4 LEAN_NUM_THREADS=$J bash compare.sh $R/shapes; }
salted(){ export GSALT=${GSALT:-$(head -c 16 /dev/urandom | od -An -tx1 | tr -d ' \n')}; echo salt $GSALT; rm -rf "$R/salt" "$R/salted"; bash salted.sh $R/salt $GSALT || return 1; S=$R/salt/code/systems
  bash $S/logged-design/chain/build.sh > /dev/null; PICK='walks\|honest.py\|branch' SEED0=100 WALKS=4 HONEST=4 ALT=4 bash $S/lean-validator-trust/chains.sh $R/salted
  CHAIN=$S/logged-design/chain bash compare.sh $R/salted; echo "one of these chains without the salt:" $(GSALT= build/validate $R/salted/honest2.ch $R/salted/files | sed 's/ [0-9]* ms//g'); unset GSALT; }
spoiled(){ rm -rf "$R/spoil" "$R/spoiled"; mkdir -p $R/spoil $R/spoiled; cp -r $C/seal $C/node $R/spoil; mkdir -p $R/spoil/build/lib; cp $C/build/lib/*.so $R/spoil/build/lib; cp $C/build/validate $R/spoil/build
  sed -i 's|^  .*w.root(code.commit()|  { int t = 0, b = 0; if (getenv("SPOIL")) sscanf(getenv("SPOIL"), "%d %d", \&t, \&b); if (t == (int)j + 1) ((u8*)\&code.coef[0])[b / 16 * 64 + b % 16] ^= 1; }\n&|' $R/spoil/seal/levels_prove.h; grep -q SPOIL $R/spoil/seal/levels_prove.h || { echo "levels_prove.h did not take its edit" >&2; return 1; }
  (cd "$C" || exit; g++ -std=c++17 -O3 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -shared -fPIC -fvisibility=hidden $R/spoil/seal/{library,back}.cpp -o $R/spoil/build/lib/libseal.so -pthread -ldl)
  export LD=$R/spoil/build/lib; THR=$J python3 spoiled.py $R/spoiled/spoiled.ch; python3 export_files.py $R/spoiled/spoiled.ch $R/spoiled/files; unset LD; LEAN_NUM_THREADS=$J CHAIN=$R/spoil bash compare.sh $R/spoiled; }
scan(){ for x in lean-validator-trust/CodeScan/ScanRun lean-supply-reduction/CodeScan/CodeScanRun; do python3 ../../shared/lean-native/build.py systems/${x%%/*} ../../../lean/systems/$x.lean - > $R/scan
  echo ${x%%/*}; grep -E '^(1[.]|own flags|recursive|core (partial|axiom)|apply the log)' $R/scan; sed -nE 's/^2[.] (ByteValidator.(SealLevels.pass|Tables.keep)):.*; (meets [^;]*);.*/\1 \3/p' $R/scan; done; }
device(){ python3 device_trials.py $R/trials 81; LEAN_NUM_THREADS=$J build/device $R/trials; echo "control, one input bit altered:" $(build/device $R/trials.control); }
claims(){ for f in $R/chains/*.json; do echo $(basename $f .json); build/claims ${f%.json}.ch $f; done
  for k in notes,4 notes,2 accts,0 plans,10 pressed,1; do python3 -c "import json, sys; j = json.load(open('$R/chains/honest2.json')); k, i = '$k'.split(','); x = j[k][0]; x[int(i)] = x[int(i)] - 1 if type(x[int(i)]) is int else '00' * 32; json.dump(j, open('$R/control.json', 'w'))"
    echo "control, field $k altered:" $(build/claims $R/chains/honest2.ch $R/control.json | tail -1); done; }
full(){ mkdir -p $R/full; [ -f $R/full/full.ch ] || FULL=910 BR=0:Q:256 THR=$J python3 shapes.py $R/full/full.ch > /dev/null; python3 export_files.py $R/full/full.ch $R/full/files; }
limits(){ full; LEAN_NUM_THREADS=$J bash limits.sh $R/chains; for k in 64 256; do BR=0:Q:$k REAL=lans python3 -c "import sys; sys.path.insert(0, '$C'); from ledger import *; P = lib(1); P.sites([]); b = open(P.files + '/tabs', 'rb').read(); open('$R/table$k', 'wb').write(b[72:72 + num(b[64:72])])"; done; build/column_tests $R/table64 $R/table256; }
times(){ full; bash times.sh $R; }
for s in ${@:-chains busy shapes spoiled salted device claims limits scan times}; do $s > $s.out 2> $R/$s.err; done; exit ${bad:-0}
