# run.sh stub|real|device|sizes|times|traffic : the suites on stub proofs (after build.sh base); on real proofs of all four kinds (after build.sh); presses on the emulated device; lengths of block proofs over all shapes; bytes and times of whole blocks; a run at twelve payments a second. Coins of real and device runs read the built approval library, so their counts move with the compiler
cd "$(dirname "$0")"; ulimit -s 262144; export THR=${THR:-2}; P=python3; v(){ grep "^BLOCK\|^obj\|^upl\|^payee\|^left\|^reorg\|^M4\|^host\|^older\|^t \|^done\|^image\|Error\|Bad" | sed 's/ bytes.*//; s/^\(object\|M4 reply\) [0-9a-f]*/\1/'; }
[ -f "${LD:-build/lib}/libhash.so" ] || { echo "run build.sh first" >&2; exit 1; }
case $1 in
stub) bash scripted.sh; bash walks.sh; $P end_of_life.py; PF=Q $P end_of_life.py; TREE=1 $P end_of_life.py; $P edges_bytes.py; $P reorg_seam.py; $P steps.py; $P rivals.py; $P single_terms.py; $P era_close.py;;
real) export REAL=lans; for p in M Q; do SZ=1,16 BR=0:$p:256 $P blocks.py blocks | v; done; RG=16 $P blocks.py ring | v; $P blocks.py era | v; SW=16 $P blocks.py switch | v
 bash scripted.sh; bash walks.sh; $P smoke.py | grep table; $P rivals.py; $P steps.py; BR=0:Q:64+256 $P steps.py; bash compare.sh;;
device) export REAL=lans; $P blocks.py device | v; $P orders.py | grep -v "^  \|^REAL" | sed 's/ m [0-9a-f]* approval.* upload/ upload/; s/ bytes.*//';;
sizes) for p in M Q; do $P seal_lengths.py $p | grep ^LEN | cut -c5-; done;;
traffic) $P traffic.py | grep -v ^REAL;;
times) for p in Q M; do $P seal_times.py $p | grep -v ^REAL; done;;      # run_times_avx2.out: the same with LD=$PWD/build/avx2 SZ=910 RUNS=1, after AVX2=1 bash build.sh
esac
