# load.sh : the load runs of the page, J at a time; prints each run's header, blocks and results
cd "$(dirname "$0")"; d=build/load; mkdir -p $d; ulimit -s 262144
for s in Q M; do [ -e ../../systems/logged-design/chain/build/cache/releases-$s-stub/h8 ] || BR=0:$s:256 NP=${J:-2} python3 releases.py > /dev/null || exit 1; done
R="Q,10,6,1 Q,12,6,1 Q,10,3,1 Q,12,3,1 M,10,6,1 M,12,6,1 M,10,3,1 M,12,3,1 M,12,6,0 M,12,3,0"      # stage, rate, cores, yield
echo $R | tr ' ' '\n' | xargs -P${J:-2} -I{} bash -c 'IFS=, read s r c y <<< {}; BR=0:$s:256 RATE=$r CORES=$c YIELD=$y python3 load.py > '$d'/{} 2>&1'
for r in $R; do cat $d/$r; done
