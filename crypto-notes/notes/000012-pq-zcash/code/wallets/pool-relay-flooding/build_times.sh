# build_times.sh THREADS : build_times.py in both stages, after the chain's build.sh
cd "$(dirname "$0")"; ulimit -s 262144
for s in Q M; do THR=$1 python3 build_times.py $s | grep -v '^REAL'; done
