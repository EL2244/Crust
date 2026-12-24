# list_lengths.sh : list_lengths.py in both stages, after KS="128 256 512" bash build.sh in the chain's folder; THR = threads
cd "$(dirname "$0")" || exit 1; ulimit -s 262144; export THR=${THR:-4}
for s in Q M; do for k in 128+256 256+512; do python3 list_lengths.py $s $k || exit 1; done; done
