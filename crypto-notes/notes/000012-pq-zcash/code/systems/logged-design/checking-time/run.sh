# run.sh: after bash build.sh in ../chain; THR = processes for proving. Writes times.txt, fit.out and other_charges.out
cd "$(dirname "$0")"; ulimit -s 262144
[ -f ../chain/build/lib/libhash.so ] || { echo "run bash build.sh in ../chain first" >&2; exit 1; }
for s in Q M; do for l in 38 342; do python3 measure.py $s $l; done; done > times.txt
python3 fit.py times.txt > fit.out
{ python3 other_charges.py; python3 ../chain/era_close.py 60000000 | tail -1; } > other_charges.out
