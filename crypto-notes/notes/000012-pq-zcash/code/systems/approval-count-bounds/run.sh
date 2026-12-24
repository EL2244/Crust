# run.sh: writes every NAME.out but times.out and request_calls.out; JOBS = processes
cd "$(dirname "$0")" || exit 1
for f in honest_work tables kem plans coin_widths kept_bytes lengths quantum_table; do python3 $f.py > $f.out || exit 1; done
python3 one_run_algebra.py 4 > one_run_algebra.out
