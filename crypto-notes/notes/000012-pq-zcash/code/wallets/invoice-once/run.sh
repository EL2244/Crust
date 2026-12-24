# Writes every .out file. JOBS sets the number of processes.
set -e
cd "$(dirname "$0")"
export PYTHONHASHSEED=0
python3 costs.py > costs.out
python3 search.py full 4 > search_full.out
python3 search.py mutants 4 > search_mutants.out
python3 aimed.py > aimed.out
python3 hostile.py full 30000 > hostile_full.out
python3 hostile.py mutants 5000 > hostile_mutants.out
python3 honest.py full 30000 > honest_full.out
python3 honest.py mutants 5000 > honest_mutants.out
