# Writes the tables, the kernels and the outputs. NP: processes.
set -e; cd "$(dirname "$0")"; python3 tables.py; python3 kernels.py; python3 run.py 10 > run.out; python3 forge.py > forge.out; python3 faults_run.py 600 > faults_run.out
