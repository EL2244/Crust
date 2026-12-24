# Writes the tables, the kernels and both outputs. NP: processes.
cd "$(dirname "$0")"; python3 tables.py; python3 kernels.py; python3 run.py 200 > run.out; python3 faults_run.py 10 3000 > faults_run.out
