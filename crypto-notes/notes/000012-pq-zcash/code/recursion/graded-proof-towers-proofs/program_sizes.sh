#!/bin/sh
# program_sizes.sh: compiles the short tower's circuit files into build/, and runs program_sizes.py on them
set -e
cd "$(dirname "$0")"; S=../../systems; I=$S/proof-tower-machine-checks/image; mkdir -p build
{ bash $I/tools.sh; sh $S/tower-specification/circuits/make.sh build/circuits; python3 $I/compile.py $I/main.txt build/circuits build/files; } > /dev/null
python3 program_sizes.py build/files
