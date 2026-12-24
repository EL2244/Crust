# run.sh : misfit chances at 16 and 18 nets, then the word model
set -e; cd "$(dirname "$0")"; mkdir -p build; gcc -O2 -w misfit.c -o build/misfit -lm; gcc -O2 -w key_misfit.c -o build/key -lm
build/misfit 16 8 800; build/misfit 18 0 720; for t in 1 2; do echo top layers at full length: $t; build/misfit 16 8 800 $t; done
build/key 0 45 45 18 1; build/key 0 43 45 18 1; build/key 1 42 50 16 1 4; build/key 2 42 50 16 1
python3 rows.py
