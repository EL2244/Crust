# Builds everything and rewrites the outputs, except for the times in bench.out.
set -e
cd "$(dirname "$0")"
sh build.sh
bin/test > test.out
bin/test vectors > vectors.txt
python3 reference.py > reference.out
python3 mutants.py > mutants.out
python3 bounds.py > bounds.out
