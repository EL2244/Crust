# run.sh : after ../approval/run.sh
set -e;cd "$(dirname "$0")";mkdir -p build;g++ -O2 -march=native -fno-strict-aliasing -w -I../approval body.cpp -o build/body
python3 approval.py ../approval/build/vectors.jsonl prove;python3 approval.py ../approval/build/false.jsonl;python3 negatives.py;python3 ranks.py
