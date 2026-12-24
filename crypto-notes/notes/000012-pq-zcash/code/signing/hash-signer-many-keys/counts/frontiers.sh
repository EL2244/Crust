# frontiers.sh : wide, narrow and all-16-byte sets of the recursive design; searched 16-byte sets of the flat design
cd "$(dirname "$0")" || exit 1
for a in "24 24 24 152 154.2 2 0" "16 24 24 128 160 2 0" "16 16 16 127 129.3 4 0"; do python3 frontier_recursive.py $a || exit 1; done
python3 frontier_flat.py K12 16 16 128 129.3 0 5.25 full 0 0
