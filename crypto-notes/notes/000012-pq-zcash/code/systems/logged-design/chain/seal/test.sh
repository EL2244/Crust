# test.sh : steps 1 to 3, refusals before the proof, and whole proofs on real payments (after build.sh). Steps 4 and 5 and the items have tests of their own
cd "$(dirname "$0")/.." || exit 1; T=build/seal; mkdir -p $T; ulimit -s 262144; export THR=${THR:-4}
G="g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -pthread"
$G seal/test_front.cpp -o $T/front & P=$!; $G seal/test_lists.cpp seal/back.cpp -o $T/lists -ldl || exit 1; wait $P || exit 1
echo "== steps 1 to 3 on random programs"; $T/front || exit 1
python3 seal/dump_items.py Q 64 $T/items || exit 1; $T/lists $T/items build/lib $T/work || exit 1
for p in Q M; do echo "== whole proofs, stage $p"; python3 seal/test_seal.py $p || exit 1; done
