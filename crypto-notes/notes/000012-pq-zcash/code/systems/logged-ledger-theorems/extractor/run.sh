# builds and runs all programs of this folder
set -e; cd "$(dirname "$0")"
for p in extractor fill_cost; do g++ -O3 -std=c++17 -o $p $p.cpp || exit 1; done
(python3 laws.py 1100 honest coins digests columns heads second climb toplies topmiss deep mix honest32 toplies32 lowlies32 mix32
python3 laws.py 440 c_head c_held c_second c_live c_live32 c_sum c_kind c_dev c_col c_bad second256 c_valid c_root) > laws.out
for s in 1 2 3 4 5 6; do ./fill_cost $s 20000; done > fill_cost.out
