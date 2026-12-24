#!/bin/sh
# sh run.sh counts | tests | bench: rewrites shapes.txt, shapes.out and counts.out; tests.out; bench.out
set -e
export RUSTFLAGS="-C target-cpu=native"
r() { cargo run -q --release --bin "$@"; }
case $1 in
counts) python3 shapes.py > shapes.out; r counts > counts.out ;;
tests) (cargo test --release --test attacks; cd ../selector; cargo test) 2>/dev/null | grep '^test ' | grep -v 'has been running' | sed 's/; 0 measured.*//' | sort > tests.out ;;
bench) export RAYON_NUM_THREADS=1
  (echo "one core of$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"; r bench cells; r bench certificate 1; r bench certificate 2; r bench merges) > bench.out ;;
esac
