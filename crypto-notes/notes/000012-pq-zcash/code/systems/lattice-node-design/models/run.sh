#!/bin/bash
# run.sh DIR [NAME ...]: builds into DIR and writes NAME.out here, and NAME_times.out for the programs that time.
# With no names it runs everything.
set -e; S=$(cd "$(dirname "$0")" && pwd); mkdir -p "${1:?usage: run.sh DIR [NAME ...]}"; B=$(cd "$1" && pwd); shift
ALL="ledger_model wallet_schedule retry_rule relay_cases relay_network replacing_relays moving_price hash_sketch
     theft_search relay_search hint_rate builder_run builder_network chunk_costs half_width"
machine() { echo "one core of $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs), g++ $(g++ -dumpversion)"; }
alone() { g++ -O3 -march=native -std=gnu++17 -fopenmp -pthread -w "$S/$1.cpp" -o "$B/$1" -lcrypto; }
on_prototype() { # links against the prototype's kernels, which ../build.sh compiles
  bash "$S/../build.sh" "$B" none
  (cd "$B"; g++ -std=gnu++17 -O3 -march=native -DFASTMUL -w -fno-strict-aliasing -DREAL -DLGE=12 -DGAP=128 -DXG_=64 \
    -Inode "$S/$1.cpp" kernels.o mask_kernels.o slot-kem/target/release/libslot_kem.a \
    -lcrypto -lgmpxx -lgmp -lpthread -ldl -o "$1")
}
ulimit -s 65536; export FIXED_SEED=1
for p in ${@:-$ALL}; do
  [[ " $(echo $ALL) " = *" $p "* ]] || { echo "no program $p" >&2; exit 1; }
  case $p in
    theft_search) alone $p; "$B/$p" 4 > "$S/$p.out" ;;
    relay_search) alone $p; "$B/$p" > "$S/$p.out" ;;
    hint_rate) alone $p; "$B/$p" 200 2000 2000 > "$S/$p.out" ;;
    builder_network) alone $p; "$B/$p" 48 63 65 60 3.3 > "$S/$p.out" ;; # from builder_run_times.out
    builder_run) on_prototype $p; machine > "$S/${p}_times.out"
      for a in "16 3712" "36 3333" "40 300"; do (cd "$B"; ./$p $a); done > "$S/$p.out" 2>> "$S/${p}_times.out" ;;
    chunk_costs | half_width) on_prototype $p; machine > "$S/${p}_times.out"
      (cd "$B"; ./$p) > "$S/$p.out" 2>> "$S/${p}_times.out" ;;
    *) python3 -B "$S/$p.py" > "$S/$p.out" ;;
  esac
done
