#!/bin/bash
# times.sh build [DIR [NAME...]]   compiles the timed configurations into DIR (default ../build)
# times.sh run   [DIR [NAME...]]   runs them and writes NAME_times.out beside this script
# JOBS sets the number of parallel compilations. PIN is put before each run, as in PIN="taskset -c 2".
S=$(cd "$(dirname "$0")" && pwd)
MODE=$1; B=${2:-$S/../build}; shift; shift

FULL="-DREAL -DLGE=12 -DGAP=128 -DXG_=64"        # the full epoch length and lifetime
NPLUS="-DGAPS -DVALTREE -DCD=16 -DCHUNK=1024"
STOCK="-DSTOCK -DSJN=0 -DNXL=18"
SMALL="-DLGE=5 -DGAP=8 -DXG_=4 -DMOCKNAME"       # the wallet and device, on ideal objects
SCENARIO="5 3600 1 2080"                         # 5 repeats a step, chunks of 3,600, large aggregates

# name | source | options | arguments | runs
CONFIGS="
scenario_cap          | node/end_to_end     | $FULL                             | $SCENARIO     | 3
scenario_nocap        | node/end_to_end     | $FULL -DNOCAP                     | $SCENARIO     | 3
scenario_zeropad      | node/end_to_end     | $FULL -DNOCAP -DZEROPAD           | $SCENARIO     | 3
scenario_nopad        | node/end_to_end     | $FULL -DNOCAP -DNOPAD             | $SCENARIO     | 3
scenario_stock        | node/end_to_end     | $FULL $STOCK                      | $SCENARIO     | 3
scenario_nplus        | node/end_to_end     | $FULL $NPLUS                      | $SCENARIO     | 3
scenario_nplus_stock  | node/end_to_end     | $FULL $NPLUS $STOCK               | $SCENARIO     | 3
scenario_ranked       | node/end_to_end     | $FULL -DSTAMPRULE                 | 5 3600 0 2080 | 3
scenario_noifma       | node/end_to_end     | $FULL -mno-avx512ifma             | $SCENARIO     | 3
chain_cap             | node/wallet_chain   | $FULL                             | 16            | 3
chain_nocap           | node/wallet_chain   | $FULL -DNOCAP                     | 16            | 3
chain_nopad           | node/wallet_chain   | $FULL -DNOCAP -DNOPAD             | 16            | 3
chain_nplus           | node/wallet_chain   | $FULL $NPLUS                      | 16            | 3
steps_cap             | $S/step_times       | $FULL                             | 11            | 3
steps_nocap           | $S/step_times       | $FULL -DNOCAP                     | 11            | 3
steps_zeropad         | $S/step_times       | $FULL -DNOCAP -DZEROPAD           | 11            | 3
steps_nopad           | $S/step_times       | $FULL -DNOCAP -DNOPAD             | 11            | 3
steps_noifma          | $S/step_times       | $FULL -mno-avx512ifma             | 11            | 3
year_cap              | $S/sync_year        | $FULL                             | 3600          | 3
year_nopad            | $S/sync_year        | $FULL -DNOCAP -DNOPAD             | 3600          | 3
device_l34            | node/device_costs   | $SMALL                            | 2             | 14
device_l34_noifma     | node/device_costs   | $SMALL -mno-avx512ifma            | 2             | 14
device_mk             | node/device_costs   | $SMALL                            | 1             | 14
device_iv             | node/device_costs   | $SMALL                            | 0             | 14
attest                | $S/../tests/attest  | $FULL                             | 5             | 3
attest_noifma         | $S/../tests/attest  | $FULL -mno-avx512ifma             | 5             | 3
joint_3               | node/joint          | -DREAL                            | 5 3           | 3
joint_7               | node/joint          | -DREAL                            | 5 7           | 1
randomness            | $S/randomness       | -DREAL -Wl,--wrap=EVP_EncryptUpdate | 101         | 3
second_fold           | $S/../tests/second_fold | -DREAL -DHOOKS                | 41            | 3
pad_leaks             | $S/../tests/pad_leaks | -DREAL -DHOOKS                  | times         | 3
trees_cap             | node/gap_files      | -DREAL -DGAPS                     | 20 5          | 3
trees_nopad           | node/gap_files      | -DREAL -DGAPS -DNOCAP -DNOPAD     | 20 5          | 3
trees_noifma          | node/gap_files      | -DREAL -DGAPS -mno-avx512ifma     | 20 5          | 1
"
trim(){ echo $*; }
wanted(){ [[ -z $WANT || " $WANT " = *" $1 "* ]]; }
WANT="$*"

compile(){ # name source options
  rm -f "$1"; local k=""; [[ $3 = *no-avx512ifma* ]] && k=_noifma
  g++ -std=gnu++17 -O3 -march=native -DFASTMUL -w -fno-strict-aliasing -Inode -I$S/../tests $3 $2.cpp \
    kernels$k.o mask_kernels$k.o slot-kem/target/release/libslot_kem.a \
    -lcrypto -lgmpxx -lgmp -lpthread -ldl -o $1
}

if [ "$MODE" = build ]; then
  bash $S/../build.sh $B none || exit 1; cd "$B" || exit 1
  for k in kernels mask_kernels; do
    [ ${k}_noifma.o -nt $S/../node/$k.cpp ] || clang++ -O3 -march=native -mno-avx512ifma \
      -mprefer-vector-width=512 -DFASTMUL -w -c node/$k.cpp -o ${k}_noifma.o || exit 1
  done
  while IFS='|' read name source options arguments runs; do
    name=$(trim $name); [ -n "$name" ] && wanted $name || continue
    while [ $(jobs -r | wc -l) -ge ${JOBS:-1} ]; do wait -n; done
    compile $name $(trim $source) "$options" &
    built="$built $name"
  done <<< "$CONFIGS"
  wait
  for n in $built; do [ -x $n ] || { echo "compiling $n failed" >&2; exit 1; }; done
else
  cd "$B" || exit 1; ulimit -s 65536; export FIXED_SEED=1
  while IFS='|' read name source options arguments runs; do
    name=$(trim $name); [ -n "$name" ] && wanted $name || continue
    [ -x ./$name ] || { echo "$name is not built: run times.sh build first" >&2; exit 1; }
    { echo "machine: $(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1), one core; $(g++ --version | head -1)"
      echo "build: $(basename $(trim $source)) $(trim $options); arguments: $(trim $arguments)"
      for r in $(seq $runs); do echo "run $r"; $PIN ./$name $arguments < /dev/null || exit 1; done
    } > $S/${name}_times.out
  done <<< "$CONFIGS"
fi
