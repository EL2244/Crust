#!/bin/sh
# run.sh chain | faults | times [DIR]: needs AVX-512, g++, about 3 GB of memory and 2 GB in DIR
set -e
here=$(cd "$(dirname "$0")" && pwd); dir=${2:-/tmp/stock-mldsa-proof}; bin=$here/target/release
export RUSTFLAGS="-C target-cpu=native"
cargo build -q --release --manifest-path "$here/Cargo.toml"
for v in seeded cube-root; do
  [ -f $dir/$v/key ] || sh "$here/../../../shared/recursive-proof/circuits.sh" $v $dir/$v > /dev/null
  echo "variant $v"
  for f in Y X; do
    mkdir -p $dir/$v-$f
    case $1 in
      chain) $bin/chain $f $dir/$v $dir/$v-$f 70;;
      faults) $bin/faults $f $dir/$v-$f;;
    esac
  done
  if [ $1 = times ]; then
    for mode in steps "wide 75 128"; do
      [ "$mode" = steps ] || [ $v = seeded ] || continue
      $bin/times hash $dir/$v $mode
      for f in Y X; do $bin/times $f $dir/$v-$f $mode; done
    done
  fi
done
