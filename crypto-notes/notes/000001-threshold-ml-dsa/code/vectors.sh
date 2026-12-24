#!/usr/bin/env bash
# Runs the full list of test cases for ML-DSA, SHA-3, SHAKE and cSHAKE that common/mldsa/vectors/make.py writes.
#
# Use: vectors.sh ACVP WYCHEPROOF SHA3 [crates] [lean] [machine]
# The three folders are those of common/mldsa/vectors/make.py. The parts are the crates mldsa and aggregate-list, the
# definitions in lean/Fips204, and the programs in machine/ with their planted faults. With no part named
# all three run, and with RECORD set their output is stored in ../results, as a record for this architecture.
# JOBS sets the number of processes. The last line is pass or fail.
set -u -o pipefail
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
note=$(cd "$(dirname "$0")/.." && pwd)
[ $# -ge 3 ] || { sed -n '2,8p' "$0"; exit 2; }
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
cases=$work/cases.txt bad=0
python3 -B "$note/code/common/mldsa/vectors/make.py" "$1" "$2" "$3" full > "$cases" || { echo fail; exit 1; }
shift 3
cd "$note" || exit 2
covers=(code/vectors.sh code/common/mldsa/{build.rs,src,tests/common,tests/vectors.rs,vectors/make.py} code/aggregate/list/{src,tests/vectors.rs}
  code/aggregate/simd/src code/common/ct/src code/.cargo code/rust-toolchain.toml
  lean/Fips204/{Run,Statement/{Keccak,Algorithms}.lean} lean/Common/{Basic,Seal}.lean lean/run/{Vectors.lean,keccak-more.txt,edges.txt,vectors.sh}
  ../000014-standards/lean/Standards/{Basic,Basic/Recompile,Pseudocode,Fips180,Fips180/Fast,Fips202,Fips202/{Fast,Functions},Fips204,Rfc9861,Sp800185}.lean
  lean/lean-toolchain
  machine/{quorum-65,quorum-87,chained-65,chained-44}/moulin/{gen/c,gen/rust/src,binary/{gen,mklib.sh},ref/mldsa.py}
  machine/quorum-*/moulin/gen-{phase,batch} machine/kit/{build.sh,drv,dsa*,impl.py})
exec > >(tee "$work/out")
echo "$(uname -m), $(lscpu | sed -n 's/^Model name: *//p'); $(cd code && rustc -V | cut -d' ' -f1-2); gcc $(gcc -dumpfullversion)"
grep '^#' "$cases"
echo "$(grep -cvE '^(#|key )' "$cases") cases, sha256 $(sha256sum < "$cases" | cut -c1-64)"

# crate NAME CASES [PROCESSOR]
crate() {
  local host name="$1${3:+ for $3}" flags=()
  host=$(cd code && rustc -vV | sed -n 's/^host: //p')
  [ -z "${3:-}" ] || flags=(--target "$host" --config "target.$host.rustflags=['-Ctarget-cpu=$3']")
  (cd code && MLDSA_CASES=$2 cargo test --locked -q -p "$1" --test vectors "${flags[@]}" -- --nocapture 2>&1) |
    sed -nE "s/^\.*([0-9]+ cases|refused.*)/$name: \1/p; s/^test result: (.* failed);.*/$name: \1/p; /panicked|^failed:|^error/p"
}
for part in ${@:-crates lean machine}; do
  echo "== $part"
  case $part in
    crates)
      crate mldsa "$cases" || bad=1
      # aggregate-list takes a case of HashML-DSA.Verify as its M'. Its kernels follow the processor that the build names.
      awk '$1 == "hashverify" { sub(/-/, "", $5); $5 = sprintf("01%02x", length($5) / 2) $5 "06096086480165030402" $6 $7
        print "verifyint", $2, $3, $4, $5, $8, $9; next } 1' "$cases" > "$work/list.txt" || bad=1
      for cpu in "" $([ "$(uname -m)" != x86_64 ] || echo x86-64-v3 native); do
        crate aggregate-list "$work/list.txt" "$cpu" || bad=1
      done ;;
    lean)
      # lean/check.sh --vectors runs the planted changes, on cases.txt.
      PLANTS=no bash lean/run/vectors.sh "$cases" || bad=1 ;;
    machine)
      bash machine/kit/dsa.sh "$cases" "$work/machine" || bad=1 ;;
    *) exit 2 ;;
  esac
done
[ $bad = 0 ] || { echo fail; exit 1; }
[ -z "${RECORD:-}" ] || [ $# != 0 ] || python3 -B ../../tools/check/record.py write vectors "results/vectors-$(uname -m).txt" PASS "${covers[@]}" < "$work/out" || exit 1
echo pass
