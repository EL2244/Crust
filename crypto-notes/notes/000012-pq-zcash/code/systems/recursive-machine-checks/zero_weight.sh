#!/bin/sh
# zero_weight.sh DIR: DIR holds the circuits of the 81 kB variant (shared/recursive-proof/circuits.sh seeded DIR).
# Builds a copy of the prover in which the folds of seal and dn can give the weight zero to the claim about the child's circuit.
set -e
here=$(cd "$(dirname "$0")" && pwd); dir=$(cd "$1" && pwd); t=$(mktemp -d)
cp -r "$here/../.." $t/code; src=$t/code/shared/recursive-proof
cp -r "$dir" $t/faulty; cp "$here/zero_weight.rs" $src/prover/src/bin/
sed -i '/mu = powers(c, &tr.challenge()/a let mut mu = mu; if std::env::var("ZERO_WEIGHT").is_ok() \&\& pads.is_empty() \&\& ws.len() == 3 { mu[2] = Fv::default(); }' $src/prover/src/node.rs
grep -q ZERO_WEIGHT $src/prover/src/node.rs || { echo "node.rs did not take its edit" >&2; rm -rf "$t"; exit 1; }
CARGO_TARGET_DIR=$t/target cargo build -q --release --manifest-path $src/Cargo.toml --bin lay --bin zero_weight
${CHECK:-python3 "$here/../../../lean/build.py" --exe systems/recursive-machine-checks/tools/Check.lean} "$dir" > /dev/null || { echo "the check failed on the registry as specified (build failed?)" >&2; rm -rf "$t"; exit 1; }
echo "the registry as specified:"; $t/target/release/zero_weight "$dir"
export ZERO_WEIGHT=1
$t/target/release/lay $t/faulty > /dev/null
echo "with the zero weight:"; $t/target/release/zero_weight $t/faulty
${CHECK:-python3 "$here/../../../lean/build.py" --exe systems/recursive-machine-checks/tools/Check.lean} $t/faulty > $t/check.out || true
cat $t/check.out
[ -s $t/check.out ] || { echo "the check produced no output (build failed?)" >&2; rm -rf "$t"; exit 1; }
rm -rf "$t"
