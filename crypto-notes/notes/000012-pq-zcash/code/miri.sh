#!/bin/bash
# miri.sh: the tests of Rust with unsafe code that Miri finishes in minutes, built for AVX-512 and GFNI. dynamic.sh calls it.
# Miri interprets these instructions, so any processor will do. Whole proofs are too long for it.
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=icelake-server"
one() { # folder, choice of tests, names; each name must match a test
    cd "$1" && out=$(cargo miri test -q $2 -- $3 < /dev/null) || { echo "$out"; return 1; }
    echo "$out"
    [ $(awk '/^test result/ { n += $4 } END { print n }' <<< "$out") -ge $(wc -w <<< "$3") ]
}
control=$(mktemp -d) || exit # a planted fault, which Miri must report
cargo new -q --vcs none --lib $control/c
echo '#[test] fn t() { let v = vec![1u8; 2]; assert!(unsafe { *v.as_ptr().add(2) } != 9) }' > $control/c/src/lib.rs
(cd "$control/c" && cargo miri test -q 2>&1) | grep -q 'Undefined Behavior' || exit 1
rm -r "$control"
export -f one
xargs -d '\t' -n 3 -P "${JOBS:-$(nproc)}" bash -c 'one "$@"' one < <(tr '\n' '\t' << END
shared/shifted-keys	--test ring	keccak_vectors codes_invert products_are_negacyclic
shared/key-proof	--test key_proof	published_hash_values
shared/cell-prototype	-p delivery --lib	cshake
shared/cell-prototype	-p prover --lib	agrees_with_the_field
shared/cell-prototype	-p prover --test basic	hash_is_keyed_blake3_xof field_laws encoding_is_reed_solomon simulation_branch_needs_a_preimage
shared/sealed-cells	-p sc-reference --lib	embedding
shared/sealed-cells	-p sc-seal --lib	field
shared/sealed-cells	-p sc-trie --test attacks	second_encodings zero_sent_as_a_hash
shared/blake3-proof	-p walk --test signature	hash_matches_blake3_crate field
shared/blake3-proof	-p prover --test basic	hash_is_keyed_blake3_xof field_laws encoding_is_reed_solomon simulation_branch_needs_a_preimage
shared/recursive-proof	-p prover --lib	vectors
shared/recursive-proof	-p ledger --lib	vectors
shared/recursive-proof	-p ledger --test rules	encodings
short-proofs/deal-leave-batching	--test parts	lane_is_blake3
recursion/shared-challenge-batch-proofs/prover	--test protocol	hash_is_blake3
recursion/pinned-folding-level/prover	--test proofs	shapes_fit_the_tweak
systems/hash-node-design/prototype	-p facts --lib	gadgets_agree_with_values
shared/cell-prototype	-p base --test kat	kat
shared/cell-prototype	-p delivery --test gauss	oracles_are_cshake
short-proofs/blake3-leaf-proof/hashes	--test basic	field_laws encoding_is_reed_solomon simulation_branch_needs_a_collision
short-proofs/packed-bit-rounds	--test algebra	rounds_and_duality
END
)
