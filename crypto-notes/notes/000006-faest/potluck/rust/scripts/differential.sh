#!/bin/sh
# Compares the single signer with the FAEST team's reference code on random and extreme inputs, in a build
# for AVX2 and in one for this processor. Afterwards it plants faults; the comparison must find every one.
#
#   scripts/differential.sh path/to/faest-ref      with a meson build in path/to/faest-ref/build
#
# It prints results/differential.md. ROUNDS is the key count for each parameter set (2048).
set -eu
library=$(realpath "$1")/build/libfaest.so
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
build() { cargo build -q --locked --release -p faest --example differential --target-dir "$1"; }

for cpu in x86-64-v3 native; do
    RUSTFLAGS="-Ctarget-cpu=$cpu -Ctarget-feature=+aes,+pclmulqdq" build "target/$cpu"
    "target/$cpu/release/examples/differential" "$library" >"$work/$cpu"
done
cmp "$work/x86-64-v3" "$work/native" >&2
printf '# Comparison with the reference code\n\nA cell gives the cases in which both sides said yes, and those in which both said no. No case had different answers.\n\n'
cat "$work/native"

printf '\n| Planted fault | Found by |\n| --- | --- |\n'
while IFS='|' read -r name file change; do
    rm -rf "$work/copy" && mkdir "$work/copy" && cp -R .cargo Cargo.* rust-toolchain.toml crates "$work/copy"
    sed -i "$change" "$work/copy/crates/faest/src/$file"
    ! cmp -s "crates/faest/src/$file" "$work/copy/crates/faest/src/$file" || { echo "not planted: $name" >&2; exit 1; }
    (cd "$work/copy" && build "$work/target")
    ROUNDS=64 "$work/target/release/examples/differential" "$library" >/dev/null 2>"$work/log" || true
    found=$(sed -n 's/.*failed: \(.*\): .* verdict.*/\1/p' "$work/log" | sort -u | paste -sd ';' | sed 's,;,; ,g')
    [ -n "$found" ] || { echo "missed: $name" >&2; exit 1; }
    echo "| $name | $found |"
done <<'END'
the padding is not checked|signature.rs|s/if excess != 0/if false/
the parser ignores trailing bytes|signature.rs|s/bytes.len() != params.signature_bytes()/bytes.len() < params.signature_bytes()/
the last comparison leaves out the grinding bits|verify.rs|s/output(ctr) == chall3.to_bytes()/output(ctr)[..15] == chall3.to_bytes()[..15]/
the parser takes a long opening|signature.rs|s/bytes.len() != params.signature_bytes()/bytes.len() < params.signature_bytes()/; s/split_at(16 \* params.t_open)/split_at(rest.len() - 36)/
a key may have both low bits set|keys.rs|s/k\[0\] & 3 == 3/false/
only 600 bytes of the message are hashed|keys.rs|s/absorb(message)/absorb(\&message[..message.len().min(600)])/
the counter of the PRG carries into the next word|tree.rs|s/Gf128::from_bytes(\*iv).add_words(\[counter, 0, 0, tweak\])/Gf128::new(u128::from_le_bytes(*iv).wrapping_add(counter.into())).add_words([0, 0, 0, tweak])/
the verifier reads 24 bits of the grinding counter|challenge.rs|s/absorb(&ctr.to_le_bytes())/absorb(\&(ctr % (1 << 24)).to_le_bytes())/
the verifier refuses to have leaf 0 of vector 1 hidden|verify.rs|s/^        let tree = Tree::reconstruct/        if chall3.hidden_leaf(1) == 0 { return false; }\n&/
END
