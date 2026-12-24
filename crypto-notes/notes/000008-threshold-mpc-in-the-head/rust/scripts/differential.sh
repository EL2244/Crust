#!/bin/sh
# Compares the single signer with the MQOM team's reference code, on all its known answers and on random
# and extreme inputs, in a build for AVX2 and in one for this processor. After that it plants faults,
# and the comparison must find every one.
#
#     sh scripts/differential.sh MQOM_TREE
#
# It prints results/differential.md. ROUNDS is the number of keys per parameter set (2048).
set -eu
tree=$(realpath "$1")
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
build() { cargo build -q --locked --release -p mqom --example differential --target-dir "$1"; }

for set in gf16-fast-ct gf16-short-ct; do
    sh ../code/reference/build_mqom.sh "$tree" "mqom-$set" "$work/mqom-$set.so"
    cp -R "$tree" "$work/tree"
    (cd "$work/tree" && make -s MQOM3_VARIANT="cat1_$(echo $set | tr - _)" kat_gen && ./kat_gen) >"$work/log" 2>&1 ||
        { cat "$work/log" >&2; exit 1; }
    mv "$work"/tree/PQCsignKAT_*.rsp "$work/mqom-$set.rsp"
    rm -rf "$work/tree"
done
for cpu in x86-64-v3 native; do
    export RUSTFLAGS="-Ctarget-cpu=$cpu -Ctarget-feature=+aes,+pclmulqdq"
    build "target/$cpu"
    "target/$cpu/release/examples/differential" "$work" >"$work/$cpu"
    MQOM_VECTORS=$work cargo test -q --locked --release -p mqom --test known_answers --target-dir "target/$cpu" \
        -- --nocapture >"$work/log"
    echo >>"$work/$cpu" && grep -o 'gf16.*known answers' "$work/log" | sort | sed 's/^/- /' >>"$work/$cpu"
done
cmp "$work/x86-64-v3" "$work/native" >&2
printf '# Comparison with the reference code\n\nA cell gives the cases in which both sides said yes, and those in which both said no. No case had different answers.\n\n'
cat "$work/native"

printf '\n| Planted fault | Found by |\n| --- | --- |\n'
mkdir -p "$work/notes/000008" && ln -s "$(realpath ../../000006-faest)" "$work/notes"
while IFS='|' read -r name file change; do
    copy=$work/notes/000008/rust
    rm -rf "$copy" && mkdir "$copy" && cp -R Cargo.* rust-toolchain.toml crates "$copy"
    sed -i "$change" "$copy/crates/mqom/src/$file"
    ! cmp -s "crates/mqom/src/$file" "$copy/crates/mqom/src/$file" || { echo "not planted: $name" >&2; exit 1; }
    (cd "$copy" && build "$work/target")
    ROUNDS=64 "$work/target/release/examples/differential" "$work" >/dev/null 2>"$work/log" || true
    found=$(sed -n 's/.*failed: \(.*\): .* verdict.*/\1/p' "$work/log" | sort -u | paste -sd ';' | sed 's,;,; ,g')
    [ -n "$found" ] || { echo "missed: $name" >&2; exit 1; }
    echo "| $name | $found |"
done <<'END'
the verifier ignores one trailing byte|keys.rs|s/signature.len() != params.signature_bytes()/signature.len() \/ 2 != params.signature_bytes() \/ 2/
the verifier asks for one zero bit less|keys.rs|s/Challenge::derive(params,/Challenge::derive(\&Params { grinding: params.grinding - 1, ..*params },/
only 600 bytes of the message are hashed|hash.rs|s/xof(3).absorb(message)/xof(3).absorb(\&message[..message.len().min(600)])/
24 bits of the grinding counter are encrypted|challenge.rs|s/u128::from(first + k as u32)/u128::from((first + k as u32) % (1 << 24))/
the verifier refuses the point zero|keys.rs|s/^        let mut opening = blocks/        if challenge.hidden.contains(\&0) { return false; }\n&/
END
