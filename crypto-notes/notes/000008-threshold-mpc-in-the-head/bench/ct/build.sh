#!/bin/bash
# build.sh OUT CPU...: the tools, and OUT/CPU/@/mqom.so for each CPU (a name that rustc takes for target-cpu)
set -e
here=$(cd "$(dirname "$0")" && pwd) out=$(realpath -m "$1"); shift
export here out
export tools=$here/../../../../tools/ct; six=$here/../../../000006-faest
make -s -C "$tools"
cd "$here/../../rust" # for rust-toolchain.toml
# Copies of the crates, which tell the taint tools what becomes public, and whose private functions the adapter can call.
rm -rf "${here:?}"/target/{rust,potluck}; mkdir -p "$here"/target/{rust,potluck} "$out"
cp -rp crates "$here/target/rust"; cp -rp "$six"/potluck/rust/{Cargo.toml,crates} "$here/target/potluck"
sed 's|\.\./\.\./000006-faest/potluck/rust|../potluck|' Cargo.toml > "$here/target/rust/Cargo.toml"
python3 "$six/bench/ct/public.py" "$here/target/potluck/crates" "$here/public.py" > "$out/outcomes.txt"
sed -i -E 's/pub\(crate\)/pub/; s/^mod [a-z]+;/pub &/' "$here"/target/rust/crates/*/src/*.rs
if [ -n "$PLANTED" ]; then # controls: no clearing, no MXCSR, comparisons that stop early, a branch on a node of a tree
    src=$here/target/potluck/crates/tf-core/src
    sed -i -E '/^ +(clear_registers|burn::<N>)\(\);/d; s/0x1fbfu32/0x1f80u32/' "$src/guard.rs"
    sed -i -E 's/black_box\(a.iter\(\).zip\(b\).fold.*/a.iter().zip(b).all(|(x, y)| black_box(x == y))/' "$src/ct.rs"
    sed -i -E '/^pub fn psi/a if seed.to_u128() >> 127 == 1 { std::hint::black_box(()); }' "$here/target/rust/crates/mqom/src/tree.rs"
    sed -i -E 's/^    mac == (.*)/    mac.to_bytes().iter().zip((\1).to_bytes()).all(|(x, y)| std::hint::black_box(*x == y))/' \
        "$here/target/rust/crates/mqom-threshold/src/answer.rs"
fi
# The flags are those of .cargo/config.toml. PROFILE=release gives the other profile.
export profile=${PROFILE:-measure}
printf '%s\n' "$@" | xargs -P "${JOBS:-2}" -I CPU bash -ec '
    RUSTFLAGS="-Ctarget-cpu=CPU -Cllvm-args=-x86-branches-within-32B-boundaries --cap-lints=allow" \
        cargo build --locked -q --profile $profile --manifest-path "$here/Cargo.toml" --target-dir "$here/target/CPU"
    bash "$tools/link.sh" "$out/CPU" mqom "$here/target/CPU/$profile/libct_adapter.a" -lpthread -ldl'
