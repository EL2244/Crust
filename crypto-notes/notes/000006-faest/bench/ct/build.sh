#!/bin/bash
# build.sh OUT CPU...: the tools, and OUT/CPU/@/faest.so for each CPU (a name that rustc takes for target-cpu)
set -e
export here=$(cd "$(dirname "$0")" && pwd) out=$(realpath -m "$1"); shift
export tools=$here/../../../../tools/ct
make -s -C "$tools"
cd "$here/../../potluck/rust" # for rust-toolchain.toml
rm -rf "${here:?}/target/rust"; mkdir -p "$here/target/rust"; cp -rp Cargo.toml crates "$here/target/rust"
mkdir -p "$out"; python3 "$here/public.py" "$here/target/rust/crates" > "$out/outcomes.txt"
if [ -n "$PLANTED" ]; then # controls: no clearing, no MXCSR, a mask by a branch, a comparison that stops early
    src=$here/target/rust/crates/tf-core/src
    sed -i -E '/^ +(clear_registers|burn::<N>)\(\);/d; s/0x1fbfu32/0x1f80u32/' "$src/guard.rs"
    sed -i -E 's/black_box\(u64::from\(bit\)\).wrapping_neg\(\)/if bit { black_box(u64::MAX) } else { 0 }/
        s/black_box\(a.iter\(\).zip\(b\).fold.*/a.iter().zip(b).all(|(x, y)| black_box(x == y))/' "$src/ct.rs"
fi
# The flags are those of .cargo/config.toml.
printf '%s\n' "$@" | xargs -P "${JOBS:-2}" -I CPU bash -ec '
    RUSTFLAGS="-Ctarget-cpu=CPU -Cllvm-args=-x86-branches-within-32B-boundaries" \
        cargo build --locked -q --profile measure --manifest-path "$here/Cargo.toml" --target-dir "$here/target/CPU"
    bash "$tools/link.sh" "$out/CPU" faest "$here/target/CPU/measure/libct_adapter.a" -lpthread -ldl'
