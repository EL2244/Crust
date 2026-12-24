#!/usr/bin/env bash
# Verus over code/, as built for x86-64 and for aarch64, on an x86-64 host. Needs verus and cargo-verus
# 0.2026.11.02.8bf68ee (Z3 4.16.0) on PATH, or in the folder that VERUS_BIN names, Rust 1.99.1, which
# that release loads through rustup (REQUIREMENTS.md), and c++filt. The aarch64 part needs that target:
#   rustup target add aarch64-unknown-linux-gnu --toolchain 1.99.1
#   tools/verus.sh            for each target: compare tools/verus-trusted.txt and the text printed in Lean, verify
#                             with debug assertions off and on, and compare the code that Verus reads with
#                             that of plain rustc; run the wrong uses of the random source in verus_draws.py,
#                             and the callers in verus-client.rs and verus_ranges.py
#   tools/verus.sh --compare  compare the two files for x86-64, and stop
#   tools/verus.sh --record   rewrite these two files
set -euo pipefail
tools="$(cd "$(dirname "$0")" && pwd)"
bin="${VERUS_BIN:+$VERUS_BIN/}"
cd "$tools/../code"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}/verus" CARGO_INCREMENTAL=0
mkdir -p "$CARGO_TARGET_DIR"
out="$CARGO_TARGET_DIR"
release=0.2026.11.02.8bf68ee
verified=934
[[ "$("${bin}verus" --version)" == *"$release"* ]] || { echo "needs Verus $release" >&2; exit 1; }
rustc="$("${bin}verus" --print sysroot | sed -n 1p)/bin/rustc"

# CRATE SUFFIX LOG: the file that cargo built for CRATE.
built() {
    python3 - "$@" << 'EOF'
import json, sys
for line in open(sys.argv[3]):
    m = json.loads(line) if line.startswith("{") else {}
    if m.get("reason") == "compiler-artifact" and m["target"]["name"] == sys.argv[1]:
        print(next(f for f in m["filenames"] if f.endswith(sys.argv[2])))
EOF
}

# NAME ARGS...: lists what ARGS trust, and fails on an assume, an admit or an axiom.
trusted() {
    local name="$1" log="$out/log" status=0
    shift
    rm -rf "$log"
    "${bin}verus" "$@" --no-cheating --no-verify --error-format=json --log vir --log vir-option=no_span \
        --log-dir "$log" > /dev/null 2> "$log.jsonl" || status=$?
    python3 "$tools/verus_trusted.py" --list "$name" "$status" "$log.jsonl" "$log/crate.vir"
}

# Optimized assembly of the crate and of its client, from Verus with ghost code erased and from rustc.
same() {
    local each emit=(-C opt-level=3 -C codegen-units=1 -C embed-bitcode=no --emit=asm,link --cap-lints allow)
    "${bin}verus" "${crate[@]}" "${emit[@]}" --no-verify --compile --out-dir "$out/read" 2> /dev/null
    "$rustc" "${crate[@]}" "${emit[@]}" --out-dir "$out/plain"
    "$rustc" "${crate[@]}" "${emit[@]}" --cfg fastfrodo_bench --out-dir "$out/other"
    for each in read plain; do
        "${bin}verus" "${target[@]}" "${emit[@]}" --no-verify --compile --out-dir "$out/$each" --crate-name client \
            -L "dependency=$(dirname "$zeroize")" --extern "fastfrodo=$out/$each/libfastfrodo.rlib" "$tools/verus-same.rs"
    done
    python3 "$tools/verus_same.py" "$out"/{read,plain}/fastfrodo.s
    python3 "$tools/verus_same.py" "$out"/{read,plain}/client.s
    ! python3 "$tools/verus_same.py" "$out"/{read,other}/fastfrodo.s > /dev/null || { echo "another build passes" >&2; exit 1; }
}

# ARCH OTHER: a line of the list that ends with [OTHER] is not for ARCH.
check() {
    local debug lean=(python3 "$tools/../lean/tools/verus_to_lean.py" "$out/log/crate.vir")
    crate=("${target[@]}" --crate-name fastfrodo --extern "zeroize=$zeroize" src/lib.rs)
    for debug in off on; do
        trusted fastfrodo "${crate[@]}" -C "debug-assertions=$debug" > "$out/trusted-$1.txt"
        [[ "$record$1" != --recordx86_64 ]] || "${lean[@]}"
        "${lean[@]}" --check
        [[ "$record" != --record ]] || return 0
        sed "/ \[$2\]$/d; s/ \[$1\]$//" "$tools/verus-trusted.txt" | diff -u - "$out/trusted-$1.txt"
        [[ "$record" != --compare ]] || continue
        "${bin}verus" "${crate[@]}" -C "debug-assertions=$debug" --rlimit 40 --num-threads "$(nproc)" > "$out/verify-$1-$debug.txt" 2>&1 \
            && grep -Fx "verification results:: $verified verified, 0 errors" "$out/verify-$1-$debug.txt" \
            || { echo "not $verified verified with debug assertions $debug: $out/verify-$1-$debug.txt" >&2; exit 1; }
    done
    [[ "$record" != --compare ]] || exit 0
    same
}

# Callers in another crate, and calls of the routines at the ends of their ranges.
callers() {
    "${bin}verus" "${crate[@]}" --no-verify --compile --export "$out/fastfrodo.vir" --out-dir "$out" 2> /dev/null
    "${bin}verus" "${target[@]}" --crate-name client --no-cheating -L "dependency=$(dirname "$zeroize")" \
        --extern "fastfrodo=$out/libfastfrodo.rlib" --import "fastfrodo=$out/fastfrodo.vir" "$tools/verus-client.rs" |
        grep -Fx "verification results:: 39 verified, 0 errors"
    python3 "$tools/verus_ranges.py"
}

record="${1:-}"
trusted --canary --crate-type=lib --crate-name canary --edition=2024 "$tools/verus-canary.rs"
# The erased build differs from the verified one by this name alone, which only a test module has.
if grep -rn verus_keep_ghost_body src | grep -v '^src/sha3/sponge.rs:'; then exit 1; fi

# zeroize, compiled by the Rust release that Verus loads.
"${bin}cargo-verus" verus build --locked --message-format=json-render-diagnostics > "$out/cargo.jsonl"
zeroize="$(built zeroize .rlib "$out/cargo.jsonl")"
target=(--crate-type=lib --edition=2024 -C target-cpu=x86-64-v3)
check x86_64 aarch64
[[ "$record" == --record ]] || python3 "$tools/verus_draws.py" "${bin}verus" "${crate[@]}" --rlimit 40 --num-threads 2
[[ "$record" == --record ]] || callers

arm=aarch64-unknown-linux-gnu
if [[ -d "$("$rustc" --print target-libdir --target $arm)" ]]; then
    # Verus's own libraries for that target, from the published crates of the release.
    (cd "$tools/verus-aarch64" && "${bin}cargo-verus" verus build --locked --target $arm \
        --message-format=json-render-diagnostics > "$out/cargo-$arm.jsonl")
    export VERUS_ROOT="$out/root-$arm"
    mkdir -p "$VERUS_ROOT"
    for file in verus_builtin.rlib vstd.rlib verus_builtin_macros.so verus_state_machines_macros.so; do
        ln -sf "$(built "${file%.*}" ".${file#*.}" "$out/cargo-$arm.jsonl")" "$VERUS_ROOT/lib$file"
    done
    ln -sf "$(readlink "$VERUS_ROOT/libvstd.rlib" | sed 's/rlib$/vir/')" "$VERUS_ROOT/vstd.vir"
    zeroize="$(built zeroize .rlib "$out/cargo-$arm.jsonl")"
    target=(--crate-type=lib --edition=2024 --target $arm -C target-cpu=neoverse-n1)
    check aarch64 x86_64
elif [[ "$record" == --record ]]; then
    echo "needs the target $arm" >&2
    exit 1
else
    echo "SKIP aarch64"
fi
[[ "$record" != --record ]] || LC_ALL=C comm "$out"/trusted-{x86_64,aarch64}.txt |
    sed -E 's/^[^\t].*/& [x86_64]/; s/^\t([^\t].*)/\1 [aarch64]/; s/^\t\t//' > "$tools/verus-trusted.txt"
