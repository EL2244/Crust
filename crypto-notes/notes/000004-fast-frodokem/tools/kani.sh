#!/usr/bin/env bash
# Runs the Kani harnesses of code/ (x86-64 host, Kani 0.67.0), on the source as built for x86-64 and on
# a copy in which the conditions on the architecture are those of aarch64. A run passes if all its
# harnesses verify and all their cover properties are satisfied. KANI names cargo-kani if it is not
# on PATH (REQUIREMENTS.md says how to install it). A first argument x86-64 or aarch64 selects one run. Other arguments go to Kani, and the
# counts below are then not compared. Without arguments, the calls that the harnesses expect are compared
# with the claims (lean/tools/calls.py), and claims with another order of arguments or of tables,
# variant or frame must fail their harnesses.
#
#   harnesses                        inputs                                             unwinding
#   kernels/frodo/x86_64   7 + 1     slices of 0 to 2^20 elements, any counts, any      no loop
#   kernels/frodo/aarch64  7 + 1     features (the longest slice in range has 172,032)  no loop
#   keccak                 2 and 2   any states, any features                           26, 51
#   frodo::draw (x86-64)   1         112 bytes, any reply of an installed source        113
#   ct::bytes_eq           1         slices of 0 to 3 bytes                             5
#   secret::wipe_bytes     1         slices of 0 to 25 bytes, at any offset             26
#   rng                    2         0 to 3 bytes and 3 replies; 3 operations           6, 4
set -euo pipefail
unset RUSTUP_TOOLCHAIN # Kani brings its own Rust
cd "$(dirname "$0")/../code"
target="${CARGO_TARGET_DIR:-$PWD/target}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
"${KANI:-cargo-kani}" kani --version

# run NAME HARNESSES COVERS ARGS...: Kani in the current folder.
run() {
    local name="$1" harnesses="$2" covers="$3" log="$work/$1.log" status=0 found
    shift 3
    "${KANI:-cargo-kani}" kani -Z unstable-options --ignore-global-asm -Z function-contracts -Z stubbing \
        -Z mem-predicates --output-format terse -j "${JOBS:-$(nproc)}" --target-dir "$target/kani-$name" \
        "$@" > "$log" 2>&1 || status=$?
    grep -E '^error|Failed Checks|FAILED' "$log" || true
    found="$(awk '/ cover properties satisfied/ { for (i = 1; i < NF; i++) if ($i == "of") { met += $(i - 1); all += $(i + 1) } }
        /^Complete - / { done = $3; failed = $7 } END { print done + 0, failed + 0, met + 0, all + 0 }' "$log")"
    read -r done failed met all <<< "$found"
    echo "$name: $done harnesses verified, $failed failed, $met of $all cover properties satisfied"
    [[ $# -eq 0 ]] || harnesses="$done" covers="$all"
    [[ $status -eq 0 && $done -gt 0 && "$found" == "$harnesses 0 $covers $covers" ]] || { tail -n 30 "$log"; return 1; }
}

# planted ARCH HARNESS CHECK FILE CHANGE: with CHANGE made to lean/FILE, HARNESS fails at CHECK.
planted() {
    local copy="$work/planted"
    rm -rf "$copy"
    mkdir -p "$copy"/{code,lean,tools}
    cp -r Cargo.toml Cargo.lock .cargo src "$copy/code"
    (cd ../lean && cp --parents Challenge.lean Spec/Contracts.lean Gen/Verus.lean tools/{calls,common}.py "$copy/lean")
    cp ../tools/kani.sh "$copy/tools"
    sed -i "$5" "$copy/lean/$4"
    python3 "$copy/lean/tools/calls.py" > /dev/null
    ! CARGO_TARGET_DIR="$target" "$copy/tools/kani.sh" "$1" --harness "$2" > "$copy/log" 2>&1 &&
        grep -q "Failed Checks: .$3" "$copy/log" || { echo "a changed claim passes: $5"; return 1; }
}

status=0 only=
if [[ $# -eq 0 ]]; then
    python3 ../lean/tools/calls.py --check || status=1
    planted x86-64 ::rows_as_passes 'the routine has the arguments' Spec/Contracts.lean 's/n, stride, count]/stride, n, count]/' &&
        planted aarch64 ::sa_tile_passes 'the routine is that of the variant' Challenge.lean 's/_sa_dot_mc) .Dot/_sa_dot_mc) .Mla/; s/_sa_mla_mc) .Mla/_sa_mla_mc) .Dot/' &&
        planted x86-64 ::two_states 'the routine has the arguments' Spec/Contracts.lean 's/a, rc, counts]/a, counts, rc]/' &&
        planted aarch64 ::squeeze_rows_passes 'the frame of the claim' Challenge.lean 's/.Four 624/.Four 640/' &&
        echo "PASS four changed claims fail their harnesses" || status=1
fi
[[ ! "${1:-}" =~ ^(x86-64|aarch64)$ ]] || { only="$1"; shift; }
[[ $only == aarch64 ]] || run x86-64 15 40 "$@" || status=1
[[ $only != x86-64 ]] || exit $status
# Both targets have the same sizes, alignments and byte order. No harness reaches the system call of
# rng.rs, which keeps its conditions, or the instructions that set DIT.
cp -r Cargo.toml Cargo.lock src "$work"
cd "$work"
find src -name '*.rs' ! -path src/rng.rs -exec sed -i -e 's/target_arch = "aarch64"/all()/g' \
    -e 's/target_arch = "x86_64"/any()/g' -e '/#\[target_feature(enable = "dit")\]/d' {} +
run aarch64 14 32 "$@" || status=1
exit $status
