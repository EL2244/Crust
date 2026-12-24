#!/bin/bash
# run.sh [FILTER [COLUMNS]]: microseconds per call (minimum of many short runs) for the cases whose name contains FILTER.
# Columns: base v3 v4 (run-time dispatch, as in the library), sv3 sv4 (whole program built for that CPU), wasm (node, no SIMD),
# simd (node), chrome firefox bun (simd128; bun has the engine of Safari), a64 (under qemu: checksums only, unless this machine is aarch64).
# Fails if a checksum differs between columns or a column lacks a case.
set -uo pipefail
cd "$(dirname "$0")" || exit 1; unset CARGO_BUILD_BUILD_DIR
F=${1:-}; COLS=${2:-base v3 v4 wasm simd chrome firefox a64}; O=target/out; rm -rf "$O"; mkdir -p $O
[ "$(uname -m)" = aarch64 ] && COLS=${2:-a64 wasm simd}
pkg() { ../pkg $1; }
build() { RUSTFLAGS="$2" cargo build -q --release --target-dir target/$1 "${@:3}" || exit 1; }
wasm() { build w$1 "-Ctarget-feature=$1" --lib --target wasm32-unknown-unknown; W=target/w$1/wasm32-unknown-unknown/release/sylvanite_bench.wasm; }
export no_proxy=127.0.0.1 NO_PROXY=127.0.0.1
w=$(mktemp -d) || exit 1; trap 'rm -rf "$w"' EXIT
for c in $COLS; do case $c in
  base|v3|v4) build x "" --bin bench; target/x/release/bench $c time "$F" 2>$O/level
    grep -qix "level $c" $O/level || echo "bench: this CPU has no $c; the column shows $(cat $O/level)" >&2;;
  sv3|sv4) build $c "-Ctarget-cpu=x86-64-${c#s} --cfg=sylvanite_unchecked_target" --bin bench; target/$c/release/bench base time "$F" 2>/dev/null;;
  wasm) wasm ""; node host.js $W "$F";;
  simd) wasm +simd128; node host.js $W "$F";;
  bun) wasm +simd128; bun host.js $W "$F";;
  chrome) wasm +simd128; node host.js $W "$F" $(pkg playwright-driver.browsers)/chromium_headless_shell-*/*/chrome-headless-shell \
    --no-sandbox --disable-gpu --no-proxy-server --remote-debugging-port=0 --user-data-dir=$w/chrome;;
  firefox) wasm +simd128; p=$w/firefox; mkdir $p; echo 'user_pref("network.proxy.type", 0);' > $p/user.js
    HOME=$p node host.js $W "$F" $(pkg playwright-driver.browsers)/firefox-*/firefox/firefox --headless --no-remote --profile $p;;
  a64) if [ "$(uname -m)" = aarch64 ]; then build x "" --bin bench; target/x/release/bench base time "$F" 2>/dev/null; else
    # A static binary: copy it to any arm64 Linux machine and run "bench base time" for real timings.
    rustup target add aarch64-unknown-linux-musl >/dev/null 2>&1
    build a64 -Clinker=rust-lld --bin bench --target aarch64-unknown-linux-musl
    $(pkg qemu-user)/bin/qemu-aarch64 target/a64/aarch64-unknown-linux-musl/release/bench base check "$F" 2>/dev/null; fi;;
  *) echo "bench: no column $c" >&2; exit 2;;
  esac > $O/$c; done
python3 - $O $COLS <<'EOF'
import sys
o, cols = sys.argv[1], sys.argv[2:]
t = {c: {r[0]: r[1:] for r in (l.rstrip("\n").split("\t") for l in open(f"{o}/{c}")) if len(r) == 3} for c in cols}
names = list(dict.fromkeys(n for c in cols for n in t[c]))
w = max(map(len, names), default=4)
print(" " * w, *(f"{c:>9}" for c in cols))
bad = [f"column {c} is incomplete" for c in cols if len(t[c]) < max(len(names), 1)]
for n in names:
    cell = lambda c: "-" if n not in t[c] else "ok" if t[c][n][0] == "NaN" else f"{float(t[c][n][0]):.4g}" if float(t[c][n][0]) < 1e4 else f"{float(t[c][n][0]):.0f}"
    print(f"{n:{w}}", *(f"{cell(c):>9}" for c in cols))
    if len({t[c][n][1] for c in cols if n in t[c]}) > 1: bad.append(f"checksums differ: {n}")
sys.exit("\n".join(bad) or 0)
EOF
