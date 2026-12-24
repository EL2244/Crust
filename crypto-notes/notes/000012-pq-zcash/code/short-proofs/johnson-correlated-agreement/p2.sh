#!/bin/sh
# The wallet proof at profile P2, on the last two codes of the page's tables: size and verifier calls.
cd "$(dirname "$0")/../blake3-leaf-proof/hashes" || exit 1
RUSTFLAGS="-C target-cpu=native" cargo build -q --release --features p2,b2b || exit 1
s=11,77,1,1,10,0,7,12,102,18,4,11,68,16
echo "leaf $s"
out=$(target/release/leaf $s 2>/dev/null) || exit 1
echo "$out" | sed -E 's/ prove .* bytes ([0-9]+)/ bytes \1/' | awk '{ for (i = 1; i < NF; i++) if ($i == "bytes") { $i = "KB"; $(i + 1) = int(($(i + 1) + 500) / 1000) } print }'
