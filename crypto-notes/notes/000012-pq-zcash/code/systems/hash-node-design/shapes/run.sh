#!/bin/sh
# Rewrites rounds.out, search.out and prover.out. The last is the prover's own count for each shape.
set -e
cd "$(dirname "$0")"
python3 rounds.py > rounds.out
python3 search.py > search.out
export RUSTFLAGS="-C target-cpu=native"
(cd ../../../shared/cell-prototype && cargo build -q --release --bin bits) || exit 1
shapes=$(grep -v '^#' shapes.txt | awk '{print $4}')
counts=$(cd ../../../shared/cell-prototype && cargo run -q --release --bin bits $shapes)
echo "$counts" | sed -E 's/Count \{ hash: ([0-9]+).*/\1 calls/' > prover.out
python3 - <<'END'
from model import Shape, listed
lines = open("prover.out").readlines()
assert [line.split()[0] for line in lines] == [s.text for s, _, _ in listed().values()]
for line in lines:
    text, bits, _, blocks, _, size, _, calls, _ = line.split()
    s = Shape(text)
    assert (int(blocks), int(size), int(calls)) == (s.blocks(), 8 * s.words(), s.calls()), text
    assert abs(float(bits) - s.code_bits()) < 0.006, text
import re
code = "".join(open(f"../prototype/circuits/src/{f}.rs").read() for f in ("registry", "ml"))
used = set(re.findall(r'"([0-9,]+/[0-9,]+)@', code))
ours = {s.text for n, (s, _, _) in listed().items() if n not in ("speed", "small")}
assert used == ours | set(re.findall(r"^  [FS]: (\S+)$", open("rounds.out").read(), re.M))
print("The model agrees with the prover, and lists the pinned shapes of the prototype.")
END
