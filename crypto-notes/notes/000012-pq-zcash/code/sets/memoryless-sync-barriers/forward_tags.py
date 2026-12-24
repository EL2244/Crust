# Figures for Part I: the constants of Proposition F, and the capacities, read counts,
# list sizes, error terms, validator state and hash calls of forward tags.
import re
from math import ceil, exp, log, log2
from pathlib import Path

E, LF, W = 4096, 64, 48
YEAR = 365.25 * 86400 / 75 / E  # epochs in a year, at 75 seconds per block

c = (0.5 * log(0.5) + 0.5) / log(2)
print(f"Proposition F: c = {c:.5f} at theta = 1/2; c r n/d >= 64 at r = 1/2 from n/d = {ceil(128 / c)}")
print(f"  part (a) is void from d/n = {1 / (4 * log(2)):.3f}")  # c < 1/ln 2 and r <= 1
for rate in (100, 50000):
    n = 2 * rate * 75  # entries per block
    print(f"  {rate} per second: {n} entries per block, n/579 = {n / 579:.0f} bits = {n / 579 / 8:.0f} bytes, "
          f"a header of 1,500 bytes is {12000 / n:.4f} bits per entry")

cap = (7 * 3**16 - 1) // (2 * (2 * E + LF))
print(f"depth 16: at most {cap} cells per block, {cap / 7500:.1f} times 100 cells per second")

epochs = leaves = 0
while leaves + 3 - epochs % 2 <= 3**9:  # U, P for an even epoch, and the root so far
    leaves += 3 - epochs % 2
    epochs += 1
print(f"a tree of records of depth 9 holds {epochs} epochs")

anchors = range(0, E, 8)
short = sum(E + LF - 1 < h + 112 for h in anchors)
print(f"anchors whose default deadline h + 112 is cut short: {100 * short / len(anchors):.1f}%")


def reads(s0, e):
    z, k = s0, 0
    while z + 1 < e:
        z += 2 if z % 2 and z + 1 <= e - 2 else 1  # P(z + 1) if it exists, else U(z)
        k += 1
    return k


worst = max(reads(s, e) - (e - s + 1) / 2 for s in range(4) for e in range(s, 200))
print(f"reads from epoch 3 to a spend in epoch 9: {reads(3, 9)}; most over (e - s0 + 1)/2: {worst}")

for rate in (100, 50000):  # two tags per transaction, 75 seconds per block
    for name, span in (("U", 1), ("P", 2)):
        n = 2 * rate * 75 * E * span
        bits = W + 1 + 1 / (exp(n / 2 ** ceil(log2(n))) - 1)  # mean Rice length, exponential gaps
        print(f"{rate} per second, {name}: {bits:.1f} bits per entry, "
              f"{bits / 4:.1f} bytes per cell, {n * bits / 8e9:.1f} GB, "
              f"{n * bits / 8e9 * YEAR / span:.0f} GB a year")

records = 1.5 * YEAR  # U for every epoch, P for the even ones
print(f"a year closes {records:.0f} records, {YEAR:.0f} of them U; "
      f"for 100 notes M 2^-w = 2^{log2(100 * records) - W:.1f}")
for depth in (16, 22):
    print(f"at the capacity of depth {depth}, l <= 95 allows w <= {95 - ceil(log2(7 * 3**depth))}")

# Just before ad(y) a validator holds Base_y, Fwd_y and Fwd_(y+1) whole, and
# 1,535 blocks of Base_(y+1) and Fwd_(y+2).
for rate in (100, 50000):
    print(f"{rate} per second: validators' sets peak at {(3 * E + 2 * 1535) * 2 * rate * 75 * 32 / 1e9:.1f} GB")

# Hash calls in the cell circuit. A domain hash takes one call per 64 bytes,
# and a node, leaf or fingerprint under h takes one call.
def domain(nbytes):
    return ceil(nbytes / 64)


Y_DEPTH = 9
STATEMENT = 320  # bytes of the cell's statement x_i
tags = 2 * 2 * domain(32 + 32)  # nf and fw for each of two actions
statement = domain(STATEMENT + 5 * 32) - domain(STATEMENT)  # two digests wd, the root of Y, two forward tags
opening = domain(32 + 32 + 16 + 32) + domain(32) + Y_DEPTH  # psi, the leaf for Y', and its path

# The cell prototype's counts: the cell circuit at both scales, and the verifier
# of a proof with room for 3,328 calls.
counts = (Path(__file__).parent / "../../shared/cell-prototype/counts.out").read_text()
cells = [int(x) for x in re.findall(r"ap depth \d+ Count { hash: (\d+)", counts)]
room = 3328
verifier = int(re.search(rf"{room} blocks, \d+ B Count {{ hash: (\d+)", counts).group(1))
print(f"every cell: {tags} calls for tags, {statement} for the longer statement; "
      f"an import: {opening} calls and a verifier of {verifier}")

for rate, cell in zip((100, 50000), cells):
    depth = next(d for d in range(99) if 2 * (2 * rate * 75) * (2 * E + LF) < 7 * 3**d)  # B_c is twice the load
    read = domain(64) + 1 + 1 + depth + domain(3 * 32 + 5 * 8) + Y_DEPTH  # tag, fingerprint, leaf, path, record, path in Y
    base = cell + tags + statement
    print(f"{rate} per second: depth {depth}, {read} calls per read, {room // read} reads in {room} calls, "
          f"an import costs {(opening + verifier) / read:.0f} reads")
    for k in (2, 4):
        inline = base + 2 * k * read
        child = inline + 2 * (opening + verifier)
        print(f"  cell of {cell} calls, {k} reads per input: {inline} ({inline / cell:.2f} times), "
              f"with an import per input {child} ({child / cell:.1f} times)")
    # The reach on U alone: two inline reads over one child, then levels of two imports and some reads.
    extra = (room - 2 * (opening + verifier)) // read
    levels = []
    for more in (extra, 0):
        reach, level = room // read, 1
        while reach + 2 + 1 < epochs:
            reach, level = 2 * reach + more, level + 1
        levels.append(level)
    print(f"  one level of child reaches {room // read + 2 + 1} epochs; two imports leave room for {extra} reads; "
          f"{epochs} epochs take {levels[0]} levels, or {levels[1]} without those reads")
