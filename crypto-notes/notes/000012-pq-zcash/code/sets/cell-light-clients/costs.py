# Bytes and server time for each read level: one account, one cell per transaction,
# no transparent traffic, ML-KEM-1024, 32-byte digests and binary Merkle trees.
import re
from math import ceil, log2, sqrt
from pathlib import Path

here = Path(__file__).parent
BLOCKS, RANGES, RANGE = 1152, 72, 16  # per day, per day, blocks
H = 32
SIGNATURE, KEM, TAG = 4627, 1568, 16  # ML-DSA-87, ML-KEM-1024, and the tag of an encrypted upload

# Fields of a cell, from Section 2 of the specification.
core, hdr, ct, out, memo, mutable = 128, 40, 1568 + 32 + 16, 48, 528, 17
cell = {"B": 1 + core + hdr + ct + out + memo + mutable,
        "S": core + hdr + ct + out,
        "D": core + hdr + H + (32 + 16 + out),
        "P": 2 * 5,
        "P-Loc": 0}
print("bytes per cell:", ", ".join(f"{k} {v}" for k, v in cell.items()), f"; B over D {cell['B'] / cell['D']:.1f}")

mint = 8 + 32 + 24 + ct + out + memo
fixed = BLOCKS * (1500 + 48 + H + mint)  # header, context, block root, one mint
print(f"headers and one mint per block: {fixed / 1e6:.1f} MB per day")

seal = int(re.search(r"seal (\d+) B", (here / "../../shared/cell-prototype/counts.out").read_text()).group(1))
print(f"block proofs of {seal / 1e3:.0f} kB: {seal * BLOCKS / 1e6:.0f} MB per day")


def with_path(body, rows, copies):
    """Row length with its path, for the cap that makes the range's download least."""
    depth = ceil(log2(rows))
    c = min(range(depth + 1), key=lambda c: H * 2**c + copies * H * (depth - c))
    return body + H * (depth - c), H * 2**c


def levels(rows, word=128):
    return max(0, ceil(log2(rows / word)))


def dpf(rows, word=128):
    """Key length when a node is a word (a seed and one control bit) and a leaf stands for that many rows."""
    return 2 * word // 8 + ceil((word + 1) * levels(rows, word) / 8)


def upload(body):
    """One encrypted upload: the body and a 32-byte reply key."""
    return KEM + body + 32 + TAG


def tables(rate):
    per_block = 75 * rate
    d = max(15, ceil(log2(2 * 2 * per_block + 16)))  # block tier, for a cap of twice the load
    # Cel: 11 cells with x and out, 16 bytes each for index, size, anchor and fee, and the
    # nodes that join 22 leaves to the block root. A row does not cross a block.
    cel_rows = RANGE * ceil(per_block / 11)
    cel, cel_cap = with_path(11 * (264 + 16) + H * (d + 5), cel_rows, 12)
    # Loc: a fingerprint (40 bits, and 9 for the row's other entries), a position, m and i.
    n = 2 * RANGE * per_block
    entry = ceil((49 + ceil(log2(n / 2)) + 12 + 12) / 8)
    room = 4096 // entry
    mean = int((sqrt(16 + room) - 4) ** 2)  # 8 standard deviations to spare
    loc_rows = ceil(n / mean)
    loc, loc_cap = with_path(4096, loc_rows, 16)
    return dict(d=d, n=n, cel=cel, cel_rows=cel_rows, cel_cap=cel_cap, loc=loc, loc_rows=loc_rows, loc_cap=loc_cap)


def number(pattern, name):
    return [float(x) for x in re.findall(pattern, (here / name).read_text())]


stage1 = min(number(r"nh 5: ([\d.]+) us", "stage_one.out"))
lone = number(r"Dec\*: (\d+) us", "trial.out")
# Seconds per row: the tables for 100 per second whole, and 200,000 rows of those for 50,000.
runs = re.findall(r"(\d+) rows of .* ([\d.]+) ms", (here / "xor_reads.out").read_text())
per_row = [float(ms) / 1e3 / int(rows) for rows, ms in runs]
per_row = {100: per_row[:2], 50000: per_row[2:]}
print(f"stage 1: {8 * stage1:.1f} us per account and cell; keys {8 * (4 * 512 + 1568) / 1e3:.0f} kB per account")

for rate in (1, 100, 50000):
    t = tables(rate)
    cells = rate * 86400
    private = 2 * 4 * t["cel"] + t["cel_cap"] + 4 * (32 + memo + t["cel"])
    extra = {"D": 4 * memo, "P": private, "P-Loc": private + 2 * 8 * t["loc"] + t["loc_cap"]}
    print(f"\n{rate} per second: {t['n']} nullifiers per range, "
          f"a false match in one range of {2**40 / t['n']:,.0f}")
    print(f"  Cel: {t['cel_rows']} rows of {t['cel']} bytes, {t['cel_rows'] * t['cel'] / 1e6:.0f} MB, keys of {dpf(t['cel_rows'])} bytes")
    print(f"  Loc: {t['loc_rows']} rows of {t['loc']} bytes, {t['loc_rows'] * t['loc'] / 1e6:.0f} MB, keys of {dpf(t['loc_rows'])} bytes")
    for level, size in cell.items():
        day = cells * size + fixed + RANGES * extra.get(level, 0)
        print(f"  {level}: {day / 1e6:,.0f} MB per day, {day * 8 / 86400 / 1e6:,.2f} Mbit per second")
    # Not in the totals: one signature per reply, one path to the block root per mint, and the uploads,
    # with one detection key on the list.
    up = {"P": 2 * upload(4 * dpf(t["cel_rows"])) + upload(32)}
    up["P-Loc"] = up["P"] + 2 * upload(8 * dpf(t["loc_rows"]))
    for level, replies in (("P", 3), ("P-Loc", 5)):
        more = RANGES * replies * SIGNATURE + BLOCKS * H * t["d"]
        sent = RANGES * up[level]
        print(f"  {level}: signatures and mint paths add {more / 1e6:.2f} MB, uploads are {sent / 1e6:.2f} MB")
    path = H * (t["d"] + 12 + 21)
    print(f"  F: a reply of {32 * (path + 160) / 1e3:.0f} kB")  # 160 bytes open a note and place it
    print(f"  a wallet's own trials: {rate * min(lone) / 1e6:.2g} to {rate * max(lone) / 1e6:.2g} cores")
    print(f"  detection server: {1e6 / (8 * stage1 * rate):,.0f} accounts per core")
    year = 8 * stage1 / 1e6 * cells * 365
    print(f"  an account scanned alone: {1e6 / (min(lone) * rate):,.1f} per core, "
          f"{min(lone) / (8 * stage1):.0f} times the batched cost; "
          f"a year of stage 1: {year / 3600:,.1f} core-hours, {year / 86400:,.1f} core-days")
    grown = RANGES * (t["cel_rows"] * t["cel"] + t["loc_rows"] * t["loc"])
    print(f"  tables of past ranges: {grown / 1e9:,.1f} GB per day")
    if rate in per_row:
        c, l = per_row[rate][0] * t["cel_rows"], per_row[rate][1] * t["loc_rows"]
        print(f"  each of R1, R2: {c:.3g} s per range on Cel, {l:.2g} s on Loc, "
              f"{1200 / c:,.0f} wallets per core at P, {1200 / (c + l):,.0f} at P-Loc")

# The DPF term of the theorem for an ideal generator: a hybrid over the levels and the leaf, for two
# indices, times u Q_R for a million wallets at P-Loc over a year (8 slots, two passes per range).
slots = 8 * 2 * RANGES * 365 * 10**6
print(f"\nu Q_R = 2^{log2(slots):.1f}")
rows = [tables(rate)["cel_rows"] for rate in (100, 50000)]
for word in (128, 256):
    seed, depth = word - 1, levels(max(rows), word)
    steps = 2 * (depth + 1)
    print(f"seeds of {seed} bits, {word} rows to a leaf: {depth} levels, DPF <= {steps} T 2^-{seed}, "
          f"the term T 2^{log2(steps * slots) - seed:.1f}, "
          f"keys for Cel of {dpf(rows[0], word)} to {dpf(rows[1], word)} bytes")
