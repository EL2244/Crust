"""Prints a file of this folder from the sampler of Rime's reference program.  Run: python3 make.py tables | ties | draws
That program shares no code with this crate. The inputs are those of src/tests.rs and tests/vectors.rs, written here again."""
import hashlib
import sys
from pathlib import Path
from types import SimpleNamespace

CODE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(CODE / "rime" / "reference"))
import core


def short(data): return hashlib.sha3_256(data).hexdigest()[:32]
def draw(l, k, data, one, two): return core.sample_from(SimpleNamespace(n1=256 * l, n2=256 * k), data, one, two)
def named(ladder, thresholds, aliases): return f"{ladder} {short(b''.join(t.to_bytes(16, 'little') for t in thresholds))} {short(bytes(aliases))}"


def tables():
    print("# Tables from Rime's Python reference. A name is a variance num/den. A value is the ladder, then the first 16 bytes of")
    print("# SHA3-256 of the 256 thresholds (16 bytes each, little-endian) and of the 256 aliases.")
    for v in (1, 4), (557, 256), (14689, 256), (1372, 1), (213400000, 1), (6828800000, 1), (2**28, 1), (2**32 - 16, 1), (2900**2, 1), (5300**2, 1):
        print(f"{v[0]}/{v[1]} =", named(core.ladder(*v), *core.table(*v)))


def tied(l, k, count, one, two):
    lanes = 4 * (l + k)
    size = 136 * (lanes // 8)
    data, out = hashlib.shake_256(bytes([13])).digest(64 * size), b""
    for i in range(64):
        x = int.from_bytes(data[size * i:size * i + size], "little")
        for p in (p % lanes for p in range(i, i + count)):
            cell = sum((x >> p + lanes * r & 1) << r for r in range(8))
            high = core.table(*(one if p < 4 * l else two))[0][cell] >> 60
            for r in range(36):
                at = lanes * (9 + r) + p
                x = x & ~(1 << at) | (high >> r & 1) << at
        out += x.to_bytes(size, "little")
    values = draw(l, k, out, one, two)
    return "fail" if values is None else short(values.astype("<i4").tobytes())


def ties():
    print("# Draws with ties, from Rime's Python reference. A name is l, k, a count of ties and two variances num den. The blocks are")
    print("# SHAKE256 of the byte 13, and in string i the 36 high bits of that many lanes from lane i on are set to those of their")
    print("# thresholds. A value is the first 16 bytes of SHA3-256 of the values as 32-bit little-endian integers, or fail.")
    for l, k, v in (5, 6, 222800000), (7, 8, 194400000):
        for count in 3, 4:
            for one, two in ((32 * v, 1), (v, 1)), ((14689, 256), (1372, 1)):
                print(l, k, count, *one, *two, "=", tied(l, k, count, one, two))


def draws():
    print("# Digests of draws of the sampler from fixed bytes.")
    shapes = ((32 * 225500000, 1), (225500000, 1), 5, 6), ((13998, 256), (552, 256), 5, 6), ((32 * 199400000, 1), (199400000, 1), 7, 8), ((1, 4), (1, 4), 5, 6)
    for m, (one, two, l, k) in enumerate(shapes):
        for d in range(3):
            seeds = (b"harness/seed" + (1000 * d + b).to_bytes(8, "little") + b"gauss/vectors" for b in range((l + k) // 2 * 64))
            values = draw(l, k, b"".join(hashlib.shake_256(s).digest(136) for s in seeds), one, two)
            print(f"shape {m} draw {d} =", hashlib.shake_256(values.astype("<i4").tobytes()).hexdigest(32))


{"tables": tables, "ties": ties, "draws": draws}[sys.argv[1]]()
