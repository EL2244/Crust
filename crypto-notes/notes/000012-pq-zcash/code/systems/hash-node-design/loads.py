"""Sizes, caps and loads that follow from Appendix A alone.

Loads are streams of reference payments (one cell) in blocks of 75 seconds.
"""
import os
import sys
from math import ceil, exp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "shared", "tachyon-sizes"))
import tachyon_sizes as tachyon

BLOCK, DAY, YEAR = 75, 86400, 365.25 * 86400    # seconds
E, G, FIN = 4096, 128, 128                      # blocks
EPOCHS = YEAR / (E * BLOCK)                     # per year
VALUE = 32                                      # bytes of a digest
KEM = {"L34": (1488, 1408), "MK": (1616, 1568), "D87": (2384, 2464)}
MEMO = 528
SEAL = 60_315                                   # bytes of a block proof
TACHYON = (tachyon.body(3), tachyon.body(4))    # two and three new notes, no memo


class Set:
    """A parameter set: depths, sieve width and the bytes of a version's object."""

    def __init__(s, name, dg, tier, sw, obj):
        s.name, s.dg, s.tier, s.sw, s.obj = name, dg, tier, sw, obj
        s.dr = tier + 13

    def cap(s):
        """Rule K0: the values that one block may add to one epoch."""
        return min(2**s.tier, (2**s.dg - 2**16 - 1) // (E + 191))

    def path(s):
        """An exclusion path: siblings, gap leaf and index."""
        return VALUE * s.dg + 2 * VALUE + 8

    def birth(s, sx=0):
        """The evidence of an init: the link's first half, the all-ones path,
        the path in r with its index, and an exclusion path. Suffix trees add
        a root, its path and one bit."""
        suffix = VALUE * (1 + sx) + 1 if sx else 0
        return VALUE * (1 + s.dg + s.dr) + 8 + s.path() + suffix

    def read_calls(s):
        """Nullifier (two XOF blocks, two calls of Com), leaf, path, link."""
        return 4 + 1 + s.dg + 1

    def init_calls(s, sx=0):
        """Link, last leaf and path, aux, path in r, lambda, suffix path, and
        a read without its link."""
        return 1 + 1 + s.dg + 1 + s.dr + 1 + sx + s.read_calls() - 1


SMALL = Set("small", 28, 16, 11, 71_155)
LARGE = Set("large", 36, 24, 16, 72_379)
DEPTH27 = Set("depth 27", 27, 15, 11, 71_155)


def core(c):
    return 8 + 1 + 4 * VALUE * c


def mutable(c):
    return 2 * VALUE * (4 * c - 1) + 8 + VALUE + 4


def slot(kem="L34"):
    return 8 + 8 + KEM[kem][0] + 48 + MEMO


def body(c=1, kem="L34"):
    return core(c) + mutable(c) + c * slot(kem)


def stream(kem="L34"):
    """The number of cells, the mutable part, two descriptors, two headers and the ciphertext."""
    return 1 + mutable(1) + 2 * VALUE + 16 + KEM[kem][0]


def size(n):
    for unit in ("bytes", "kB", "MB", "GB", "TB"):
        if n < 999.5:
            return f"{n:.3g} {unit}"
        n /= 1000
    return f"{1000 * n:,.0f} TB"


print("Bodies (Sections A.3 and A.9.2)")
print(f"  core {core(1)}, mutable part {mutable(1)}, slot {slot() - KEM['L34'][0]} plus the ciphertext")
for kem, (ct, ek) in KEM.items():
    print(f"  {kem}: ciphertext {ct:,}, address {32 + 3 + 16 + 32 + ek + 16:,},"
          f" body {body(kem=kem):,}, in the stream {stream(kem):,}")
print("  against Tachyon's body with the same memo:",
      ", ".join(f"{body() / (t + MEMO):.1f} times" for t in TACHYON))
one, big = body() + SMALL.obj, body(60) + SMALL.obj
print(f"  60 cells: body {body(60):,}, and {60 * one / big:.0f} times the fee per relayed byte")

print("Caps (rules K0 and K1)")
for s in (DEPTH27, SMALL, LARGE):
    print(f"  {s.name}: {s.cap():,} values per block, {s.cap() / 4 / BLOCK:,.1f} payments per second,"
          f" an epoch at the cap {size(s.cap() * (E + 191) * VALUE)}")
for s in (DEPTH27, SMALL):
    over, full = (s.cap() - 4 * 100 * BLOCK) // 240 + 1, ceil(s.cap() / 240)
    print(f"  {s.name}: {over} transactions of 60 cells pass the cap at 100 per second"
          f" ({240 * over:,} fee units), {full} fill a block ({240 * full:,})")
print(f"  stamps: 4 take {4 * (SEAL + 4):,} of {2**18:,} bytes, 255 take {255 * (SEAL + 4):,} of {2**24:,}")
print(f"  one stamp: {2**18 / BLOCK:,.0f} payments per second;"
      f" 512 full aggregates: {512 * 2048 / BLOCK:,.0f}")

print("Per note (Sections A.5.4 and A.8)")
print(f"  an epoch lasts {E * BLOCK / DAY:.2f} days, {EPOCHS:.1f} per year")
for s in (SMALL, LARGE):
    print(f"  {s.name}: read {s.read_calls()} hash calls, init {s.init_calls()} ({s.init_calls(6)} at sx = 6);"
          f" path {s.path():,} bytes, {size(s.path() * EPOCHS)} per year;"
          f" birth {s.birth():,} bytes ({s.birth(6):,} at sx = 6);"
          f" sieve {size(2 * 2**s.sw * VALUE)}")
print(f"  10,000 gifts, small: paths {size(1e4 * SMALL.path() * EPOCHS)} per year,"
      f" sieves {size(1e4 * 2 * 2**SMALL.sw * VALUE)}")
print(f"  65 gifts at 4 + 1 fee units: {65 * 5}")

for rate, s in ((1, SMALL), (100, SMALL), (50_000, LARGE)):
    per_block = rate * BLOCK
    values = 4 * per_block * VALUE              # bytes that a block adds to Base or Fwd
    block = per_block * body() + ceil(per_block / 2**18) * (SEAL + 4)
    fwd = values * (2 * E + G + FIN)
    base = values * (E + E // 4 + G + FIN)
    together = values * (3 * E + 2 * (G + FIN)) + values * 3 // 4 * G
    level = ceil((4 * per_block * E + 1) / 2**s.sw) * VALUE
    periods = (E + 190) // 128 + 1              # sub-periods in use at sx = 6
    print(f"At {rate:,} per second ({s.name} set)")
    print(f"  block {size(block)}, chain {size(block * YEAR / BLOCK)} per year")
    print(f"  bodies {size(rate * DAY * body())} per day, {size(rate * YEAR * body())} per year")
    print(f"  stream {size(per_block * E * stream())} per epoch, {size(rate * YEAR * stream())} per year")
    print(f"  values {size(values * E)} per epoch, {size(values * E * EPOCHS)} per year;"
          f" digest list {size(level)} per epoch")
    print(f"  at sx = 6: buffer {size(values * (E * 2 // 64 + 128))},"
          f" suffix lists {size(level * periods / 2)},"
          f" 128 sieves in each of {periods} sub-periods {size(128 * periods * 2 * 2**s.sw * VALUE)}")
    print(f"  validator: Fwd at most {size(fwd)}, Base at most {size(base)},"
          f" sum {size(fwd + base)}, at one time at most {size(together)}")
    new = per_block * ((2 * E + G + FIN) * mutable(1) + FIN * (body() - mutable(1)))
    print(f"  new validator: {size(new)}")
    print(f"  relay: intake {size(rate * (body() + s.obj))} per second,"
          f" objects of 18 blocks {size(18 * per_block * s.obj)}")

print("Other")
print(f"  2^40 payments at 50,000 per second: {2**40 / 50_000 / DAY:.0f} days")
print(f"  a block is found within one second of the last: {1 - exp(-1 / BLOCK):.2%}")
