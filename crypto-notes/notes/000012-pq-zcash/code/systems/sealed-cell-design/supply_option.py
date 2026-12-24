"""Theorems SO and AO of Appendix K, with long digests: log2 of the time at which a bound reaches a given success.

The terms are priced as in ../end-to-end-theorem/bound.py, for the cell proof alone.
"""
import sys
from contextlib import redirect_stdout
from io import StringIO
from math import floor, log2
from pathlib import Path
from runpy import run_path

from integrity_bits import Setting, authority

VARIANT = Path(__file__).resolve().parent.parent / "end-to-end-theorem"
sys.path.append(str(VARIANT))
from short_block import worst

# For each set: positions opened, grinding bits and digest bytes of the four rounds.
SETS = {
    100: (14, (16, 16, 16, 20), (47, 47, 47, 46)),
    112: (16, (16, 16, 16, 20), (53, 53, 53, 52)),
    120: (17, (16, 16, 16, 20), (57, 57, 57, 56)),
    124: (18, (19, 17, 17, 21), (59, 59, 59, 59)),
}
COLUMNS, DELTA, LOOP, ETA = 2 ** 16, 0.1, 812, 0.03  # Lemma 2 of end-to-end-theorem
P = 2.0 ** -256


# By rounds of Keccak: r, and the bits of the first three round errors (Assumption (value proof)).
ROUNDS = {12: (93, (146, 117.2, 115.3)), 24: (95, (135.7, 116.9, 115.2))}


def last_error(t, r):
    """Bits of the last round's error, at t positions."""
    return sum(17 - node.bit_length() for node in range(t, 2 * t)) - t * log2((767 + r) / t)


def work(size):
    """Work for a collision on this many bytes of h: half the birthday level."""
    return 2.0 ** (min(4 * size, 255.5) - 1)


def kappa_long(T, name):
    return T * 2.0 ** -128 + 4 * T * T * P


def kappa_short(T, name):
    """Theorem S of short-block-proof, with Q = T and T_1 = 2T, at the errors of the variant's larger seal."""
    p, W = worst(name), work(64)
    challenges = T * (p["eps"] + p["tags"]) + T * T * p["junk"]
    inner = min(challenges / (1 - th) + 32 * p["S"] * T * T / (th * th * W)
                + 8 * T * (1 + T * (2.0 ** -p["b"] + 2.0 ** (1 - p["b_h"]))) / (th * W)
                for th in (.001, .003, .01, .03, .06, .1, .15, .2, .3, .4, .5, .6))
    return T * p["outer"] + T * T * (4 * P + 1.5 * 2.0 ** -p["node"]) + inner


def alloc(T, name, undo, rounds):
    """Theorem 4 of end-to-end-theorem: a lucky challenge, or a collision found by rewinding."""
    t, grinding, digests = SETS[name]
    r, early = ROUNDS[rounds]
    errors = (*early, last_error(t, r))
    c = ((COLUMNS + 1) / DELTA, 0, 0, 1 / DELTA + (LOOP + 1) / (1 - ETA) ** 2)
    luck = max(2.0 ** -(errors[i] + grinding[i]) for i in range(4))
    rewinding = max(2.0 ** -grinding[i] * (1 / work(digests[i]) + c[i] / work(64)) for i in range(4))
    return T * luck + undo ** 2 / (4 * undo - 2) * T * T * rewinding


def bound(T, name, kappa, undo=2, root_as_oracle=False, rounds=12, success_bound=False):
    run = 2 * T if kappa is kappa_short else T  # the main run and its reader
    truncated = 2 * run / work(32)  # nf and fg
    if success_bound:  # the reading of Appendix C of ledger-theorem-no-oracle
        truncated = 2 * run * run * (2.0 ** -257 + 2.0 ** -512)
    root = (T * T / 2 + T) * P if root_as_oracle else run / work(32)  # the nullifier root
    return kappa(T, name) + 2.25 * T * T * P + truncated + root + (1 + 2 ** -10) * alloc(T, name, undo, rounds)


def with_authority(T, name, kappa):
    """Theorem AO at 40 ranks: Theorem T3, Lemma EQ and Theorem SO."""
    return authority(Setting())(T, None) + 5 * T * 2.0 ** -192 + 3 * T * T * P + bound(T, name, kappa)


def bits(name, kappa, success=0.5, f=bound, **options):
    lo, hi = 30, 135
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(2.0 ** mid, name, kappa, **options) > success else (mid, hi)
    return floor(10 * lo) / 10


for label, value in (
    ("set", lambda n: n),
    ("stub bytes", lambda n: sum(SETS[n][2])),
    ("L, bound 1/2", lambda n: bits(n, kappa_long)),
    ("K0, bound 1/2", lambda n: bits(n, kappa_short)),
    ("K0, bound 1", lambda n: bits(n, kappa_short, 1)),
    ("K0, bound 2^-20", lambda n: bits(n, kappa_short, 2 ** -20)),
    ("K0, bound 1/2, undo cost 8", lambda n: bits(n, kappa_short, undo=8)),
    ("K0, bound 1/2, root as an oracle", lambda n: bits(n, kappa_short, root_as_oracle=True)),
    ("K0, bound 1/2, success bound too", lambda n: bits(n, kappa_short, root_as_oracle=True, success_bound=True)),
    ("K0, bound 2^-20, the same", lambda n: bits(n, kappa_short, 2 ** -20, root_as_oracle=True, success_bound=True)),
    ("L, bound 1/2, 24 rounds", lambda n: bits(n, kappa_long, rounds=24)),
    ("K0, bound 1/2, 24 rounds", lambda n: bits(n, kappa_short, rounds=24)),
    ("spend authority, K0, bound 1/2", lambda n: bits(n, kappa_short, f=with_authority)),
):
    print(f"{label:34}" + "".join(f"{value(n):>8}" for n in SETS))

# The late loop fails with probability at most ETA, at the lead d = 2m + 2r.
with redirect_stdout(StringIO()):
    loop = run_path(str(VARIANT / "late_loop.py"))
for rounds, (r, _) in ROUNDS.items():
    etas = [loop["failure"]([COLUMNS >> (node.bit_length() - 1) for node in range(t, 2 * t)],
                            768 + r, 512 + 2 * r, DELTA, [2] * 300 + [1] * (LOOP - 300))
            for t, _, _ in SETS.values()]
    print(f"{f'late loop fails, {rounds} rounds':34}" + "".join(f"{eta:8.4f}" for eta in etas))
