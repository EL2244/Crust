"""Counts and conditions of proofs/glaze-lasting-pool-setup.md. Bytes are those of one party, sent and received, on the count of moulin/costs.py."""
import os
import sys
from dataclasses import dataclass
from importlib import import_module
from math import comb, erfc, exp, log, log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "moulin"))
costs = import_module("costs")
chain_variance = import_module("_moulin").chain_variance

P, SLOTS, TAG, STARTS = costs.P, 16384, 32, 10      # STARTS: log2 of the cap on set-ups
up = lambda a, b: -(-a // b)
add, listed, echo, summed = costs.add, costs.listed, costs.echo, costs.summed
both = lambda x: (x, x)


@dataclass
class Form:
    parties: int = 25
    signers: int = 17
    degree: int = 1024
    rank: int = 8
    bits: int = 136      # of the prime Q
    k: int = 12          # values in a row
    d: int = 8           # columns beyond 2k - 1: a false polynomial of degree 2k - 2 misses at least d + 1 columns
    digit: int = 11      # bits of the key of a column
    eta: int = 1
    square: bool = False  # rows on the triangle too
    base: int = 216      # base transfers of a pair
    e: int = 24          # bits of a weight of the link
    wide: tuple = (13, None)   # the chain of a mask of the lift
    lane: tuple = (17, None)   # the chain of a mask of the link
    lanes: int = 12

    n = property(lambda f: f.degree * f.rank)
    tri = property(lambda f: f.degree * f.rank * (f.rank + 1) // 2)
    dealt = property(lambda f: f.n + f.tri)
    tied = property(lambda f: f.dealt if f.square else f.n)
    columns = property(lambda f: 2 * f.k - 1 + f.d)
    rows = property(lambda f: up(f.tied, f.k))
    res = property(lambda f: f.bits / 8)


def layout(f):
    """Ciphertexts, pairs, opened squares, openings, and the largest row sum of B^2."""
    squared, masks = up(2 * f.eta * f.n + f.tri, SLOTS), up(f.tied + f.lanes, SLOTS)
    groups = up(comb(f.parties, 2) * f.base // 4, SLOTS)
    places = min(SLOTS, f.tied + f.lanes)
    return squared + masks + 3 + 9 * groups, squared + 3 * masks + 20 * groups, 2 * f.eta * f.n, f.tri + f.tied + 3 * (places - 1), max(4, 3 * masks, 20)


def session(s, x):
    costs.EXPECTED["set-up"] = x[:2]
    upload, key, products, first, answer = costs.engine(s, "set-up", x[2])
    h = costs.HASHED
    return add(listed(s, 64 + 3 * h["toss"]), upload, echo(s, 64), key, products, summed(x[3]), costs.final_check(s, h, first, answer))


def hand_over(s, count):
    """Step 1 for this many transfers among all pairs, four on one D."""
    handed = count * 6 + count // 4 * 5
    return 5.5 * handed * (s - 1) / s + TAG * (s - 1), 5.5 * handed / s + TAG * (s - 1)


def parts(f, seeded=False):
    """The parts of a set-up, in order. seeded: the prover's tags come from a seed, for a second residue in each place."""
    s, h, o = f.parties, costs.HASHED, f.parties - 1
    trees, extra = f.base // 8, up(f.lanes, f.k) + 2
    run = trees * (8 * 64 + 128) + (f.columns * f.digit + f.base / 2 + 160) * (trees - 1) / 8 + 20 * (trees + 1) + 3 * TAG      # the mean of two runs, of which the first gives the further transfers
    return {
        "engine": session(s, layout(f)),
        "hand over": hand_over(s, comb(s, 2) * f.base),
        "lift": summed(f.dealt),
        "deal": (f.dealt * f.signers / s * (s - f.signers) * f.res, f.dealt * f.res),
        "transfers": both(o * (f.base / 2 * 5.5 + run + 32 + 2 * TAG)),
        "trees": both(o * (f.columns * (f.digit * 64 + 128) + TAG)),
        "rows": both(o * (f.rows * (1 + seeded) + extra) * f.columns * f.res),
        "tests": add(listed(s, 2 * h["toss"]), echo(s, 64), both(f.lanes * f.res), listed(s, f.k * f.res), both(96 * o), echo(s, 64),
                     listed(s, (2 * f.k - 1) * f.res), both(96 * o), costs.mac_check(s, h)),
    }


def total(f, seeded=False): return add(*parts(f, seeded).values())


def store(f, seeded=False):
    o = f.parties - 1
    return f.dealt * f.res + o * (f.rows * f.columns * f.res * (1 if seeded else 2) + f.columns * (f.digit + 1) * 32 + 64) + 128


def streams(f):
    """Bytes of stream that a party expands for the rows, as prover and as verifier."""
    return 2 * (f.parties - 1) * (f.rows + up(f.lanes, f.k) + 2) * f.columns * 2 ** f.digit * f.res


ROUNDS = lambda f: 10 + f.square + 14
width = lambda c: sqrt(chain_variance(*c) if c[1] else chain_variance(c[0]))


def lengths(f):
    """Bounds that hold for each key: the length of all dealt values, and of the tied ones."""
    sk, tr = f.eta * sqrt(f.n), sqrt(f.rank * (f.rank + 1) / 2) * f.eta ** 2 * f.degree ** 1.5
    return sqrt(sk * sk + tr * tr), sqrt(sk * sk + tr * tr) if f.square else sk


def conditions(f, widths=7.0):
    """The figures of Lemmas T3 to T5, as log2 where small."""
    whole, tied = lengths(f)
    top, sw, sy = 2 ** (f.e - 1), width(f.wide), width(f.lane)
    x1, x2, x3 = whole / sw, top * tied * sqrt(f.lanes + 2 * sqrt(98 * f.lanes) + 196) / sy, top * tied * sqrt(f.lanes * f.tied) / sy
    iota = 14 * x1 + x1 * x1 + 14 * x2 + x2 * x2 / 2 + x3 * x3 / 2
    shift = 14 * top * tied
    bound = widths * sy * sqrt(f.parties) + f.parties * P / 2 + shift
    one = (2 * (bound + shift) / P + 1) / 2 ** f.e
    theta = (1 + 2.0 ** -f.digit) ** f.columns
    tie = 4 * theta ** (f.signers - 1) * 1.0001 * 2.0 ** -f.bits + 2 / P ** 3 + one ** f.lanes + 2 * f.lanes * exp(-98)      # Q lies just under 2^bits
    pairs = (f.parties - f.signers + 1) * (f.signers - 1)
    # Excess of the masks' chains over Gaussians (the engine's Lemma 8): a chain of j draws reads j tables and makes j - 1 additions.
    draws = lambda count, c: count * ((c[0] + bool(c[1])) * 2 ** -104.04 + (c[0] + bool(c[1]) - 1) * 2 ** -104.62)
    masks = draws(f.dealt, f.wide) + draws(f.lanes, f.lane)
    fails = f.lanes * erfc(widths / sqrt(2)) + f.dealt * erfc((P / 2 - f.eta ** 2 * f.degree) / (sw * sqrt(2 * f.signers)))
    x = layout(f)
    holds = (x[0] <= 176 and x[1] <= 192 and x[4] <= 24 and f.k > f.d and P % (2 * f.degree) == 1 and f.eta ** 2 * f.degree < P / 2 and f.base % 8 == 0
             and log2(bound + shift) < f.bits - 2 and f.e + 1 < f.bits - 1 and log2(tie) < -128 and log2(iota) < -9 and log2(masks) < -82 and fails < 1e-6)
    return dict(iota=log2(iota), bound=log2(bound), one=log2(one), lanes=f.lanes * log2(one), tie=log2(tie), masks=log2(masks), fails=fails, holds=holds,
                digits=STARTS + log2(pairs) - (f.d + 1) * f.digit, runs=STARTS + log2(5 * (f.parties - f.signers + 1) * f.parties) - f.base, factor=2 ** STARTS * iota / log(2))


LATE = dict(lane=(18, None), lanes=12)
MAIN = dict(square=True, lane=(21, None), lanes=50)
