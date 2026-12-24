"""Constants, conditions and counts of proofs/glaze-lasting-setup-modules.md. Bytes are those of one party, sent and received, on the count of _lasting_setup.py."""
from dataclasses import dataclass, replace
from math import ceil, comb, erfc, exp, log, log2, pi, sqrt

import _lasting_samples as samples
import _lasting_setup as ring
from _lasting_setup import add, both, costs, echo, listed, up

Q, PRIME, DEG, ROWS, TAG, HASH = 2**132 - 10239, 8380417, 256, 256, 32, 64
CHAIN = [1, 6]
while len(CHAIN) < 48:
    CHAIN.append(7 * CHAIN[-1] - CHAIN[-2])
GROWTH = (7 + sqrt(45)) / 2
width = lambda c: 13.2 * sqrt(sum(a * a for a in CHAIN[:c[0]]) + c[1] ** 2)
sm = lambda s: 2 * sum(exp(-2 * pi * pi * s * s * j * j) for j in (1, 2, 3))


def over(dof, bits):
    """The least 1 + e, in thousandths, with dof (e - ln(1 + e)) / 2 >= bits ln 2."""
    e = 0.0
    while dof * (e - log(1 + e)) / 2 < bits * log(2):
        e += 0.001
    return 1 + e


@dataclass
class Form:
    parties: int = 25
    signers: int = 17
    key: int = 32          # rank of the engine key
    aux: int = 18          # rank r of the fresh secrets
    digits: int = 10       # digits of a grower's key, modulo PRIME
    base: int = 216
    small: float = 4.2
    hard: float = 2.0**61
    # A pair (m, a) is Chain(m; a) of Moulin's signing layer.
    noise: tuple = (21, 139 * 2**51)       # noise of the square's samples
    pair_noise: tuple = (21, 230 * 2**50)  # noise of the samples of pairs
    value: tuple = (8, 163 * 2**14)        # a and D
    cut: int = 67
    pair_cut: int = 68
    step: int = 92         # log2 of the step of the square; the step of a pair is Q // PRIME
    open_cut: int = 84     # cut of an opened product
    hand_cut: int = 104    # cut of a handed product
    y: tuple = ((4, 744), (25, 151 * 2**60), (11, 207 * 2**17), (24, 163 * 2**57), (10, 229 * 2**19), (24, 191 * 2**58))      # masks of the six lists
    bound: tuple = (44 * 2**30, 46 * 2**151, 42 * 2**66, 41 * 2**147, 60 * 2**64, 51 * 2**150)      # bounds on their squared lengths, for one party
    lift: tuple = (11, 199 * 2**22)        # w
    cover: tuple = ((30, 179 * 2**74), (36, 152 * 2**91), (37, 149 * 2**94))      # the dealer's mask, the grower's mask, the dither
    share: tuple = (0.93, 0.8, 0.98)       # the part of each of these masks that the proof gives to secrets (and not to noise)
    k1: int = 4096
    k2: int = 1024
    opened: int = 172      # columns
    starts: int = 10

    res = 16.5
    n = property(lambda f: f.key * DEG)
    tri = property(lambda f: f.key * (f.key + 1) // 2 * DEG)
    held = property(lambda f: f.parties // 2)       # the most partners toward which a party holds, or grows
    sizes = property(lambda f: ((f.key + 2 * f.key * f.aux) * DEG, 2 * f.key * (f.aux + 1) * DEG, (f.aux + 1) * DEG, (f.aux + 1) * DEG, f.digits * (1 + f.aux * DEG), f.digits * (f.aux + 1) * DEG))


# The second column of Table 2, for ranks up to 35.
HIGH = dict(noise=(22, 195 * 2**50), pair_noise=(22, 132 * 2**50), cut=66, pair_cut=67, y=((4, 932), (25, 204 * 2**60), (11, 207 * 2**17), (24, 187 * 2**57), (10, 229 * 2**19), (24, 223 * 2**58)),
            bound=(33 * 2**31, 48 * 2**150, 42 * 2**66, 40 * 2**146, 60 * 2**64, 49 * 2**149), cover=((30, 252 * 2**73), (36, 210 * 2**90), (37, 190 * 2**93)), share=(0.85, 0.7, 0.98), k1=8192)
LISTS = ("secrets", "noise", "holder", "holder's noise", "grower", "grower's noise")
cap = lambda n: ceil((sqrt(n) + 22) ** 2 / 2)      # the test on a block of the matrix of projections


def lengths(f):
    others = (f.parties - 1, f.parties - 1, 1, 1, 1, 1)
    return [sqrt(o * b) / 5 for o, b in zip(others, f.bound)]


def values(f):
    """Values in the first matrix, in the mean over the roles, and in the second."""
    half = (f.parties - 1) / 2
    return f.sizes[0] + half * f.sizes[2] + f.sizes[4] + ROWS * (4 + 2 * half) + 1, f.n + 2


def proof(v, k, t):
    """Bytes of a proof on v values: two polynomials, t columns with salts, and the mean number of nodes on their paths."""
    n, rows = 8 * k, ceil(v / (k - t)) + 2
    nodes, level = 0.0, n
    while level > 1:
        hit = lambda g: 1 - comb(n - g, t) / comb(n, t) if n - g >= t else 1.0      # a group of g leaves holds an opened one
        g = n // level
        nodes += level * (hit(2 * g) - hit(g))
        level //= 2
    return (3 * k - 1) * 16.5, t * (rows * 16.5 + 32) + nodes * HASH


def soundness(k, t): return comb(5 * k, t) / comb(8 * k, t) + (16 * k + 4) / Q


def conditions(f, runs=None):
    """Precisions, factors and margins, as in Lemmas SM1 to SM5. runs counts the runs of honest parties."""
    m = f.parties - f.signers + 1
    runs = runs or m * 2**f.starts
    s, ln, y = f.sizes, lengths(f), [width(c) for c in f.y]
    cover, grow, dither = (width(c) for c in f.cover)
    w, e1, e2, v, p, h = width(f.lift), width(f.noise), width(f.pair_noise), width(f.value) / PRIME, PRIME, f.held
    room = lambda x: x * x - 6.25
    # Each hint splits its mask among the classes of secrets that it reads: share[j] of the room goes to class j.
    prec = lambda op2, mask, share: op2 / (room(mask) * share)
    secrets = prec(cap(s[0]), y[0], 1) + prec(256 * ln[1] ** 2, cover, f.share[0]) + prec(512 * ln[0] ** 2, w, 1)
    noise = prec(cap(s[1]), y[1], 1) + prec(256 * ln[0] ** 2, cover, 1 - f.share[0])
    a = prec(p * p * cap(DEG), y[2], 0.99) + prec(p * p * 128 * ln[5] ** 2, dither, f.share[2])
    u = prec(cap(f.aux * DEG), y[2], 0.01) + prec(128 * ln[5] ** 2, dither, 0.01)
    e_hold = prec(cap(s[3]), y[3], 1) + prec(128 * ln[4] ** 2, dither, 0.99 - f.share[2])
    d = prec(p * p * cap(f.digits), y[4], 0.99) + h * prec(p * p * ln[3] ** 2, grow, f.share[1])
    vv = prec(cap(f.digits * f.aux * DEG), y[4], 0.01) + h * prec(128 * ln[3] ** 2, grow, 0.01)
    e_grow = prec(cap(s[5]), y[5], 1) + h * prec(128 * ln[2] ** 2, grow, 0.99 - f.share[1])
    left = lambda sigma, x: (sigma ** -2 + x) ** -0.5
    s0 = dict(secrets=left(f.small, secrets), u=left(f.small, u), v=left(f.small, vv), a=left(v, a), d=left(v, d))
    e0 = dict(noise=left(e1, noise), holder=left(e2, e_hold), grower=left(e2, e_grow))
    low = min(s0.values())
    flat = sqrt(max(low * low - 3.2 ** 2, 1e-9))
    each = sm(3.2) + sm(flat) + sm(low) + sm(3.2 * flat / low)
    count = s[0] + h * s[2] + s[4]
    hints = (count * each + (2 * f.tri + 2 * h * f.digits * DEG + ROWS * (4 + 2 * h)) * sm(2.5)) * 1.01
    # Shifts that Lemma N4 drops: the own square under w, and the wraps modulo PRIME under the masks of pairs.
    square = sqrt(over(2 * f.key, 148) * f.n * f.small ** 2 * over(f.n, 141) * f.n * f.small ** 2)
    top = 32 * v * p
    wrap = (p * ln[2] * (top / p + 2) * sqrt(f.digits * h) / grow) ** 2 + (p * ln[4] * (top / p + 2) * sqrt(DEG * h) / dither) ** 2
    total = runs * ((square / w) ** 2 + wrap)
    shifts = 14 * sqrt(total) + total / 2
    draws = lambda c, count: count * ((c[0] + 1) * 2 ** -104.04 + c[0] * 2 ** -104.62)
    exact = (count * 2 ** -100.48 + draws(f.noise, s[1]) + draws(f.pair_noise, h * s[3] + s[5]) + draws(f.value, h * DEG + f.digits) + draws(f.lift, f.tri) + draws(f.cover[0], f.tri)
             + draws(f.cover[1], h * f.digits * DEG) + draws(f.cover[2], h * f.digits * DEG) + sum(draws(c, ROWS * (h if i in (2, 3) else 1)) for i, c in enumerate(f.y)))
    chains = [f.noise, f.pair_noise, f.value, f.lift, *f.cover, *f.y]
    grown = all(width(c) / width((c[0], 0)) < GROWTH for c in chains)
    # Honest failures, for normal values.
    res = lambda c: 4.0 ** c / 12
    own = (f.small ** 2, e1 * e1 + res(f.cut), None, e2 * e2 + res(f.pair_cut), None, e2 * e2 + res(f.pair_cut))
    mean = [y[i] ** 2 + (s[i] / 2 * own[i] if own[i] else (DEG if i == 2 else f.digits) / 2 * (v * p) ** 2 + s[i] / 2 * f.small ** 2) for i in range(6)]
    fits = min(b / (ROWS * x) for b, x in zip(f.bound, mean)) >= over(ROWS, 24)
    n_, t_ = f.parties, f.signers
    product = sqrt(t_ * cover ** 2 + 2 * (f.aux + 1) * DEG * n_ * n_ * f.small ** 2 * own[1])
    wrong = f.tri * erfc((2.0 ** (f.step - 1) - n_ * 2.0 ** (f.open_cut - 1)) / product / sqrt(2))
    wraps = f.tri * erfc(Q / 2.0 ** (f.step + 1) / sqrt(t_ * w * w + 2 * DEG * (n_ * f.small ** 2) ** 2) / sqrt(2))
    pair = sqrt(grow ** 2 + dither ** 2 + own[3] * ((v * p) ** 2 * (DEG + 1) + 2 * f.aux * DEG * f.small ** 2))
    misfit = comb(n_, 2) * f.base * f.digits * erfc((Q // p / 2 - 2.0 ** (f.hand_cut - 1) - (7 * v * p) ** 2) / pair / sqrt(2))
    good = (t_ - 1) * (soundness(f.k1, f.opened) + 1 / Q) + (2 + 2 * m * n_) * 2 ** -136.6 + (1 + m * n_) / Q + 2 ** -139 + exp(-98)
    tie = 4 * (1 + 2 ** -11) ** (31 * (t_ - 1)) / Q + (t_ - 1) * soundness(f.k2, f.opened)
    holds = (low >= 3.6 and min(e0.values()) ** 2 > f.hard ** 2 + 9 and shifts < 0.1 and grown and fits and wrong + wraps < 1e-9 and misfit < 1e-7
             and max(ln) * 4 < Q and f.digits * log2(p) >= 220 and log2(good) < -109 and log2(tie) < -112 and f.base <= DEG and log2(hints + exact) < -40.9 and log2(exact) < -78 and log2(square) < 18.7
             and f.k1 > 2 * f.opened and f.k2 > 2 * f.opened)
    hops = 2 * f.key + m * (f.held + f.digits)
    return dict(s0=s0, e0={k: log2(x) for k, x in e0.items()}, lengths=[log2(x) for x in ln], hints=log2(hints), exact=log2(exact), shifts=shifts, square=log2(square), wrap=log2(wrap) / 2,
                wrong=wrong + wraps, misfit=misfit, good=log2(good), tie=log2(tie), hops=hops, loss=log2(hops) + f.starts, holds=holds)


def shares(f, direct=None):
    """Drawn sharings and their move, or the deal of the ring form at N <= T + 1."""
    s, t, count = f.parties, f.signers, f.tri + f.n
    if s <= t + 1 if direct is None else direct:
        return (f.tri * t / s + f.n) * (s - t) * f.res, count * f.res * (s > t)
    return (up(count, s - t + 1) * (s - t) + count) * f.res, 2 * count * f.res


def parts(f, base="trees", keys=samples.Keys()):
    """The parts of a set-up, in order."""
    s, h, o, half = f.parties, costs.HASHED, f.parties - 1, (f.parties - 1) / 2
    extra = (s - 1).bit_length()
    old = ring.Form(parties=s, signers=f.signers, degree=DEG, rank=f.key, bits=132, base=f.base, lanes=1)
    v1, v2 = values(f)
    (q1, c1), (q2, c2) = proof(v1, f.k1, f.opened), proof(v2, f.k2, f.opened)
    zbits = [ceil(log2(b) / 2) + 1 for b in f.bound]
    link = lambda x: both(half * x)
    out = {
        "square": add((f.sizes[1] * (132 - f.cut) / 8, f.sizes[1] * (132 - f.cut + extra) / 8), (f.tri * (132 - f.open_cut) / 8, f.tri * (132 - f.open_cut + extra) / 8)),
        "pairs": add(link(f.sizes[3] * (132 - f.pair_cut) / 8), (f.sizes[5] * (132 - f.pair_cut) / 8, half * f.sizes[5] * (132 - f.pair_cut) / 8),
                     link(f.base * f.digits * (132 - f.hand_cut) / 8), link(f.base * 23 / 8), both(3 * o * TAG)),
        "proofs": add(listed(s, 64 + 2 * HASH + 6 * h["toss"]), *[echo(s, 64)] * 4, (ROWS * (zbits[0] + zbits[1]) / 8, ROWS * (zbits[0] + zbits[1] + 2 * extra) / 8),
                      link(ROWS * (zbits[2] + zbits[3]) / 8), (ROWS * (zbits[4] + zbits[5]) / 8, half * ROWS * (zbits[4] + zbits[5]) / 8), listed(s, (half + 3) * f.res),
                      (q1 + c1 + q2 + c2, (f.signers - 1) * (q1 + c1 + q2 + c2)), echo(s, 0)),
        "shares": shares(f),
    }
    x = ring.parts(old) if base == "trees" else samples.parts(old, keys)
    out["transfers"] = tuple(a - o * f.base / 2 * 5.5 for a in x["transfers"])
    for name in ("trees", "rows") if base == "trees" else ("trees", "keys", "samples"):
        out[name] = x[name]
    last = add(echo(s, 64), both(96 * o), echo(s, 64), echo(s, 0))
    if base == "trees":
        out["rows"] = both(o * (old.rows + 3) * old.columns * f.res)
        out["tests"] = add(last, listed(s, (3 * old.k - 1) * f.res))
    else:
        out["tests"] = add(last, listed(s, 4 * 22 + 3 * f.res))
    return out


def total(f, base="trees", keys=samples.Keys()): return add(*parts(f, base, keys).values())


def link_later(f):
    """Base transfers for one pair alone, both ends together: samples, products, projections and one proof from each end."""
    z = [ceil(log2(b) / 2) + 1 for b in f.bound]
    one = lambda v: min(sum(proof(v, k, f.opened)) for k in (512, 1024, 2048, 4096))
    return ((f.sizes[3] + f.sizes[5]) * (132 - f.pair_cut) / 8 + f.base * (f.digits * (132 - f.hand_cut) + 23) / 8 + ROWS * sum(z[2:]) / 8
            + one(f.sizes[2] + 2 * ROWS) + one(f.sizes[4] + 2 * ROWS) + 2000)


ROUNDS = 12 + 7 + 5      # steps 0 to 11; the turns of the links after the first; steps 13 to 17
