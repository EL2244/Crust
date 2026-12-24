"""Margins, chances and bytes of Moulin in two rounds, for majority-two-rounds.py. Steps are those of proofs/moulin-two-rounds.md,
section 1. The batch is that of _majority_model.py, with no sealed layer."""
from bisect import bisect
from functools import cache
from math import ceil, comb, exp, expm1, inf, isqrt, log2, prod

import numpy as np

import _majority_model as model
from _majority_model import STANDARD, per, total, vp, vq
from _moulin import CELL, P, SETS, STEP, TOP, UNIT, VOID, density_constant, test_rate
from counts import BIT_PRODUCTS, MASK_SIGNS, NOISE_SIGNS, less

K, R, TAG, VALUE = 32, 768, 32, 5.5  # attempts of a batch, repetitions of the link, bytes of a tag and of a value modulo P
LO, HI = SETS["small"]["window"]
B = float(SETS["small"]["bound"])
SIGNS = STANDARD / (1 - VOID) / test_rate("small")  # the chance that an accepted attempt signs; STANDARD counts void attempts
PRIMES = [p for p in range(2, 2**14) if all(p % r for r in range(2, isqrt(p) + 1))]
CELL_LO = CELL * np.arange(120)
CELL_HI = np.minimum(CELL_LO + CELL, P)


def link(n, f, m):
    """V_y and W_y of a link on n values (proof, section 2)."""
    v = isqrt(46788 * (11 * n // 20 if n >= 1000 else n) * P * P // 1000) + 32 * m
    return v, 61 * (f + 1) * v // 10


def margin(f, m, links=((384 * K, 448),)):
    """e_max. links lists the count of values of each link with the sum of their weights."""
    spread = sum(2 * weight * (w - v) for n, weight in links for v, w in [link(n, f, m)])
    return per((f + 1) * (spread + 896 * (P + m)) + P, m)


def admitted(g, e):
    """For each digit and cell, whether the cell is admitted, and the least value of v less the mask."""
    d = np.arange(g)[:, None]
    low, high = d * P // g - e, -(-(d + 1) * P // g) + e
    least = (low - CELL_HI + 1) % P
    return (LO <= least) & (least + high - low + CELL_HI - 1 - CELL_LO < HI), least


@cache
def accept(g, e):
    """The chance of b = 1, for a uniform v and the density of the noise inside its range."""
    ok, least = admitted(g, e)
    mass = np.exp(-(least + e) / UNIT) * -expm1(-P / g / UNIT) * -np.expm1(-(CELL_HI - CELL_LO) / UNIT)
    return density_constant() * UNIT / P * float((ok * mass).sum())


@cache
def from_full(p, length):
    """Mean lists, bodies and accepts until n attempts are spent, for each n up to K."""
    out = [np.zeros(3)]
    for n in range(1, K + 1):
        k = min(length, n)
        passed = sum((1 - p) ** (i - 1) * p * (out[n - i] + (0, 0, 1)) for i in range(1, k + 1))
        out.append((1, k, 0) + passed + (1 - p) ** k * out[n - k])
    return out


@cache
def lists(p, length, void=VOID):
    """Mean lists, bodies and signatures of a batch. A void attempt is never listed."""
    mean = sum(comb(K, n) * (1 - void) ** n * void ** (K - n) * x for n, x in enumerate(from_full(p, length)))
    return mean * (1, 1, SIGNS)


@cache
def least_power(p, bound):
    """The least e with p^e at or above the bound."""
    return next(e for e in range(1, 999) if p**e >= bound)


@cache
def label(primes, bits):
    """Bytes of the part of a label for each prime, in a dense code."""
    return [least_power(p, 2**bits) * log2(p) / 8 for p in primes]


@cache
def table(primes, bits):
    """Bytes of a table with row 0 of each level left out, and of the reject digest."""
    return sum((p - 1) * sum(label(primes, bits)[i + 1:]) for i, p in enumerate(primes[:-1])) + 64


@cache
def batch(f, holders, kappa, m, more=(0, 0)):
    """Bytes of the batch at a party that deals, rounds and holds, with no sealed layer."""
    sealed, model.SEALED = model.SEALED, False
    sent = total(model.packed_batch(f, kappa, m, holders, K, "rounder", more) if kappa > 1 else model.plain_batch(f, m, K, True, more))
    model.SEALED = sealed
    return sent


def coin_bytes(f, holders, kappa, m, bits, products, shown, kept):
    """Bytes of a batch for these counts of bits, products, revealed bits and kept values in each attempt, with no check."""
    if kappa == 1:
        return K * VALUE * ((bits + products) * (1 + (f - 1) / (f + 1)) + shown + kept * (1 + (m - f - 2) / (f + 1)))
    work, wide, told = (m - f - kappa - 1) / (m - f), (kappa - 1) / (m - f), kappa * (holders - f - 2) / (m - f)
    return per(K, kappa) * VALUE * ((2 * bits + products) * (1 + wide + work) + shown * (1 + wide) + kept * (1 + wide + told))


def scaled(g, e, s, candidates, packed):
    """The scaled window: the chance to accept, the chance of a void attempt, and the counts for coin_bytes. None if the cells are too few."""
    nat, w = s * UNIT, P / g
    if (g - 2) * w < (25.8 * B + 0.0132) * nat + 2 * e:
        return None
    steps = next(i for i in range(44) if round(w / 2**i) <= 2**-9.5 * nat)
    last, n, place = round(w / 2**steps), (g - 1).bit_length(), (ceil(w) - 1).bit_length()
    x, digits, monomials = last / nat, steps + n + 1, 2**n - 1 - n
    chance = exp(-9 * B - 0.0132 - e / nat) * -expm1(-w / nat) / (w / nat) * (expm1(x) / x) ** 4 * -expm1(-x) / x
    bits = 46 * digits + 4 * (last.bit_length() - 1) + candidates * (n + place)
    each = monomials + per(place, 2) + 2 * sum(less(per(place, 2))) + 1 + g * packed
    products = digits * (23 + sum(less(23))) + monomials + g - 1 + candidates * each
    return chance, (1 - P / 2 ** (n + place)) ** candidates, (bits, products, 3 * candidates, (g + 1) * candidates)


class Form:
    """One parameter set. helpers: f = T - 1 and m parties prepare. window: (s, candidates) for the scaled window.
    Bytes of a speaker: once for a batch (dict fixed), for each attempt that is not void (dict live), a body, round 1."""

    def __init__(c, t, n, primes, packed=True, helpers=False, m=None, bits=200, window=None, rough=False):
        f = t - 1 if helpers else (t - 1) // 2
        holders = max(t, 2 * f + 1)
        kappa, least = model.packing(f, n, holders) if packed else (1, holders)
        m = m or least
        c.t, c.f, c.m, c.holders, c.kappa, c.primes, c.bits, c.window = t, f, m, holders, kappa, primes, bits, window
        c.modulus, c.g, c.k = prod(primes), primes[-1], (m + 1) // 2 - f if helpers else 1
        links = ((257 * K, 50), (127, 398)) if helpers else ((384 * K, 448),)
        c.ok = len(set(primes)) == len(primes) <= 11 and 2**34 <= c.modulus <= P // 4 and all(
            4 * (f + 1) * (w - v) < P * c.modulus for n_, _ in links for v, w in [link(n_, f, c.modulus)])
        if not c.ok:
            return
        c.e, c.void, coin = margin(f, c.modulus, links), VOID, 0
        if window:
            found = scaled(c.g, c.e, *window, kappa > 1)
            c.ok = bool(found)
            if found:
                c.p, c.void, counts = found
                coin = coin_bytes(f, holders, kappa, m, *counts) - coin_bytes(f, holders, kappa, m, NOISE_SIGNS + MASK_SIGNS, BIT_PRODUCTS, 2, 242)
        else:
            c.p = accept(c.g, per(c.e, 2**27) * 2**27 if rough else c.e) if c.e < P // 8 else 0
            c.ok = c.p > 0
        if not c.ok:
            return
        if rough:
            c.p = round(c.p, 4)
        ext = [least_power(p, (m if helpers else t) + c.k) for p in primes]
        element = lambda counts: sum(x * e * log2(p) for x, e, p in zip(counts, ext, primes)) / 8
        c.one, c.whole = sum(log2(p) for p in primes) / 8, element([1] * 11)  # a value modulo M; an element of each field
        c.blinds = element(least_power(p**e, 2**135) for e, p in zip(ext, primes))
        keys = element(least_power(p, 2**bits) for p in primes)
        seed, c.kept, reps = VALUE * (5 if bits <= 219 else 6), (1 - 10 / (61 * (f + 1))) ** (f + 1), R * len(links)
        values = sum(n_ for n_, _ in links)
        polynomials = [sum(per(n_ - K * (n_ >= K * 257), e * c.k) for n_, _ in links) + per(K, c.k) for e in ext]
        c.label, c.base = sum(label(primes, bits)), batch(f, holders, kappa, m)
        if helpers:
            sends = lambda degree: max(m - degree - 2, 0) / (m - f)
            masks = sends(f + c.k - 1) * (element(polynomials) + c.blinds) + sends(f + 2 * c.k - 2) * reps * c.whole
            dealt = (m - 1) * (keys + c.blinds * (c.k > 1) + TAG) + (holders - 1) * (seed + 5 * VALUE + TAG)
        else:
            masks = (t - f - 2) / (f + 1) * (element(polynomials) + reps * c.whole + c.blinds)
            dealt = (t - 1) * (keys + seed + TAG)
        more, openings = (26, 32), 10 * VALUE + 3 * (vp(8) + vq(16))
        shared = dict(
            batch=batch(f, holders, kappa, m, (values + 15 * K + reps + more[0], more[1])) - c.base + coin, masks=masks,
            switch=values * c.one, link=reps * (c.one + c.kept * (VALUE + c.whole)),
            tests=c.blinds * (1 + (c.k > 1)) + openings + 7 * TAG * (holders - 1) + 127 * VALUE * helpers)
        c.fixed = shared | dict(offsets=reps * (VALUE + 1 / 8), keys=dealt)
        c.live = dict(D=(257 if helpers else 384) * VALUE, rows=c.g * (f + 1) * seed, table=table(primes, bits))
        c.w = vq(1536)
        c.body, c.first = vq(1280) + c.one + (f + 1) * c.label, (f + 1) * 15 * VALUE
        c.added = sum(c.fixed.values()) / K + sum(c.live.values())
        c.ahead = c.base + sum(c.fixed.values()) + K * (1 - c.void) * (sum(c.live.values()) + c.w)
        if helpers:
            c.tags = element((t * least_power(p, 2**bits) + 1) * x for p, x in zip(primes, polynomials))
            c.hand = c.base + sum(shared.values()) + c.tags + K * (t + 1) * 15 * VALUE + K * (1 - c.void) * (c.live["D"] + c.live["rows"] + c.w)

    def signer(c, length):
        """Bytes and rounds for a signature."""
        waves, bodies, signed = lists(c.p, length, c.void)
        return (c.ahead + waves * c.first + bodies * c.body) / signed, 2 * waves / signed

    def helper(c):
        """Bytes for a signature at a helper that holds points."""
        return c.hand / (K * (1 - c.void) * c.p * SIGNS)

    def busiest(c, length=5):
        return max(c.signer(length)[0], c.helper() if hasattr(c, "hand") else 0)


def near(x, limit):
    """The prime nearest to x, among those under the limit."""
    i = min(max(bisect(PRIMES, x), 1), bisect(PRIMES, limit) - 1)
    return min(PRIMES[i - 1:i + 1], key=lambda p: abs(p - x))


def starts(limit):
    """Lists with a top prime G from 5 to 257. The lower primes are a run of neighbours under 300, or three to five primes in the
    ratios 1/k, ..., 1/2, 1, which keep a table short."""
    runs = [tuple(PRIMES[i:i + k]) for k in range(4, 11) for i in range(62 - k)]
    runs += [tuple(near(2 ** (x / 8) / (k - i), limit) for i in range(k)) for k in (3, 4, 5) for x in range(48, 112)]
    return {(*low, g) for low in runs for g in PRIMES[2:55] if 2**34 <= prod(low) * g <= P // 4}


def moves(primes, limit):
    """Lists one move away: a prime changes, two change against each other, two merge, one splits, or G trades places."""
    low, g, out, last = primes[:-1], primes[-1], [], bisect(PRIMES, limit) - 1
    at = lambda x: near(x, limit)
    change = lambda p: {PRIMES[min(max(PRIMES.index(p) + d, 0), last)] for d in (-3, -2, -1, 1, 2, 3)} | {at(p * 2 ** (d / 4)) for d in (-4, -2, -1, 1, 2, 4)}
    out += [(low, x) for x in change(g)]
    for i, p in enumerate(low):
        rest = low[:i] + low[i + 1:]
        out += [(rest + (x,), g) for x in change(p)] + [(rest + (g,), p), (rest, at(g * p))] + [(rest + (at(p**0.5 * r), at(p**0.5 / r)), g) for r in (1.2, 2)]
        out += [(rest + (at(p * r),), at(g / r)) for r in (0.7, 0.85, 1.2, 1.4)]
        for j, q in enumerate(rest[i:], i):
            others = rest[:j] + rest[j + 1:]
            out += [(others + (at(p * q),), g)] + [(others + (at(p * r), at(q / r)), g) for r in (0.5, 0.7, 0.85, 1.2, 1.4, 2)]
    return {(*sorted(a), b) for a, b in out if 5 <= b < 300}


def cheapest(t, n, window=False, limit=300, **more):
    """A list of primes under the limit on which the busiest party sends little with lists of five: the best start of each length, then
    a climb by single moves. With helpers a twentieth of the other party's bytes counts too, so that no kilobyte is bought with twenty.
    The search rounds margins up and chances to four places. It finds a local optimum, so its prices are upper bounds."""
    weigh = lambda x: x.busiest() + (min(x.signer(5)[0], x.helper()) / 20 if hasattr(x, "hand") else 0)

    @cache
    def price(primes):
        good = P / 2 ** ((primes[-1] - 1).bit_length() + (per(P, primes[-1]) - 1).bit_length())
        choices = [(s, x) for s in (4, 3) for x in ((2, 3) if good > 0.9 else (8, 10))] if window else [None]
        forms = [Form(t, n, primes, window=x, rough=True, **more) for x in choices]
        return min(((weigh(x), primes, x.window) for x in forms if x.ok), default=(inf, primes, None))

    ends = []
    for k in range(4, 12):
        here = min((price(x) for x in starts(limit) if len(x) == k), default=(inf,))
        while here[0] < inf:
            step = min(price(x) for x in moves(here[1], limit))
            if step[0] >= here[0]:
                ends.append(here)
                break
            here = step
    _, primes, choice = min(ends)
    return min((Form(t, n, primes, window=choice and (choice[0], x), **more) for x in range(1, 16 if window else 2)), key=weigh)
