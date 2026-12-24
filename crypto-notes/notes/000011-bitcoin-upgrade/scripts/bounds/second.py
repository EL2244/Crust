#!/usr/bin/env python3
"""A second computation of the bounds and charges, written from the text of Appendices E, G, J and K, note 000006's
proof paper and the FAEST specification, and compared with the scripts that the note quotes.

Counts and probabilities are compared with enumeration or exact fractions in small cases. Sums are compared at
points, and with constants, where every term shows. Then the saved tables are computed again. The output ends
with the parts the two computations share and the parts computed only once.

    python3 second.py                     (under a minute; needs note 000006 beside this note)
    python3 second.py naest/quantum.py    only the comparisons with that script, and its own assertions
"""

import ast
import io
import os
import re
import sys
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations, product
from inspect import signature
from math import ceil, comb, log2, prod
from pathlib import Path
from types import ModuleType
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path[:0] = os.environ.get("NOTE_000006", "../../../000006-faest") + "/faest-v3-security/python/bounds", "../naest"
sys.path[:0] = ["../shrincs"]
import qrom, rom, shrincs, specification as table_7
from mpmath import binomial, exp, factorial, gammainc, log, mp, mpf, pi, sqrt
from parameters import SETS, ParamSet

N, K, TWO = mpf(2) ** 128, mpf(2) ** 126, mpf(2)
compared = []


def threshold(bound, level):
    """log2 of the t at which bound(t) reaches the level, by bisection, or None if bound(1) does."""
    low, high = 0.0, 300.0
    for _ in range(40):
        middle = (low + high) / 2
        low, high = (low, middle) if bound(TWO**middle) >= level else (middle, high)
    return None if bound(mpf(1)) >= level else low


def defines(s):
    """Whether a top-level statement defines something, rather than printing."""
    code = ast.unparse(s)
    if isinstance(s, ast.Assign):
        return code.split(" = ")[0].isupper() or " = cache(" in code
    return isinstance(s, (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.ClassDef)) or code.startswith("sys.path")


def load(path, text=None, keep=defines, fixed={}, arguments=()):
    """Runs the statements of a script that keep() accepts, holding the variables in 'fixed' at their values."""
    module, out = ModuleType(path), io.StringIO()
    module.__file__, module.text, module.fixed = "../" + path, text or open("../" + path).read(), fixed
    with redirect_stdout(out), patch.object(sys, "argv", [path, *arguments]):
        for s in filter(keep, ast.parse(module.text).body):
            exec(compile(ast.Module([s], []), path, "exec"), vars(module))
            vars(module).update(fixed)
    module.printed = out.getvalue()
    return module


def check(ok, *what):
    compared.append(ok)
    assert ok, [str(x)[:200] for x in what]


def same(a, b, within=1e-10):
    check(abs(a - b) <= within * abs(b), a, b)


def between(low, x, slack):
    check(low <= x <= low * (1 + slack), low, x)


def reads(text, rows, spare=0):
    """The last numbers on each line are these, to the printed precision. Of a power of two, the exponent is read."""
    lines = [line for line in text.split("\n") if line.strip()]
    assert len(lines) == len(rows), lines
    for line, row in zip(lines, rows):
        found = re.findall(r"(?:(?<![\w.])-)?\d+(?:\.\d+)?|any", line.replace("2^", " "))
        for shown, x in zip(found[len(found) - len(row) :], row, strict=True):
            slack = spare + 0.5001 / 10 ** len(shown.partition(".")[2])
            check(shown == x if "any" in (shown, x) else abs(float(shown) - x) <= slack, line, x)


def printed(f, *args):
    with redirect_stdout(io.StringIO()) as out:
        f(*args)
    return out.getvalue()


def fails(f, *args):
    try:
        f(*args)
    except AssertionError:
        return True
    return False


def law(n, p, top=None):
    """The binomial law, up to top."""
    return [comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(min(n, top or n) + 1)]


# ---- Appendix J: SHRINCS ----


@cache
def cover(sigs, h, k, a):
    """The chance that each of a fresh digest's k secrets was opened by a signature under the same few-time key."""
    exact = sigs < 100
    p, miss = (F(1, 2**h), 1 - F(1, 2**a)) if exact else (TWO**-h, 1 - TWO**-a)
    chance, total = (1 - p) ** sigs, 0
    for n in range(1, min(sigs, int(2 * sigs * p) + 400) + 1):
        chance *= (sigs - n + 1) * p / (1 - p) / n
        total += chance * (1 - miss**n) ** k
    return total


@cache
def opened(digests, n):
    """For each n digests, as sets of secrets, how many digests open only their secrets."""
    return [sum(d <= frozenset().union(*seen) for d in digests) for seen in product(digests, repeat=n)]


def fors(k, a):
    return tuple(frozenset(enumerate(d)) for d in product(range(2**a), repeat=k))


@cache
def fractions(sigs, h, kept, k, a):
    """The covered fraction of all digests, for each way in which the signatures can fall."""
    draws = product(product(range(2**kept), fors(k, a)), repeat=sigs)
    seen = lambda draw, key: frozenset().union(*(d for i, d in draw if i == key))
    return [F(sum(d <= seen(w, i) for i in range(2**kept) for d in fors(k, a)), 2 ** (h + k * a)) for w in draws]


mean = lambda xs: sum(xs) / len(xs)
price = lambda q, quantum, n=N: (4 * q * q if quantum else q) / n


def searching(m):
    for q, quantum in product((3.0, 2.0**70), (False, True)):
        same(m.search(q, quantum), price(q, quantum))
    for k in 0.5, 77.25, 129:
        same(m.bits(lambda q: q / 2**k), k)
    check(m.bits(lambda q: 1) == 0)
    same(m.level(lambda sigs, quantum: lambda q: q * sigs / 2 ** (40 + quantum), 8, 4, True), 36)
    check(m.CASES == [(1, 2**20), (1, 2**40), (2**27, 256)])
    reads(printed(m.row, "", lambda s, quantum: lambda q: q * s / 2 ** (99 - quantum)), [[79, 78, 59, 58, 64, 63]])


def covered(m):
    check(cover(3, 1, 2, 1) == mean(fractions(3, 1, 1, 2, 1)) and cover(2, 2, 1, 2) == mean(fractions(2, 2, 2, 1, 2)))
    for load, k, a in (2**-5, 10, 13), (3, 2, 1), (3000, 3, 12):
        same(m.covered(load * 2.0**60, 60, k, a), cover(int(load * 2**60), 60, k, a), 1e-9)


SHRINCS = shrincs.SPHX_LAYER_COUNT * shrincs.SPHX_XMSS_HEIGHT, shrincs.SPHX_FORS_COUNT, shrincs.SPHX_FORS_HEIGHT


def theorem_4_3(sigs, q, quantum):  # two PRF terms, 16 + 9 + 1 for the tweaked hashes, and a covered digest
    return (2 + 16 + 9 + 1 + cover(int(sigs), *SHRINCS) * N) * price(q, quantum)


def section_6(stateless, keys, sigs, q, quantum, n=N):
    """Kudinov's bounds with the script's coefficients added up, less the terms for reprogramming."""
    gamma, stateful = stateless * cover(int(sigs), *SHRINCS), keys > 0
    if quantum:
        square, linear = 364 * stateless + 212 * stateful, 36 * stateless + 18 * stateful
        return square * q * q / n + 16 * gamma * q * q + linear * q / sqrt(n)
    return (54 * stateless + 38 * stateful) * q / n + gamma * q + stateless * q * q / TWO**256.98


def kudinov(m):
    for quantum in False, True:
        same(m.shrincs(2.0**40, quantum)(2.0**50), theorem_4_3(2**40, 2**50, quantum), 1e-9)
    for (args, stateless, keys), n in product(
        [((), 1, 0), ((False, 1), 0, 1), ((False, 7), 0, 7), ((True, 4), 1, 4)], (2.0**10, 2.0**14, 2.0**128)
    ):
        with patch.object(m, "N", n):
            for sigs, q in (2.0**46, 2.0**130), (2.0**46, 2.0**70), (5, 3), (2, 11):
                same(m.kudinov(*args)(sigs, False)(q), section_6(stateless, keys, sigs, q, False, n), 1e-9)
                known = section_6(stateless, keys, sigs, q, True, n)
                S = [p * q + p * (p - 1) / 2 for p in (sigs * stateless, keys)]
                same(m.kudinov(*args)(sigs, True)(q), known + 32 * sum(S) / n + 4 * sqrt(S[1] / n), 1e-9)


# ---- Appendices J and L: the FAEST specification ----


def seeds(tau, grind):
    """Deal the challenge's bits to the repetitions in turn. Returns the leaves, and the depth of the last."""
    count = sum(2 ** len(range(i, 128 - grind, tau)) for i in range(tau))
    node, depth = 2 * count - 2, 0
    while node:
        node, depth = (node - 1) // 2, depth + 1
    return count, depth


@cache
def specification(tau, grind, em, s, q, quantum, n=N, all_terms=False, **option):
    """Theorems 10.30 and 10.42, or Lemmas 10.49 and 10.50 and Theorem 10.53, each term with q queries in all."""
    (L, D), gates, leaf, c = seeds(tau, grind), 312, 1 if em else 2, int(all_terms)
    n2, n3 = n**8 * 2**64, n**3 * 2**64
    blocks = 2 * (L - 1) + L * (2 * leaf + ceil(((640 if em else 960) + 10 * ceil((128 - grind) / tau)) / 128))
    adv = price(q, quantum, n) + option.get("charged", 0) * s * blocks / n
    injective = (q ** (2 + quantum) / n**2 + L / n) * em
    hops = option.get("prf", 1) + option.get("tree", 1) * (2 + (1 + tau) * (D - 1 + leaf))
    rest = [2 * s * hops * adv, 2 * (s + c) / n, 4 * 128 * gates * s * s / n**2]
    if quantum:
        Q = q + (tau + 4) * s + c * (3 * tau + 26)
        key_only = 10 * (tau + 1) * Q**3 / n**2 + 10 * Q**2 * (7 + tau * (not em)) / n + injective + adv * 4 / 3
        if option.get("by_iv"):
            rest += [3 * s * sqrt((q + s) / n)]
        else:
            rest += [6 * s * sqrt((D + leaf) * adv + 3 * sqrt(q) / n + q / n**2)]
        rest += [2 * s * (q + 3 * c) ** 2 / n**2, c * 3 * s * (sqrt((s + q) / n2) + sqrt((s + q) / n3))]
        rest += [16 * gates * (c + 1.5 * sqrt(q + gates * s)) / n, 3 * s * sqrt(128 * gates * q) / n]
        if option.get("repaired"):  # items I1 and I4
            key_only *= mpf("2.01") * (128 + 2)
            rest += [20 * (q + s + 3) ** 3 / n**2, 20 * s * (q + 2) ** 2 / n3, c * 4 / n]
    else:
        key_only = ((q + 4 * c) ** 2 + (q + c + c * (tau + 1) * s) ** 2) / n**2 + 7 * (q + 8 * c) / n + adv * 4 / 3
        key_only += (q + c) * injective if em else tau * (q + c + c * s) / n
        rest += [(4 * s * q + (2 * tau + 3) * s * s + q * q) / n**2, 2 * 128 * s * q / n**2]
        rest += [c * 2 * s * (s + q) * (1 / n2 + 1 / n3)]
        if option.get("repaired"):  # six key tests for each query, and no term for the hidden labels
            key_only += 6 * price(q, False, n) * 4 / 3
        else:
            rest += [2 * (8 * (q + c * gates) + 4 * c) / n]
    return 2 * key_only / (1 - mpf(3) / 4) + sum(rest)


STANDARD = {"FAEST-128s": (11, 7), "FAEST-128f": (17, 8), "FAEST-EM-128s": (11, 7, True), "FAEST-EM-128f": (17, 8, True)}
VARIANTS = [{"charged": True}, {"by_iv": True}] + [
    {"repaired": True, "by_iv": True, **more} for more in ({}, {"tree": False}, {"prf": False})
]


def faest(m):
    check(m.SETS == STANDARD)
    for tau, grind in [(16, 0), *product(range(8, 27), range(1, 24))]:
        L, D = seeds(tau, grind)
        check(m.leaves(tau, grind) == L and [m.path(tau, grind, em) for em in (False, True)] == [D + 1, D])
    check([m.per_signature(*p) for p in STANDARD.values()] == [390, 474, 366, 438])  # 2 (3 + (tau + 1) path)
    for ours, p in zip(STANDARD.values(), [p for p in SETS if p.lam == 128]):
        fields = lambda p: (p.lam, p.ell, p.tau, p.grind, p.n_mult, p.em, p.W)
        check(fields(m.param_set(*ours[:2], p.em)) == fields(p))
        for quantum, (s, q) in product((False, True), [(2.0**20, 2.0**40), (2.0**41, 2.0**30)]):
            for args in [{}, {"hiding": "PRP"}, {"messages": "secret", "test_cost": 9}, {"hiding": "A2*"}][: 4 - quantum]:
                hiding, messages = args.get("hiding", "A2"), args.get("messages", "repeated")
                theirs = rom.bound(p, mpf(q), mpf(s), "A0", hiding)
                if quantum:
                    theirs = qrom.bound(p, mpf(q), mpf(s), messages, prp=hiding == "PRP", test_cost=args.get("test_cost", 1))
                same(m.note_000006(*ours, **args)(s, quantum)(q), theirs, 1e-30)
        points = (2.0**6, 3, 5), (2.0**12, 2, 300), (2.0**9, 50, 2), (2.0**-80, 3, 5), (2.0**128, 2.0**20, 2.0**40)
        for option, quantum, (n, s, q) in product([{}, {"repaired": True}, *VARIANTS], (False, True), points):
            with patch.object(m, "N", n):
                same(m.faest(*ours, **option)(s, quantum)(q), specification(*ours[:2], p.em, s, q, quantum, mpf(n), **option))


# ---- Appendix G ----


def partitions(items):
    if not items:
        yield []
        return
    for rest in partitions(items[1:]):
        yield [[items[0]], *rest]
        for i in range(len(rest)):
            yield [*rest[:i], [items[0], *rest[i]], *rest[i + 1 :]]


@cache
def split(sigs, h, kept, k, a, cap, top):
    """The sums over few-time keys of E[c(min(n, cap))^j], and E[B], with c(n) = n^k / 2^(ka + h)."""
    c, chance = lambda n: F(n**k, 2 ** (k * a + h)), law(sigs, F(1, 2**kept), cap + 80)
    over = 1 - sum(chance[: cap + 1])
    cumulants = [sum(w * c(n) ** j for n, w in enumerate(chance[: cap + 1])) + over * c(cap) ** j for j in range(1, top + 1)]
    excess = sum(w * (c(n) - c(cap)) for n, w in enumerate(chance) if n > cap)
    return [x * 2**kept for x in cumulants], excess * 2**kept


def few_time(m):
    pors = lambda k, t: tuple(map(frozenset, combinations(range(t), k)))
    for (k, covers, count), digests in (m.fors(2, 2), fors(2, 2)), (m.fors(3, 1), fors(3, 1)), (m.pors(2, 6), pors(2, 6)):
        check(k == len(digests[0]) and count == len(digests))
        check([covers(n) for n in range(3)] == [max(opened(digests, n)) for n in range(3)])
    check(m.pors(3, 9)[1](3) == comb(9, 3))  # three signatures can open all nine
    m.parameters()
    check([(s[1], s[2] - s[3], *s[5:]) for s in m.SCHEMES] == [  # limit, pruning, randomizer, search
        (2**40, 0, 128, False), (2**31, 13, 128, True), (2**64, 0, 128, False),
        (2**40, 0, 256, True), (2**20, 0, 128, False), (2**20, 0, 256, True),
    ])  # fmt: skip
    check([(s[2], *s[4][::2]) for s in m.SCHEMES[1:3]] == [(45, 10, 2**130), (63, 14, 2**168)])  # FIPS 205, Table 2


def moments(m):
    kappa = [None, F(2), F(3, 7), F(5), F(1, 11), F(13)]
    check(m.from_cumulants(kappa) == [sum(prod(kappa[len(b)] for b in x) for x in partitions([*range(p)])) for p in range(6)])
    for x in F(1, 3), F(7, 3**200), F(10**9, 7):
        between(x, m.round_up(x), F(1, 2**126))
        check(m.round_up(x).numerator < 2**131)
        same(m.lg(x), log(mpf(x.numerator) / x.denominator, 2))
    exact = fractions(3, 2, 1, 2, 1)
    check(all(mean([c**p for c in exact]) <= x for p, x in enumerate(m.moments(3, 2, 1, m.fors(2, 1), 4))))
    with patch.object(m, "from_cumulants", lambda kappa: kappa[1:]):
        check(m.moments(9, 5, 3, m.fors(3, 2), 4) == split(9, 5, 3, 3, 2, 9, 4)[0])
        # signatures, height, kept, k, a, cap, more, and how far above the exact values the bounds may be
        for *scheme, cap, more, slack, slack_b in (
            (2**10, 17, 16, 2, 3, 1, 1, F(1, 10**4), F(1, 50)),
            (2**10, 11, 10, 2, 3, 9, 2, F(1, 100), F(1, 4)),
            (2**10, 11, 10, 2, 3, 2, 30, F(2, 5), F(1, 30)),
            (1025, 17, 16, 6, 3, 0, 0, 0, F(1, 3)),  # the second term of the tail is half of the first
        ):
            kappa, excess = m.capped(*scheme[:3], m.fors(*scheme[3:]), cap, 3, more)
            for low, x in zip(split(*scheme, cap, 3)[0], kappa, strict=True):
                between(low, x, slack)
            between(split(*scheme, cap, 3)[1], excess, slack_b)
    check(fails(m.capped, 1026, 17, 16, m.fors(6, 3), 0, 3, 0))  # the terms fall too slowly to be summed so


def jensen(moment, keys, floor):
    return min((floor**p + keys * x) ** (mpf(1) / p) for p, x in enumerate(moment) if p)


@cache
def most_used(sigs, h, kept, k, a, keys):
    """The mean covered fraction of the most used few-time key, for independent counts."""
    below = accumulate(law(sigs, TWO**-kept, 70))
    f = lambda n: (1 - (1 - TWO**-a) ** n) ** k
    return sum((1 - x ** (keys * 2**kept)) * (f(n + 1) - f(n)) for n, x in enumerate(below)) / 2**h


def unluckiest(m):
    tiny = F(1, 2**130)
    moment, other = [F(1), tiny, 3 * tiny**2, 50 * tiny**3, 10**6 * tiny**4], [F(1), tiny / 2, tiny**2]
    for keys, floor in product((1, 9, 10**7), (F(0), tiny, 5 * tiny)):
        same(2 ** m.log_epsilon(moment, keys, floor), jensen(moment, keys, floor))
        low = min(jensen(moment, keys, floor), jensen(other, keys, floor) + keys * tiny / 100)
        same(m.best([(moment, 0), (other, tiny / 100)], keys, floor), low)
    same(2 ** m.log_epsilon(moment, 9), jensen(moment, 9, F(1, 2**127)))
    one = Counter(fractions(3, 2, 1, 2, 1))
    check(2 ** m.at_least(3, 2, 1, 2, 1, 2) <= sum(max(x, y) * one[x] * one[y] for x in one for y in one) / 8**6)
    for keys in 1, 2**3, 2**14, 2**40:
        between(2 ** m.at_least(2**10, 23, 22, 4, 5, keys), most_used(2**10, 23, 22, 4, 5, keys), 1e-3)
    between(2 ** m.at_least(2**20, 20, 20, 12, 13, 2**27), most_used(2**20, 20, 20, 12, 13, 2**27), 0.05)


@cache
def reaches_one(sigma, eps, wallets=0, kappa=0):
    guess, equal = wallets / TWO**kappa, wallets**2 / TWO ** (kappa + 1)
    classical = lambda q: q * (sigma + eps + guess) + equal
    quantum = lambda q: 4 * q * q * (sqrt(sigma) + TWO**-64 + sqrt(eps) + sqrt(guess)) ** 2 + equal
    return [threshold(f, 1) for f in (classical, quantum)]


CAPS, POWERS = range(4, 40), 40  # the script's ranges, on which only the tightness of the bound depends


def theorem(m):
    for sigma, eps, wallets, kappa in (0, 2.0**-127, 0, 0), (2.0**-125, 2.0**-126, 2.0**62, 126):
        more = (wallets / 2**kappa, wallets**2 / 2 ** (kappa + 1)) * (wallets > 0)
        for x, y in zip(m.levels(sigma, eps, *more), reaches_one(sigma, eps, wallets, kappa), strict=True):
            same(x, y)
    for wallets, kappa in (2.0**27, 150), (2.0**64, 128), (2.0**64.4, 128):
        reads(m.from_phrases(2.0**-128, 2.0**-127, wallets, kappa), [reaches_one(2.0**-128, 2.0**-127, wallets, kappa)])
    check(signature(m.capped).parameters["top"].default == POWERS)

    # The assembly of the tables, with a made-up bound on the largest covered fraction.
    def most(splits, keys, floor):
        (moment, excess), *rest = splits
        check(moment[3:] in [s[1:5] for s in m.SCHEMES] and rest == [(*moment[3:], cap) for cap in CAPS])
        seen.append(moment[3:])
        return float(floor + excess) + keys * 2.0**-155

    low = lambda *args: args[:5] == (2**20, 20, 20, 12, 13) and -log2(args[5]) - 1
    made_up = dict(moments=lambda *x: (1, F(1, 8), F(1, 4), *x), capped=lambda *x: x, best=most, at_least=low)
    made_up["from_phrases"] = lambda sigma, eps, wallets, kappa: f" {log2(sigma + eps):.3f} {wallets} {kappa}"
    powers, tables, seen = (0, 27, 32, 40), [[], [], []], []
    for _, sigs, *_, rho, searches in m.SCHEMES:
        sigma, eps = searches * TWO**-rho, [TWO**-127 + TWO ** (u - 155) for u in powers]
        tables[0] += [[log2(sigs), -3] + [x for e in eps for x in reaches_one(sigma, e)]]
        tables[1] += [[log2(sigs), -3] + [u - 155 for u in powers]]
        tables[2] += [[x for kappa in (256, 128) for x in (log(sigma + eps[1], 2), 2**27, kappa)]]
    with patch.multiple(m, **made_up):
        reads(printed(m.theorem), [[], [], powers, *tables[0], [], powers, *tables[1], [-u - 1 for u in powers], [], *tables[2]])
    check(seen == [s[1:5] for s in m.SCHEMES for _ in range(8)])


@cache
def nearby_roots():
    """The law of the number of roots with one of 32 digits lowered and another raised."""
    ends = Counter({(0, 0): F(1)})
    for _ in range(32):
        ends, old = Counter(), ends
        for ((low, high), w), d in product(old.items(), range(16)):
            ends[low + (d == 0), high + (d == 15)] += w / 16
    count = Counter()
    for (low, high), w in ends.items():
        digits = [0] * low + [15] * high + [7] * (32 - low - high)
        count[sum(digits[i] > 0 and digits[j] < 15 for i, j in product(range(32), repeat=2) if i != j)] += w
    return count


@cache
def success(q):
    """A root is found at the rate r, and in the time u that is left the signer's link (chance u) or another
    preimage (rate 1). The integral over u is in closed form."""
    miss = lambda r, s: r * exp(-r * q) * ((exp(s * q) - 1) * (1 / s + 1 / s**2) - q * exp(s * q) / s)
    return sum(w * (1 - exp(-r * q) - miss(r, mpf(r - 1))) for r, w in nearby_roots().items())


@cache
def calls(f, *args):
    count = []
    with patch.object(shrincs, "sha256", lambda data: count.append(len(data)) or bytes(32)):
        f(bytes(16), 0, *args)
    return len(count)


def generic(m):
    for args, q in ((), TWO**-5), ((2.0**-10,), TWO**-10), ((0.25, 20000), TWO**-2):
        with redirect_stdout(io.StringIO()) as out:
            near, ratio, grover = m.generic_search(*args)
        roots = sum(r * w for r, w in nearby_roots().items())
        same(near, roots)
        same(ratio, success(q) / (q * N / TWO**127), 1e-4)
        for x, preimages in zip(grover, (1, 2, 3), strict=True):
            same(x, log(pi / 4 * sqrt(N / preimages), 2))
        reads(out.getvalue(), [[128 - log2(roots)], [128 + log(q, 2), ratio, 127], []])
    # Each signature uses a new few-time key, and in the end every tree of one-time keys, counted on the signer.
    forest, tree = 10 * calls(shrincs.fors_node, 13, bytes(16), 0, 0, 0), calls(shrincs.xmss_node, 9, bytes(16), 0, 0)
    total = 2**27 * (2**40 * forest + (1 + 2**9 + 2**18 + 2**27 + 2**36) * tree)
    with redirect_stdout(io.StringIO()) as out:
        found, limit = m.signers_calls()
    check(found == total)
    same(22 * (TWO**limit) ** 1.5, N)
    reads(out.getvalue(), [[log2(total)], [limit]])


# ---- Appendix K ----


@cache
def fullest(balls, bins, throws=1):
    """The mean of the largest number of balls in one bin, over one throw or two."""
    most = Counter(max(Counter(w).values()) for w in product(range(bins), repeat=balls))
    return sum(F(max(x) * prod(most[j] for j in x), bins ** (balls * throws)) for x in product(most, repeat=throws))


@cache
def salt_bound(wallets, bits):
    """The sum over d of the union bound on the chance that some salt has d wallets or more."""
    if wallets > 2**14:
        tail = lambda d: gammainc(d, 0, mpf(wallets) / 2**bits, regularized=True)  # Poisson
        middle = wallets >> bits
        return middle + sum(min(1, 2**bits * tail(d)) for d in range(middle + 1, 2 * middle + 300))
    ways = [1]
    for d in range(wallets, 0, -1):  # ways to put d wallets on one salt, from d = wallets down
        ways.append(ways[-1] * d * (2**bits - 1) // (wallets - d + 1))
    whole = 2 ** (bits * wallets)
    return F(sum(min(whole, x << bits) for x in accumulate(ways[:-1])), whole)


def multiplicity(values, n):
    """The same for j equal inputs or j equal outputs among so many of each."""
    return sum(min(1, 2 * n * binomial(values, j) / n**j) for j in range(1, int(min(values, 99)) + 1))


def salts(m):
    for wallets, bits in (1, 20), (2**10, 20), (1, 1), (6, 2), (5, 3), (2**14, 2):
        with patch.object(m, "SALT_BITS", bits):
            same(m.mean_fullest_salt.__wrapped__(wallets), salt_bound(wallets, bits), 1e-8)
    check(all(fullest(w, 2**b) <= salt_bound(w, b) for w, b in ((1, 1), (6, 2), (5, 3))))
    for wallets in 1, 2**10, 2**20, 2**30:
        d, most = m.fullest_salt(wallets), lambda d: gammainc(d + 1, mpf(wallets) / 2**20, regularized=True) ** 2**20
        check(most(d - 1) < 0.5 <= most(d))
    for q, W in (2.0**30, 2**20), (5.0, 3):
        same(m.eps_X(q, W), (1.001 * q * salt_bound(W, 20) + 4 * W**2) / K, 1e-5)
        same(m.eps_X_many_keys(q, W), (1.001 * q * W + 4 * W**2) / K)
    for (q, A), (em, c) in product([(2.0**120, 2.0**121), (2.0**64, 2.0**63)], [(False, 1.04), (True, 1.27)]):
        same(m.eps_f(q, A, em), (c * q * multiplicity(2 * A, N) + 2 * A) / K)
    with patch.object(m, "K", 100):  # the lemma's conditions
        check(fails(m.eps_X, 98, 3) and not fails(m.eps_X, 97, 3))
    check([fails(m.eps_f, q, A, False) for q, A in ((2**122 + 1, 1), (1, 2**122 + 1), (2**122, 2**122))] == [1, 1, 0])


def gamma(p, qs):
    """The factor of note 000006's Lemma 4.6 for passing from distinct blocks to independent ones."""
    return exp(qs * ((2 + p.b_hi) ** 2 + p.tau * (p.D - 1) * 4 + p.tau * (4 + p.b_stream) ** 2) / N)


def classical_k(p, W, qs, A, q, eps_X, eps_f, all_terms=False):
    """The bound of Appendix K on forging, or on linking A addresses, against q classical queries. Without
    all_terms, small terms are dropped and those for soundness rounded up, as in the script."""
    c, n1, n2 = int(all_terms), TWO ** (8 * 128 + 64), TWO ** (3 * 128 + 64)
    calls = q + qs * (p.L * (8 + p.b_stream) + 2) + 2**30 * W  # the script's count
    q0 = q20 = qH = q + qs + 1
    q1, q2 = q + (p.tau + 1) * (qs + 1), q + 1
    hyb = p.n_h * ((mpf(2.0001) * calls + 2**30) / N + c * TWO**-339)
    bad = qs * (q + qs) * (TWO**-p.ell + 1 / n1 + 1 / n2) + 128 * p.n_mult * qs**2 / TWO**257 + 1 / N
    eps = hyb + 4 * eps_X(calls + q + 6 * (q + 312 * (qs + 1)), W) + (q + qs + c) ** 2 / TWO**257
    eps += c * (bad + qH**2 / TWO**513)
    if A:
        named = (q + qs) * A / TWO**256 + A**2 / TWO**257
        return gamma(p, qs) - 1 + gamma(p, qs) * eps + eps_f(calls, A, p.em) + c * named
    planted = calls + 4 * q  # the reduction for soundness makes the four calls of a planted answer itself
    ss = mpf(1.01) * (2 * planted**2 / TWO**257 + p.L / N) if p.em else p.tau * q0 / TWO**129
    if all_terms:
        ss += (7 * q2 + q2 * (1 + TWO**-38) + q2 * TWO ** (-3 * p.grind - 2)) / N + (q1**2 / 2 + q1 * q2) / N**2
        ss += (q20**2 / 2 + q20 * q2) / N**2 + (1.5 * q2**2 + qs * q2) * (1 / n1 + 1 / n2)
    else:
        ss += mpf(8.001) * q / N + 3 * q1**2 / N**2
    return gamma(p, qs) * (eps + 12 * ss + 16 * eps_X(calls, W) + 16 * eps_f(calls, qH, p.em))


def classical(m):
    for k, hi in (0.5, 128.0), (77.25, 128.0), (77.25, 70.0), (127.5, None), (200, None):
        same(m.bits(lambda q: q / 2**k, *[hi] * bool(hi)), min(k, hi or 128))
    check(m.bits(lambda q: 1) == 0)
    eps_X, eps_f = lambda q, W: (3 * q + W * W) / K, lambda q, A, em: (5 * q + (7 + em) * A) / K  # made up
    with mp.workprec(1400), patch.multiple(m, exp=exp, eps_f=eps_f):
        for p, A, (q, W, qs) in product(OURS[1::2], (None, mpf(9)), [(3, 5, 7), (2**100, 2**20, 2**64), (11, 1, 2**110)]):
            q, W, qs = map(mpf, (q, W, qs))
            ours = classical_k(p, W, qs, A, q, eps_X, eps_f)
            same(m.classical(q, W, p.em, A, qs, eps_X), ours, TWO**-1300)
            if qs <= 2**64:  # what the script drops or rounds
                check(classical_k(p, W, qs, A or TWO**40 * bool(A), q, eps_X, eps_f, True) <= ours + TWO**-90)
        check(fails(m.classical, 1, 1, False, None, TWO**114, eps_X))  # gamma - 1 is no longer below qs / 2^114
    default = signature(m.classical).parameters
    check((default["outputs"].default, default["qs"].default, default["eps_X"].default) == (None, 2**64, m.eps_X))


def tree(p, q, c, qs, one_key):
    """Theorem A.14 of note 000006 with K = 128 and m = 3, and Theorem A.18, or their values from one key."""
    if one_key:
        guess = gamma(p, qs) * ((p.D + 2) * (16 * q * q + 2 * c) / N + TWO**-p.ell)
        return p.tau * qs * (16 * q * q + 2 * c + 2 * qs * p.B) / N, 0, 0, guess
    theta, m = 128 * qs * p.B / N, 3
    eps0 = (32 * m * q * q + 4 * m * c) / N + mpf("2.02") * theta * (c + qs * p.B) / N
    eps0 += 2 * qs * p.B * theta**m / factorial(m + 1) + qs * p.B**2 / N / N
    return eps0, 3 * qs * p.B * sqrt(128 * q / N / N), TWO ** (256 + 128) / factorial(129), 2 ** (14 if p.em else 20) / N


@cache
def levels_k(p, W, qs, A, q, d, m, one_key=False, rep=1, hybrids=False):
    """The bounds of Appendix K against q quantum queries, with d(W) wallets on a salt and multiplicity m(2A).
    As in the script, the chance that a signer runs out of counters is left out."""
    M, n1, n2 = 1 + (qs > 2**40), TWO ** (8 * 128 + 64), TWO ** (3 * 128 + 64)
    c = (qs + 1) * (p.W + 4 * M * p.n_mult + 4) + 4 * A + 2**27 * W  # the script's count
    P = lambda x: (16 * x * x + 2 * c) / K
    part_a = lambda x, W: (d(W) + 1) * P(x) + W / TWO**63
    part_b = lambda x, A: 2 * m(2 * A) * P(x) + A / TWO**127 + A**2 / TWO**252
    part_c = lambda x, u: 36 * sqrt(u**3 * P(x + u) / N) + 514 * P(x + u)
    eps_X = lambda x: W * (2 * P(x) + TWO**-63) if hybrids else part_a(x, W)
    eps_f = lambda x: A * part_b(x, 1) if hybrids else part_b(x, A)
    eps0, R, delta_K, guess = tree(p, q, c, qs, one_key)
    r2 = 2 * qs * (sqrt((q + qs) * guess / N) + sqrt((q + qs) / n1) + sqrt((q + 2**32 * qs) / n2))
    r5 = 2 * qs * sqrt(98 * (q + 2 * p.n_mult * qs) / N / N) + TWO**-64
    delta_M = binomial(qs, M + 1) * (98 / N) ** M + 1 / N
    sim = 10 * (q + qs + 1) ** 3 / N**2 + 10 * (q + qs + A + 1) ** 3 / TWO**512 + (8 * rep * q * q + qs) / N
    sim += delta_M + 2 * r2 + 2 * r5 + p.n_h * (eps0 + R + delta_K) + gamma(p, qs) - 1
    zk = sim + W / TWO**123 + eps_X(q + 4 * M * q) + eps_X(q) + W / TWO**129
    Q1 = q + (p.tau + 1) * (qs + 1) + q + qs + 1
    Q, eps1, eps_zk = Q1 + 3 * (q + 1), mpf(17) / 96 / TWO ** (128 + 3 * p.grind), (1 + TWO**-38) / N
    fs = Q1 * sqrt(20 * Q / N**2) + (q + 1) * (sqrt(10 * (eps1 + 2 * Q / n1)) + sqrt(10 * (eps_zk + 2 * Q / n2)) + sqrt(70 / N))
    amb = lambda x: qrom.a3_proven(p, x, c) if p.em else 2 * p.tau / N * (sqrt(q + qs + 1) + sqrt(q * (q + 1))) ** 2
    ss = lambda x: fs**2 + amb(x) + 16 * qs * (q + 1) ** 2 * (1 / n1 + 1 / n2)
    many = K / (K / 3) ** 2  # more than 4K/3 valid pairs, by Chebyshev's inequality
    named = 8 * (q + qs) ** 2 * A / TWO**256 + A**2 / TWO**257
    return {
        "viewers": zk + 12 * ss(q) + 16 * eps_X(q) + 16 * eps_f(q) + many,
        "unlinkable": zk + eps_f(q) + named + many,
        # The reduction for soundness makes all four calls of a planted answer itself, and undoes them.
        "payers": zk + 12 * ss(q + 8 * q) + 16 * eps_X(q) + 16 * part_c(q + 4 * q, 2 * q) + many,
        "search": zk + 12 * ss(q + 8 * q) + 16 * eps_X(q) + 16 * 2 * P(q + 4 * q) + many,
        "isolation": sim + 258 * (12 * ss(q) + 16 * eps_X(q + 2 * q) + 16 * eps_f(q + 2 * q)) + many,
        "hiding": sim + 4 * sqrt((q + 1) * eps_X(q + 2 * q)) + eps_f(q) + named + many,
    }


OURS = [ParamSet(p.name, 128, 2560 - 320 * p.em, p.tau, p.grind, p.t_open, 312) for p in SETS if p.lam == 128]


TOYS = ParamSet("", 128, 200, 11, 7, 90, 300), ParamSet("EM", 128, 200, 17, 8, 90, 300)  # 2^-200 shows, 2^-2560 does not
d, most = lambda W: W + 7, lambda n: n + 3  # made-up values for d and m


def quantum(m):
    check([vars(p) for p in m.OURS] == [vars(p) for p in OURS])
    same(m.fullest(2**10), salt_bound(2**10, 20), 1e-8)
    for values, n in (1, 4), (5, 4), (4, 9), (40, 30), (3, 2**12), (2**41, N), (2**120, N):
        with patch.object(m, "N", mpf(n)):
            between(multiplicity(values, mpf(n)), m.repeats.__wrapped__(mpf(values)), 1e-8)
    check(all(fullest(v, n, 2) <= multiplicity(v, mpf(n)) for v, n in ((1, 4), (5, 4), (4, 9))))
    reads(printed(m.row, "", [TWO**-30], "__mul__"), [[30]])
    with mp.workprec(1400), patch.multiple(m, fullest=d, repeats=most):
        for p, one_key in product(TOYS, (False, True)):
            q, qs, W, near = mpf(11), mpf(5), TWO**21 + 3, TWO**-1300
            same(m.theorem_7_2(p, q, qs, one_key), qrom.theorem(p, q, qs, "distinct", prp=one_key), near)
            for x, y in zip(m.tree(p, q, mpf(7), qs, one_key), tree(p, q, mpf(7), qs, one_key), strict=True):
                same(x, y, near)
            for qs, (kind, rest) in product((qs, TWO**41), [(m.Game, ()), (m.Game, (13,)), (m.Hybrids, ())]):
                game = kind(p, W, qs, mpf(7), *(one_key, *rest) * (one_key or rest > ()))
                for name, y in levels_k(p, W, qs, mpf(7), q, d, most, one_key, *rest, hybrids=kind is m.Hybrids).items():
                    same(game.payers(q, False) if name == "search" else getattr(game, name)(q), y, near)


# ---- Appendix E ----


def stack(*items):
    """The length of a serialized witness."""
    size = lambda n: bytes([n]) if n < 253 else b"\xfd" + n.to_bytes(2, "little")
    return len(size(len(items)) + b"".join(size(len(x)) + x for x in items))


def pushed(key):
    return (b"" if key + 1 < 76 else b"\x4c") + bytes([key + 1]) + bytes(1 + key)


def spend(parts, k=1, n=1, depth=1):
    key, signature = map(sum, zip(*parts))
    script = (pushed(key) + b"\xac") * n + bytes([0x50 + k, 0x9C]) * (n > 1)
    return stack(*[bytes(signature)] * k, *[b""] * (n - k), script, bytes(1 + 32 * depth))


def compressions(depth, context=0):
    """A signature's size, and the blocks that its verifier hashes after the public seed's (Appendix G, item 1)."""
    blocks = lambda size: ceil((size + 1 + 8) / 64)
    message = 16 * 3 + 2 + context + 16 + 32
    if depth is None:
        steps = max(480 - s + 45 - sum(int(x, 16) for x in f"{480 - s:x}") for s in range(481))
        count = 10 * 14 + blocks(22 + 160) + 5 * (steps + blocks(22 + 35 * 16) + 9)
        return 5777, count + blocks(message) + blocks(64 + 4)
    count = 32 * 15 - 240 + blocks(10 + 32 + 8 + 2) + blocks(22 + 32 * 16) + depth
    return 1 + 16 + ceil(min(depth, 64) / 8) + 2 + 32 * 16 + 16 * depth, count + blocks(message + 9) + blocks(64 + 9)


def charges(files, r=7.4, block=4_000_000, today=80_000, yardstick=127, charge=50, allowance=50):
    """The numbers on each line of budget.py's output, given the two files of timings."""
    p521, k1, modes = (66, 132), (32, 64), [(48, 548), (48, 5777)]
    work = {548: compressions(1)[1], 5777: compressions(None)[1]}
    time = lambda parts: sum(r if x == p521 else 1 if x == k1 else work[x[1]] / yardstick for x in parts)
    fee = lambda parts: sum(round(charge * r) if x == p521 else charge if x == k1 else ceil(x[1] / 5) for x in parts)
    types = [[p521], [p521, k1]] + [[mode, *rest] for mode in modes for rest in ([], [p521], [p521, k1])]
    policies = (1, 1), (2, 3), (3, 3), (3, 5)
    rows = [[r, today], []] + [[time(t), time(t) * 230 / (164 + spend(t)), fee(t)] for t in types] + [[]]
    for size, count in map(compressions, (1, 255, None)):
        rows += [[size, count, count / yardstick, count / size, charge * count / yardstick / size]]
    # A fifth of the size covers charge * (count + 1) / yardstick, where the 1 is the seed's block.
    shapes = [compressions(depth, 255) for depth in [*range(1, 256), None]]
    rows += [[next(y for y in range(999) if all(size * y >= 5 * charge * (count + 1) for size, count in shapes))]]
    for discount in 0, 0.75:
        rows += [[]]
        for _, size in modes:  # type, key, length, one sighash, length, signature; two blocks for the key and list
            weight = stack(bytes(1 + 48 + 1 + 32 + 2 + size)) - 1 - discount * size
            rows += [[weight, block // weight, block // weight * (work[size] + 2) / yardstick / today]]
    for k, n in policies:
        rows += [[k, n, max(0, k * fee(types[3]) - (164 + spend(types[3], k, n) - 0.75 * k * 548))]]
    for extra in allowance, 164:
        rows += [[], [x for policy in policies for x in policy]]
        for t in types:
            most = lambda each: (each - fee([x for x in t if x != p521])) / charge if p521 in t else "any"
            have = [(extra + spend(t, k, n), k) for k, n in policies]
            signer = spend(t, 12, 12) - spend(t, 11, 11)
            rows += [[x for b, k in have for x in (b, max(0, k * fee(t) - b), most(b / k))] + [signer, most(signer)]]
    rows += [[164 + spend([p521], depth=0)], []]
    by_size, by_time, items = round(charge * 132 / 64), fee([p521]), 1000 - 2  # the key and its copy are items too
    cached = items * block // (164 + stack(*[bytes(132)] * items, pushed(66) + b"\x7d\xad" * items, bytes(33)))
    cells = lambda *counts: [x for n in counts for x in (n, n * r / today)]
    rows += [[by_size, *cells(block // by_size, block // by_size)], cells(items, cached), cells(1000, block // by_size)]
    rows += [[by_time, *cells(block // by_time, block // by_time)], cells(1000, block // by_time)]
    # q tries make q^2 / 2 pairs
    rows += [[log2(2 / (digit_strings() / 2**256)) / 2], [log2(2 * 2**128 * 2**9) / 2], []]
    for t in types[2:]:
        paid = (stack(bytes(sum(x[1] for x in t))) - 1) / charge
        rows += [[time(t) / paid] + [paid - time([x for x in t if x != p521])] * (p521 in t)]
    rows += [[], [520, block * 3 // 7, 9], [5974, block * 3 // 7, 94], []]
    table = files["verify_time.out"].partition("fastest    median\n")[2].splitlines()
    taproot, full, half, short, batch, _, hash = (float(line.split()[-5]) for line in table)
    rows += [[x / taproot, 100 * (1 - x / full)] for x in (full, half, short, batch)]
    rows += [[100 * (1 - short / half)], [taproot / hash], [today, today * taproot / 10**6], []]
    words = files["taproot.out"].split()
    cycles = float(words[words.index("median") + 1]) * float(words[words.index("microseconds") - 1])
    return rows + [[cycles]]


@cache
def digit_strings():
    ways = Counter({0: 1})
    for _ in range(32):
        ways, old = Counter(), ways
        for (s, w), d in product(old.items(), range(16)):
            ways[s + d] += w
    return ways[240]


def budget(m):
    files = {Path(x).name: open(x).read() for x in ("../validation/verify_time.out", "../frontier/taproot.out")}
    reads(m.printed, charges(files))
    check(m.COMPRESSIONS == dict(map(compressions, (1, 255, None))) and m.LEAST <= m.YARDSTICK == 127)
    check(m.ways == digit_strings() and sum(m.sums) == 2**128 and m.SHAPES == [*range(1, 256), None])
    same(m.LEAST, 250 * (compressions(None, 255)[1] + 1) / 5777)
    for depth, context in product((1, 9, 64, 65, None), (0, 12, 13, 21, 22)):
        check(m.counted(depth, bytes(context)) == compressions(depth, context))
    check(shrincs.wots_tw_message_to_indexes(bytes([255] * 16))[0] == 15)  # counting leaves the verifier as it was
    check(max(map(compressions, range(1, 256)), key=lambda pair: pair[1] / pair[0]) == (548, 255))
    other = dict(BLOCK=80_000_000, TODAY=160_000, YARDSTICK=12.7, CHARGE=45, ALLOWANCE=20)
    files = {name: "\n" + re.sub(r"\.\d", ".3", text) for name, text in files.items()}  # other timings too
    with patch.object(Path, "read_text", lambda path: files[path.name]):
        m = load(m.__name__, m.text, lambda s: not isinstance(s, ast.Assert), {**m.fixed, **other}, ["9.96"])
    reads(m.printed, charges(files, 9.96, *other.values()))


CHECKS = {
    "bounds/bounds.py": [searching, covered, kudinov, faest],
    "bounds/many_keys.py": [few_time, moments, unluckiest, theorem, generic],
    "naest/variant.py": [salts, classical],
    "naest/quantum.py": [quantum],
    "validation/budget.py": [budget],
}
KEEP = {path: defines for path in CHECKS} | {"validation/budget.py": lambda s: True}  # its formulas are in its printing


def own_assertions(path):
    """The script's assertions about these formulas, less the survey of 240 parameter sets. The values bounds.py
    computes in its printing statements are compared with its saved output."""
    if path == "bounds/bounds.py":
        text = load(path, keep=lambda s: defines(s) or not re.search(r"searched|row\((?!.*secret\()", ast.unparse(s))).printed
        assert set(text.split("\n")) <= set(open("bounds.out").read().split("\n"))
    elif path == "bounds/many_keys.py":
        printed(load(path).exact_moments), printed(load(path).simulation)
    elif path == "naest/quantum.py":
        load(path, keep=lambda s: defines(s) or "theorem_7_2(" in ast.unparse(s))


# ---- The saved tables ----


def saved(path, first, count):
    lines = open("../" + path).read().split("\n")
    at = next(i for i, line in enumerate(lines) if line.startswith(first))
    return "\n".join(lines[at : at + count])


def table_j():
    level = lambda f, keys, s, quantum: threshold(lambda q: keys * f(s, q, quantum), 1) or 0
    row = lambda f: [level(f, *c, b) for c in ((1, 2**20), (1, 2**40), (2**27, 2**8)) for b in (False, True)]
    spec = lambda p, **option: row(lambda *a: specification(*p[:2], len(p) > 2, *a, all_terms=True, **option))
    kudinov = [row(lambda *a: section_6(1, keys, *a)) for keys in (0, 2**8)]
    reads(saved("bounds/bounds.out", "Stateless SHRINCS ", 3), [row(theorem_4_3), *kudinov], 0.01)
    reads(saved("bounds/bounds.out", "FAEST-128s", 4), [spec(p) for p in STANDARD.values()], 0.01)
    reads(saved("bounds/bounds.out", "With the rep", 5), [[]] + [spec(p, repaired=True) for p in STANDARD.values()], 0.01)
    reads(saved("bounds/bounds.out", "The simulated", 5), [spec((11, 7), **option) for option in VARIANTS], 0.01)
    below = [s for s in range(65) if specification(11, 7, False, 2**s, 1, True, all_terms=True, charged=True) < 1]
    reads(saved("bounds/bounds.out", "With those calls", 1), [[max(below)]])
    whole = [n * 2**45 * 10 * 2**13 for n in (2, 3)]  # each secret's leaf and one node above it, and its PRF call
    rows = [[log2(q), *(log(theorem_4_3(2**40, q, b), 2) for b in (False, True))] for q in whole]
    reads(saved("bounds/bounds.out", "The hashes that", 3), [[]] + rows)
    rows = [[level(lambda *a: section_6(*keys, *a), 1, 2**40, b) for b in (False, True)] for keys in ((1, 0), (0, 1), (1, 1))]
    reads(re.sub(", published.*", "", saved("bounds/bounds.out", "  stateless:", 3)), rows, 0.001)


def table_0006():
    """The rows of bounds.out and quantum.out that evaluate note 000006's theorems, with that note's parameter sets."""
    sets, first, big = [p for p in SETS if p.lam == 128], SETS[0], TWO**40

    def row(p, hiding="A2", messages="repeated", cost=1, more=0):
        classical = lambda q, s: rom.bound(p, q, s, "A0", hiding)
        quantum = lambda q, s: qrom.bound(p, q, s, messages, prp=hiding == "PRP", test_cost=cost) + more * q * q / N
        cases = product(((1, TWO**20), (1, big), (2**27, TWO**8)), (classical, quantum)[: 2 - (hiding == "A2*")])
        return [threshold(lambda q: keys * f(q, s), 1) for (keys, s), f in cases]

    three = ("PRP", "repeated"), ("A2", "repeated"), ("A2", "distinct")
    rows = [x for mode in (*three, ("A2*",)) for x in [[]] + [row(p, *mode) for p in sets]] + [[]]
    rows += [row(first, hiding, "deterministic") for hiding in ("PRP", "A2")]
    rows += [row(first, "A2", "secret", more=more) for more in (0, 8)] + [row(first, *mode, 2**10) for mode in three]
    last = lambda q: qrom.bound(first, q, big, "distinct", prp=False, test_cost=1)
    q = TWO ** threshold(last, 1)
    with patch.object(qrom, "a1_ideal", lambda *_: 0):
        share = 100 * (1 - last(q))
    rows += [[], [log((big + 1) * first.W, 2), 40], [log(rom.bound(first, big, big, "A0", "A2"), 2)], [share]]
    reads(saved("bounds/bounds.out", "The theorems of note 000006, from single", 36), rows)
    rows, cases = [], [*product((1, 2**32), (False, True))]
    for fixed in False, True:
        ours = lambda s, b: lambda q: specification(11, 7, False, s, q, b, all_terms=True, repaired=fixed)
        theirs = lambda s, b: lambda q: table_7.qrom(first, q, s, repaired=fixed) if b else table_7.rom(first, q, s)
        rows += [[threshold(f(*case), 1) for f in (ours, theirs) for case in cases]]
    reads(saved("bounds/bounds.out", "  as printed", 2), rows, 0.01)
    rows = [[threshold(lambda q: qrom.bound(p, q, big, "distinct", extended=x), 1) for p in sets] for x in (False, True)]
    reads(saved("naest/quantum.out", "  FAEST, Theorem 7.2", 2), rows)


def survey():
    """The least and greatest levels over the sets in which each repetition has its own irreducible polynomial."""
    irreducible = {}  # over GF(2), by degree: those of a degree that divides d are the factors of x^(2^d) - x
    for d in range(1, 17):
        irreducible[d] = (2**d - sum(e * n for e, n in irreducible.items() if d % e == 0)) // d
    degrees = lambda tau, grind: Counter(len(range(i, 128 - grind, tau)) for i in range(tau))
    sets = [p for p in product(range(8, 27), range(1, 24)) if all(n <= irreducible[d] for d, n in degrees(*p).items())]
    big, rows = TWO**40, []
    for em in False, True:
        theirs = {p: ParamSet("EM" * em, 128, 640 if em else 960, *p, 128, 312) for p in sets}
        printed = lambda p, q, b: specification(*p, em, big, q, b, all_terms=True)
        tight = lambda p, q, b: qrom.bound(theirs[p], q, big, "repeated") if b else rom.bound(theirs[p], q, big, "A0", "A2")
        for f in printed, tight:
            found = [[threshold(lambda q: f(p, q, b), 1) for p in sets] for b in (False, True)]
            rows += [[x for column in found for x in (min(column), max(column))]]
    reads(saved("bounds/bounds.out", f"  FAEST, {len(sets)} sets", 4), rows, 0.01)


def table_g():
    rows = [[], [], []]
    for sigs, h, kept, k, t, rho, searches in (
        (2**40, 45, 45, 10, 2**13, 128, 0), (2**31, 45, 32, 10, 2**13, 128, 1), (2**64, 63, 63, 14, 2**12, 128, 0),
        (2**40, 41, 41, 11, 81920, 256, 1), (2**20, 20, 20, 12, 2**13, 128, 0), (2**20, 24, 24, 10, 73728, 256, 1),
    ):  # fmt: skip
        c = [mpf(n**k) / t**k / 2**h if rho == 128 else mpf(comb(k * n, k)) / comb(t, k) / 2**h for n in range(120)]
        chance, splits = law(sigs, TWO**-kept, 119), []
        for cap in CAPS:
            capped = [(w, c[n]) for n, w in enumerate(chance[:cap])] + [(sum(chance[cap:]), c[cap])]
            kappa, moment = [2**kept * sum(w * x**j for w, x in capped) for j in range(POWERS + 1)], [1]
            for p in range(1, POWERS + 1):
                moment.append(sum(comb(p - 1, j - 1) * kappa[j] * moment[p - j] for j in range(1, p + 1)))
            splits.append((moment, 2**kept * sum(w * (c[n] - c[cap]) for n, w in enumerate(chance) if n > cap)))
        most = lambda keys, floor: min(jensen(moment, keys, floor) + keys * excess for moment, excess in splits)
        guess, keys = TWO**-rho, (1, 2**27, 2**32, 2**40)
        start = [log2(sigs), log(2**kept * sum(w * x for w, x in zip(chance, c)), 2)]
        eps = [guess + most(U, TWO**-127 - guess) for U in keys]
        rows[0] += [start + [x for e in eps for x in reaches_one(searches * guess, e)]]
        rows[1] += [start + [log(most(U, 0), 2) for U in keys]]
        rows[2] += [[x for kappa in (256, 128) for x in reaches_one(searches * guess, eps[1], 2**27, kappa)]]
    reads(saved("bounds/many_keys.out", "SHRINCS, ", 6), rows[0], 0.01)
    reads(saved("bounds/many_keys.out", "Upper bound", 9), [[], []] + rows[1], 0.01)
    lows = [log(most_used(2**20, 20, 20, 12, 13, U), 2) - 0.05 for U in keys]  # up to 0.1 below ours, never above
    reads(saved("bounds/many_keys.out", "Lower bound", 1), [lows], 0.05)
    reads(saved("bounds/many_keys.out", "Keys derived", 8), [[]] + rows[2], 0.01)


def table_k_classical():
    d, m = lambda W: salt_bound(int(W), 20), cache(lambda values: multiplicity(values, N))
    most = lambda W, n: gammainc(n + 1, mpf(W) / 2**20, regularized=True) ** 2**20
    median = lambda W: next(n for n in range(W >> 20, 2**11) if most(W, n) >= 0.5)
    eps_X = lambda q, W: (1.001 * q * d(W) + 4 * W**2) / K
    eps_f = lambda q, A, em: ((1.27 if em else 1.04) * q * m(2 * A) + 2 * A) / K
    at = lambda p, W, A=None, x=eps_X: lambda q: classical_k(p, mpf(W), TWO**64, A, q, x, eps_f, True)
    wallets, fast = [2**n for n in (0, 10, 20, 30)], OURS[1::2]
    rows = [[], []] + [[log(N / W, 2), log(K / median(W), 2), median(W)] for W in wallets] + [[], []]
    for W in wallets:  # search finds keys at the rates 2W / 2^128 and (5/4) d / 2^126
        bound = threshold(lambda q: eps_X(q, W) + q * d(W) / (N - q) if q < N else 1, 1)
        rows += [[log(N / 2 / W, 2), log(K / 1.25 / median(W), 2), bound, threshold(lambda q: eps_X(q, W), 1)]]
    four = lambda f, W: [f(at(p, W, A)) for A in (None, TWO**40) for p in fast]
    del wallets[1]
    rows += [[], []] + [four(lambda bound: threshold(bound, 1), W) for W in wallets] + [[]]
    rows += [four(lambda bound: log(bound(q), 2), W) for q in (mpf(1), TWO**76) for W in wallets] + [[]]
    rows += [[threshold(at(p, 2**20, x=lambda q, W: (1.001 * q * W + 4 * W**2) / K), 1) for p in fast]]
    rows += [[threshold(lambda q: 2**20 * at(p, 1)(q), 1) for p in fast]]
    reads(saved("naest/variant.out", "log2 of the work", len(rows) + 2), rows, 0.01)


def table_k():
    d, m = lambda W: salt_bound(int(W), 20), cache(lambda values: multiplicity(values, N))
    at = lambda name, W, qs, A, *args, **more: lambda p: lambda q: levels_k(p, W, qs, A, q, d, m, *args, **more)[name]
    row = lambda bound: [threshold(bound(p), 1) for p in OURS]
    both, big = ("viewers", "unlinkable"), TWO**40
    rows = [[], []] + [row(at(x, TWO**w, TWO**s, big)) for s in (40, 64) for x in both for w in (0, 20, 30)]
    rows += [[], []] + [[log(at("viewers", TWO**w, big, big)(p)(TWO**q), 2) for p in OURS] for q in (0, 35) for w in (0, 20, 30)]
    for hybrids in False, True:
        rows += [[], []] + [row(at(x, TWO**w, TWO**s, big, True, hybrids=hybrids)) for s in (20, 40) for x in both for w in (0, 30)]
    rows += [[], []] + [row(at(x, TWO**w, big, mpf(1))) for w in (0, 30) for x in ("payers", "search")]
    rows += [row(at(x, mpf(1), big, big)) for x in ("isolation", "hiding")] + [row(at("viewers", mpf(1), big, big, rep=big))]
    reads(saved("naest/quantum.out", "2^40 addresses", len(rows) + 4), rows, 0.01)


SHARED = """\
Taken from the scripts, with no source text to compare
  bounds.py: the coefficients of Kudinov's bounds, which that script tests only on the six figures of its Table 5
  bounds.py: the range of the survey; its counts of gates, 312 to 339, are taken as 312, which changes no entry
  many_keys.py: the ranges of caps and powers, on which only the tightness of the bound depends
  variant.py, quantum.py: the numbers of classical AES calls that the reductions make
The same on both sides
  note 000006's code: its theorems, its bound on almost-injectivity under quantum queries, and its counts for a signature
  the formula for Grover iterations, and for the table of many_keys.out the recursion from cumulants to moments
  figures quoted from elsewhere: 127 compressions, R = 7.4 and 22 s^(3/2)
Not computed again
  bounds.out: the side conditions and multiplication tables of the survey, and the two statements that the script asserts
  compare.out: the covered fraction at and past the signature limit
  many_keys.out, variant.out, quantum.out: samples with the bounds beside them, small games, test vectors, sizes and the time of key generation
"""

if __name__ == "__main__" and sys.argv[1:]:
    module = load(sys.argv[1], keep=KEEP[sys.argv[1]])
    for f in CHECKS[sys.argv[1]]:
        f(module)
    own_assertions(sys.argv[1])
elif __name__ == "__main__":
    print("Comparisons with each script's functions, all in agreement")
    for path, checks in CHECKS.items():
        module = load(path, keep=KEEP[path])
        for f in checks:
            compared.clear()
            f(module)
            print(f"  {path:24}{f.__name__:12}{len(compared):6}")
    print("Entries of the saved tables computed again, all in agreement")
    for f, title in (
        (table_j, "bounds.out, with every printed term"),
        (table_0006, "the rows for note 000006's theorems"),
        (survey, "the survey of FAEST's parameter sets"),
        (table_g, "many_keys.out"),
        (table_k_classical, "variant.out, with every printed term"),
        (table_k, "quantum.out"),
    ):
        compared.clear()
        with mp.workprec(200):
            f()
        print(f"  {title:38}{len(compared):4}")
    print(SHARED, end="")
