"""Terms, margins and toys of proofs/adaptive-quantum-gyre.md.

Run: python3 adaptive-quantum-gyre.py
The margins take the static quantum entries for Gyre from ../margins and change the terms that the adaptive theorem changes.
"""
import copy
import importlib
import itertools
import os
import random
import sys
from collections import defaultdict
from fractions import Fraction
from math import ceil, comb, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
mg = importlib.import_module("_margins")
add = lambda *t: mg.lsum(list(t))
K = 16 * log2(8380417)
up = lambda x: ceil(x * 10 - 1e-9) / 10  # bounds round up to a tenth
ROWS, CLAIMS = 2 ** 20, 16 ** 6


def chain(q, d, n, m, f, parts, entries, names, late=None):
    if late is None:
        late = log2(max(comb(m, f + 2) * ROWS, comb(m, f + 1) * CLAIMS)) - K
    rho = (add(q, n) - 512) / 2
    a = add(1 + (q + d) / 2 + add(late / 2, log2((parts + entries) * names + 2) / 2 + rho), n + log2(names + 1) / 2 + rho)
    return 2 * add(a, add(n + late, 1 + a + (n + late) / 2) / 2)


def terms(q, d, n, t, big, f, rs, adv):
    """All as base-2 logarithms. adv is the IND-CCA advantage, or None for 0. Identity keys are as many as link seeds."""
    m = min(big, t + f)
    nl = log2(big * (1 + 2 ** rs)) if rs is not None else log2(big)
    nct = nl + log2(2 * big - 1 if rs is not None else big - 1)
    np_, nt = n - 14, n
    kem = nct + adv if adv is not None else mg.NEG
    mu = -256 - log2(1 - 2.0 ** (n - 256))
    if 3 + d + q + mu >= 0:
        return None
    a = 1 + q + mu + add(0, kem) - log2(1 - 2.0 ** (3 + d + q + mu))
    a1 = 1 + n + mu + add(0, kem, 2 + d + a)
    e = 2 * add(1 + (d + a) / 2, a1 / 2)
    x0 = 1 + (d + q - 512) / 2 + add(1 + nl / 2, np_ / 2)
    x1 = 1 + (d + q - 256) / 2
    xs, xk = 2 + (d + a) / 2, log2(mg.weak(d)) + kem / 2
    draws = add(nct - 174.8, 2 * nct - 256, add(add(n, nl) + nl, 2 * nl) - 249, add(n + add(1 + nl, np_), 2 * nl, 1 + 2 * np_) - 512)
    late = chain(q, d, n, m, f, 1, 32, 2 * m * m + 2 + 2 ** nl, log2(2 * m * m + 2) + nl - 512)
    inner = add(add(n, nt) - 256, add(3 + d + q, 1 + n) - 512, late)
    ch = chain(q, d, n, m, f, 1, 2 * (m - f - 1) * (f + 1) + 32, 2 * m * m + 2)
    total = 2 * add(x0, add(kem, e, draws, 2 * add(xk, xs, x1, add(ch, inner) / 2)) / 2)
    return dict(total=total, x0=2 * x0, e=e, rest=add(draws, inner), late=late, chain=ch, nct=nct,
                search=add(e, 2 * add(x1, xs)), static=chain(q, d, n, m, f, 2, 2 * f * (f + 2) + 32, m * m + 2))


def static_total(q, d, n, t, big, f, rs, adv):
    """Theorem 5 of proofs/gyre-links.md with the online game at 0."""
    r = terms(q, d, n, t, big, f, rs, None)
    nl = log2(big * (1 + 2 ** rs)) if rs is not None else log2(big)
    x, x0 = 1 + (d + q - 256) / 2, 1 + (d + q + nl - 512) / 2
    e = add(r["nct"] + adv if adv is not None else mg.NEG, r["nct"] - 174.8, 2 * r["nct"] - 256, r["static"])
    return 2 * add(1 + x0, x, add(e, 2 * add(x, add(n - 256, r["static"]) / 2)) / 2)


def void(fn, d, *rest):
    lo, hi = d, 256.0
    while hi - lo > 0.01:
        q = (lo + hi) / 2
        r = fn(q, d, *rest)
        lo, hi = (q, hi) if r is not None and r < 0 else (lo, q)
    return lo


SIZES = [(3, 5, 1), (17, 25, 8), (67, 100, 33), (86, 128, 42), (127, 128, 63)]
print("Small terms, log2, at n = 2^80 classical calls, 2^80 tags, 2^66 processes, all advantages 0")
for q, d in ((96, 64), (128, 40), (128, 64)):
    print("Q = 2^%d, D = 2^%d, c_D^2 + 1 = 2^%.1f" % (q, d, log2(mg.weak(d) ** 2 + 1)))
    for t, big, f in SIZES:
        r = terms(q, d, 80, t, big, f, 15, None)
        print("  %d of %d: x0^2 %d, searches on 32 bytes %.1f, chain %d (static %d), late %d, rest %d, all %.1f (static %.1f)"
              % (t, big, ceil(r["x0"]), up(r["search"]), ceil(r["chain"]), ceil(r["static"]), ceil(r["late"]), ceil(r["rest"]), up(r["total"]),
                 up(static_total(q, d, 80, t, big, f, 15, None))))
print("control: the static chain at 2^96, 2^64 must read -161, -93, -67, -57:",
      [ceil(terms(96, 64, 80, *s, 15, None)["static"]) for s in SIZES[1:]])
print("\nWith the advantage priced by a search for the 32-byte message, 4 D Q / 2^256")
for t, big, f in SIZES[1:3]:
    for rs in (None, 15):
        for d in (40, 64):
            ad = lambda q, d_, *x: (terms(q, d_, *x, min(0, 2 + q + d_ - 256)) or {}).get("total")
            st = lambda q, d_, *x: static_total(q, d_, *x, min(0, 2 + q + d_ - 256)) if 3 + q + d_ < 256 else None
            x = (80, t, big, f, rs)
            print("  %d of %d, %s, D = 2^%d: links 2^%.1f; at Q = 2^128 adaptive %.1f, static %.1f; void from 2^%.1f, static 2^%.1f"
                  % (t, big, "one committee" if rs is None else "2^15 resharings", d, terms(128, d, *x, None)["nct"],
                     up(ad(128, d, *x)), up(st(128, d, *x)), void(ad, d, *x), void(st, d, *x)))
print("guess of the set, one committee:", [round(log2(mg.subsets(n, f)), 1) for _, n, f in SIZES[:3]])

FILES = [os.path.join(HERE, "..", "margins", "_data", n + ".json")
         for n in ("yardstick", "hidden", "rime-gyre", "short-keys", "aggregates-seeds", "explored")]
instances, designs = mg.load(FILES)
pricers = {name: mg.Pricer(instances, designs, m) for name, m in mg.models().items()}
entry = lambda i, t, n: copy.deepcopy(next(d for d in designs if d["id"] == i and d["setting"]["T"] == t and d["setting"]["N"] == n
                                           and d["model"] == "QROM" and not mg.is_strong(d)))


def adaptive(d, count="P"):
    kem = next(x for x in d["terms"] if x["instance"] == "mlkem-1024")
    kem["loss"] = {"hybrid": count}
    d["terms"].append(dict(kem, loss={"hybrid": count, "weak": "2*log2(weak(D))"}, root=True))
    d["let"]["A"] = d["let"]["A"].replace("2*f*(f + 2) + 34", "2*(m - f - 1)*(f + 1) + 33").replace("m*m", "2*m*m")
    d["let"]["NL"] = "log2(N*(1 + 2**Rs))"
    d["let"]["P"] = "log2(N*(1 + 2**Rs)*(2*N - 1))"
    d["hash"] = [dict(d["hash"][0], log2=d["hash"][0]["log2"].replace("1 + 2*", "2*", 1)), d["hash"][2],
                 {"log2": "5 + D + Qh - 256", "root": True, "short": "search on link secrets"},
                 {"log2": "3 + D + Qh - 256", "short": "search on link secrets"},
                 {"log2": "2*log2(2*(2*2**((D + Qh)/2)*sqrt(33) + 2**Hn)*sqrt(2*m*m + 4 + N*(1 + 2**Rs))*rho)", "short": "late names"}]
    d["stat"] += [{"log2": "Hn + NL - 249"}, {"log2": "Hn - 256"}]
    return d


def show(name, d, over=None):
    r = mg.row(d, pricers, over)
    print("  %s: " % name + "; ".join("%s %+.1f binds %s" % (k, r[k]["margin"], r[k]["binds"]) for k in ("q40", "q64"))
          + "; online 2^%d" % ceil(r["q40"]["online"]))


print("\nMargins in bits, 2^64 signatures, one key generation")
for t, big in ((3, 5), (7, 10), (17, 25), (67, 100)):
    print("%d of %d" % (t, big))
    for i, name in (("gyre", "short masks on MLWE-65"), ("gyre-masks", "short masks at their own width"), ("gyre-band", "band opening")):
        show(name + ", control: static row", entry(i, t, big))
        for rs in (15, 10, 0):
            show(name + ", adaptive, 2^%d resharings" % rs, adaptive(entry(i, t, big)), {"Rs": rs})
    for rs in (15, 10, 0):
        d = adaptive(entry("gyre-band", t, big))
        d["let"]["P"] = "2*log2(N*(1 + 2**Rs))"
        show("band opening, adaptive, 2^%d resharings, a place for each pair of seeds" % rs, d, {"Rs": rs})
    show("band opening, adaptive, 2^15 resharings, the find game priced at one term a key", adaptive(entry("gyre-band", t, big), "NL"))


def best_name(mode):
    """Keys of one bit. The best chance of any program to name a point of the hidden set, by exact enumeration."""
    tab = list(itertools.product((0, 1), repeat=2))
    seen = defaultdict(lambda: defaultdict(int))
    count = 0
    for sig, dealt, d2, mask, name, n2, half, h2, other, pad, p2 in itertools.product(
            (0, 1), tab, (0, 1), (0, 1), tab, (0, 1), tab, (0, 1), (0, 1), tab, (0, 1)):
        k = dealt[sig]
        pk = half[k] ^ other
        cover = lambda t, key, v: tuple(v if x == key else t[x] for x in (0, 1))
        view = (cover(dealt, sig, d2), cover(name, k, n2), cover(half, k, h2), cover(pad, pk, p2), k ^ mask, name[k], pad[pk], other)
        if mode == "link open":
            view += (mask,)
        if mode == "late set":
            view += (dealt, name, half, pad)
        if mode == "seed shown":
            view += (sig, dealt)
        if mode in ("both reads", "first read"):      # no value from honest code but the disclosed half, and only the seed counts
            view = (dealt, name, half, pad, other) + view[:4] * (mode == "both reads")
        count += 1
        for row, key in (("seed", sig), ("key", k), ("pad", pk))[:1 if "read" in mode else 3]:
            if not (mode == "seed shown" and row == "seed"):
                seen[view][(row, key)] += 1
    return Fraction(sum(max(v.values()) for v in seen.values()), count)


print("\nToy for Lemma 1, keys of one bit, one dealer has disclosed its half of the pad key")
best = {mode: best_name(mode) for mode in ("lemma", "link open", "late set", "seed shown", "both reads", "first read")}
print("  as in the lemma:", best["lemma"])
for mode, what in (("link open", "the link is open and the key stays in the set"), ("late set", "the address joins the set late"),
                   ("seed shown", "the seed is shown and the key stays in the set")):
    print("  control, %s: %s" % (what, best[mode]))
print("  the late address from changed answers alone: the seed from reads before and after the join %s, from the first read %s"
      % (best["both reads"], best["first read"]))
assert best.pop("lemma") == best.pop("first read") == Fraction(1, 2) < min(best.values())


def at_zero(points, p):
    s = 0
    for x, y in points:
        w = 1
        for z, _ in points:
            if z != x:
                w = w * z * pow(z - x, -1, p) % p
        s += w * y
    return s % p


def bad_challenges(rng, p, m, f, claims, consistent):
    """One dealer's points for each claim, one opened vector, and the bad challenges of the join for each set of f + 1 members."""
    polys = [[rng.randrange(p) for _ in range(f + 1)] for _ in range(claims)]
    pts = [{x: (sum(c * x ** i for i, c in enumerate(g)) if consistent else rng.randrange(p)) % p for x in range(1, m + 1)} for g in polys]
    opened = [rng.randrange(p) for _ in range(claims)]
    sets = []
    for j in itertools.combinations(range(1, m + 1), f + 1):
        err = [(o - at_zero([(x, row[x]) for x in j], p)) % p for o, row in zip(opened, pts)]
        sets.append({g for g in range(p) if any(err) and sum(c * pow(g, s, p) for s, c in enumerate(err)) % p == 0})
    return len(set().union(*sets))


rng = random.Random(1)
p, m, f, claims = 251, 6, 2, 4
print("\nToy for Lemma 2, field of %d, %d members, f = %d, %d claims; one set leaves at most %d, all sets at most %d"
      % (p, m, f, claims, claims - 1, comb(m, f + 1) * (claims - 1)))
on, off = (max(bad_challenges(rng, p, m, f, claims, x) for _ in range(200)) for x in (True, False))
print("  largest union over 200 tables, points on polynomials: %d" % on)
print("  control, points off polynomials, where the count for one set fails: %d" % off)
assert on <= claims - 1 < off <= comb(m, f + 1) * (claims - 1)


def interpolate(points, x, p):
    s = 0
    for a, y in points:
        w = 1
        for b, _ in points:
            if b != a:
                w = w * (x - b) * pow(a - b, -1, p) % p
        s += w * y
    return s % p


def fold_share(rng, p, rule):
    """A join of four claims with two false products, any value in place of its challenge, then one fold of arity 4.
    The number of challenges of the fold after which a doomed transcript reaches a true claim."""
    x, y = [rng.randrange(p) for _ in range(4)], [rng.randrange(p) for _ in range(4)]
    err = [rng.randrange(1, p), rng.randrange(1, p), 0, 0]
    gamma = rng.choice([-err[0] * pow(err[1], -1, p) % p, rng.randrange(p)])  # a root of the joined error, or any value
    z = sum(pow(gamma, s, p) * (x[s] * y[s] + err[s]) for s in range(4)) % p
    h = lambda u: interpolate(list(enumerate(x)), u, p) * interpolate(list(enumerate(y)), u, p) % p
    opened = {u: (h(u) + (rng.randrange(p) if rng.random() < 0.2 else 0)) % p for u in range(1, 7)}
    opened[0] = (z - sum(pow(gamma, j, p) * opened[j] for j in range(1, 4))) % p
    claim_false = z != sum(pow(gamma, j, p) * h(j) for j in range(4)) % p
    doomed = claim_false or any(opened[u] != h(u) for u in range(1, 7)) or rule == "any value"
    return sum(doomed and interpolate(list(opened.items()), r, p) == h(r) for r in range(p))


print("\nToy for Lemma 2, a fold of degree 6 over the field of 101, which may leave 6 challenges")
stage, value = (max(fold_share(rng, 101, rule) for _ in range(400)) for rule in ("stage", "any value"))
print("  doomed by the last stage alone, largest count over 400 tables: %d" % stage)
print("  control, doomed by any false value so far: %d" % value)
assert stage <= 6 < value


def split_challenges(rng, p, n, f, rows, true=False, test=True):
    """One dealer's points for chi and each row at n other members, drawn freely, or on polynomials if true. A challenge is bad for
    f + 2 members if their points lie off polynomials of degree f and their sums on one. The most bad challenges of one set, and
    those of all sets. With no test, the condition on the points is left out."""
    pts = [[rng.randrange(p) for _ in range(n)] for _ in range(rows + 1)]
    if true:
        pts = [[interpolate(list(enumerate(row[:f + 1])), x, p) for x in range(n)] for row in pts]
    sums = [[sum(pow(g, t, p) * row[x] for t, row in enumerate(pts)) % p for x in range(n)] for g in range(p)]
    sets = []
    for *j, last in itertools.combinations(range(n), f + 2):
        fits = lambda v: interpolate([(x, v[x]) for x in j], last, p) == v[last]
        sets.append({g for g in range(p) if fits(sums[g]) and not (test and all(map(fits, pts)))})
    return max(map(len, sets)), len(set().union(*sets))


rows = 4
found = [split_challenges(rng, p, m - 1, f, rows) for _ in range(60)]
one, union = max(x[0] for x in found), max(x[1] for x in found)
true, bare = (split_challenges(rng, p, m - 1, f, rows, True, test)[1] for test in (True, False))
print("\nToy for Lemma 2, the test of a dealing, field of %d, a dealer and %d other members, f = %d, %d rows; one set leaves at most %d, all sets at most %d"
      % (p, m - 1, f, rows, rows, comb(m - 1, f + 2) * rows))
print("  most for one set over 60 tables: %d; control, all sets, where the count for one set fails: %d" % (one, union))
print("  points on polynomials: %d; control, with no test that the points lie off polynomials: %d" % (true, bare))
assert one <= rows < union <= comb(m - 1, f + 2) * rows and true == 0 and bare == p
