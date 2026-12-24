# Lemma 1(c) and the exchange in Lemma 2 of proofs/adaptive-quantum-erasure.md on small games, with exact fractions.
# Run: python3 adaptive-erasure-colours.py
# A player is a random decision tree. It sees the true secrets (an unbounded player reads them off the ciphertexts), so the games differ.
# No KEM and no oracle run. There are three keys with two encapsulations each, secrets are bits, and the table of the exchange has four points and three values.
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import e
import hashlib

KEYS, PER = 3, 2
ENC = [(a, i) for a in range(KEYS) for i in range(PER)]

def pick(seed, hist, n):
    return int.from_bytes(hashlib.sha256(repr((seed, hist)).encode()).digest()[:4], "little") % n

def play(seed, real, show, test, cap, open_after_test=False, show_after_test=False):
    """Returns the output bit and the opened keys. show(e) and test(e) give the answers."""
    hist, shown, tested, opened = (tuple(real),), set(), set(), []
    for _ in range(5):
        moves = [("stop", 0), ("stop", 1)]
        for k, x in enumerate(ENC):
            if k not in shown and (k not in tested or show_after_test) and x[0] not in opened:
                moves.append(("show", k))
            if k not in shown and k not in tested and x[0] not in opened:
                moves += [("test", k)] * 2
        for a in range(KEYS):
            if a not in opened and len(opened) < cap and (open_after_test or all(ENC[k][0] != a for k in tested)):
                moves += [("open", a)] * 2
        kind, x = moves[pick(seed, hist, len(moves))]
        if kind == "stop":
            return x, opened
        if kind == "show":
            shown.add(x); ans = show(x)
        elif kind == "test":
            tested.add(x); ans = test(x)
        else:
            opened.append(x); ans = 0
        hist += ((kind, x, ans),)
    return pick(seed, hist, 2), opened

BITS = list(product((0, 1), repeat=len(ENC)))
FRESH = BITS[5::19]  # the count holds for any distribution of the fresh answers, so four vectors serve

@lru_cache(None)
def chances(seed, cap, c, **kw):
    """P in G_c, and the kept chance of the reductions that halt at colour h, for h = c and h = c + 1."""
    M = cap + 1
    tot, kept = Fr(0), {c: Fr(0), c + 1: Fr(0)}
    for col in product(range(1, M + 1), repeat=KEYS):
        for real in BITS:
            for fresh in FRESH:
                f = lambda k: fresh[k] if col[ENC[k][0]] <= c else real[k]
                out, op = play(seed, real, lambda k: real[k], f, cap, **kw)
                if out:
                    tot += 1
                    for h in kept:
                        if all(col[a] != h for a in op):
                            kept[h] += Fr(M - 1, M) ** (cap - len(op))
    n = M ** KEYS * len(BITS) * len(FRESH)
    return tot / n, {h: v / n for h, v in kept.items()}

def count_holds(seed, cap, **kw):
    M = cap + 1
    for c in range(M + 1):
        p, kept = chances(seed, cap, c, **kw)
        for h, v in kept.items():
            if 1 <= h <= M and v != Fr(M - 1, M) ** cap * p:
                return False
    return True

def middle_equal(seed, **kw):
    """With random challenge secrets at key 0, both reductions play one game."""
    res = []
    for second in (0, 1):
        tot = 0
        for real in BITS:
            for star in product((0, 1), repeat=PER):
                for fresh in product((0, 1), repeat=PER):
                    s = lambda k: star[k] if k < PER else real[k]
                    t = lambda k: (fresh[k] if second else star[k]) if k < PER else real[k]
                    out, op = play(seed, real, s, t, 1, **kw)
                    tot += out and 0 not in op
        res.append(tot)
    return res[0] == res[1]

seeds = range(8)
for cap in (1, 2):
    ok = sum(count_holds(s, cap) for s in seeds)
    gap = sum(chances(s, cap, 0)[0] != chances(s, cap, cap + 1)[0] for s in seeds)
    print("opened keys <= %d: kept chance = (1 - 1/M)^n_o P in each game for %d of %d players; first and last game differ for %d" % (cap, ok, len(seeds), gap))
    assert ok == len(seeds) and gap > 0
bad = sum(not count_holds(s, 1, open_after_test=True) for s in seeds)
print("control, a key opened after a test:", "fails as wanted for %d players" % bad if bad else "DID NOT FAIL")
many = range(30)
assert all(middle_equal(s) for s in many)
print("middle games agree for %d of %d players" % (len(many), len(many)))
bad = sum(not middle_equal(s, show_after_test=True) for s in many)
print("control, a secret shown after its test:", "fails as wanted for %d players" % bad if bad else "DID NOT FAIL")
lam = lambda w: Fr(w + 1) * Fr(w + 1, w) ** w if w else Fr(1)
assert all(lam(w) < e * (w + 1) for w in range(200))
assert all(lam(w) == min(Fr(M) / Fr(M - 1, M) ** w for M in range(2, w + 9)) for w in range(1, 40))
print("Lambda(w) < e (w + 1), and M = w + 1 is the best number of colours: pass; Lambda(0, 1, 8) =", [float(round(lam(w), 2)) for w in (0, 1, 8)])

def exchange(both):
    """Distance between a test that returns B and one that returns B', for a program that reads the table before and after."""
    res = []
    for pick_b in (0, 1):
        c = {}
        for tab in product(range(3), repeat=4):
            for b in product(range(4), repeat=2):
                for h in range(3):
                    after = list(tab)
                    if both:
                        after[b[0]] = h
                    after[b[1]] = after[b[0]]
                    key = (tab, tuple(after), after[b[0]], b[pick_b])
                    c[key] = c.get(key, 0) + 1
        res.append(c)
    return Fr(sum(abs(res[0].get(k, 0) - res[1].get(k, 0)) for k in set(res[0]) | set(res[1])), 2 * sum(res[0].values()))
assert exchange(True) == 0
print("exchange with both points set afresh: distance 0; control, only one point moves:", "fails as wanted, distance %s" % exchange(False) if exchange(False) else "DID NOT FAIL")
