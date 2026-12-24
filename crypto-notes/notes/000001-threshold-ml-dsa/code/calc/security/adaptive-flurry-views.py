#!/usr/bin/env python3
# Exact comparison of the real view and the lazy simulator's view of one masked session: the steps on masks, shares and the pool
# in the proof for gated Flurry (proofs/adaptive-flurry.md, section 2).
# Use: python3 adaptive-flurry-views.py      (about three minutes)
# Toy: three parties sign, a nonce y lies in {0,1}, its commitment is 2y mod q, and both messages carry zero-sum masks. q = 3.
#   Case A has T = 3, so two corruptions and a core of one nonce. Case B has T = 2, so one corruption and a core of two nonces.
# Ideal: masks are uniform, all commitments open in one act, the closing, and one uniform challenge comes with them. There is no gate and no hash.
#   The sharings are linear and hide the secret from T - 1 parties. They are not Shamir's, which has no three points in this field.
# A corruption shows share, nonce and masks, from which the messages of that party follow. The number of a strategy gives its first move, and each later move is a hash of the view.
# Expected: distance 0, as a fraction, with the true simulator, and a positive distance for both faulty ones.
import itertools
import sys
from fractions import Fraction as Fr

P = (0, 1, 2)
PAIRS = ((0, 1), (0, 2), (1, 2))
sg = lambda i, j: 1 if i < j else -1
pair = lambda i, j: (i, j) if i < j else (j, i)

def pick(seed, view, closed, honest, answered, T):
    acts = [] if closed else [("close", 0)]
    acts += [("answer", i) for i in honest if closed and i not in answered]
    acts += [("corrupt", i) for i in honest if 3 - len(honest) < T - 1]
    if not acts: return None
    h = seed
    for x in view: h = (h * 1000003 + x + 7) % 2147483647
    return acts[(h >> 5) % len(acts)]

CODE = {"close": 100, "answer": 110, "corrupt": 120}

def real(q, T, lam, sharings, seed):
    out, n = {}, 0
    for F, y, ev, mv, c in itertools.product(sharings, itertools.product((0, 1), repeat=3), itertools.product(range(q), repeat=3), itertools.product(range(q), repeat=3), range(1, q)):
        e, m = dict(zip(PAIRS, ev)), dict(zip(PAIRS, mv))
        view, closed, honest, answered = [], False, [0, 1, 2], []
        while (act := pick(seed, view, closed, honest, answered, T)):
            kind, i = act; view.append(CODE[kind] + i)
            if kind == "close":
                closed = True
                view += [(2 * y[k] + sum(sg(k, j) * e[pair(k, j)] for j in P if j != k)) % q for k in P] + [c]
            elif kind == "answer":
                answered.append(i); view.append((y[i] + c * lam[i] * F[i] + sum(sg(i, j) * m[pair(i, j)] for j in P if j != i)) % q)
            else:
                honest.remove(i); view += [F[i], y[i]] + [v[pair(i, j)] for j in P if j != i for v in (e, m)]
        key = bytes(view); out[key] = out.get(key, 0) + 1; n += 1
    return {k: Fr(v, n) for k, v in out.items()}

def sim(q, T, lam, s, seed, fault):
    """Holds s only inside the sum c s + core. Shares, masks and owners of nonces are fixed late."""
    out, core_size = {}, 3 - T + 1
    def zsum(st):
        bad = [j for j in P if j not in st["honest"]]
        return (st["c"] * s + st["core"] + sum(st["pool"]) - sum(st["c"] * lam[j] * st["F"][j] for j in bad)
                + sum(sg(i, j) * st["m"][pair(i, j)] for i in st["honest"] for j in bad)) % q
    def go(st, w):
        act = pick(seed, st["view"], st["closed"], st["honest"], st["z"], T)
        if act is None:
            key = bytes(st["view"]); out[key] = out.get(key, 0) + w; return
        kind, i = act; H = st["honest"]; view = st["view"] + [CODE[kind] + i]
        if kind == "close":
            k = len(H)
            for c, ys, free in itertools.product(range(1, q), itertools.product((0, 1), repeat=k), itertools.product(range(q), repeat=k - 1)):
                total = 2 * sum(ys) + sum(sg(a, j) * st["e"][pair(a, j)] for a in H for j in P if j not in H)
                a = dict(st["a"]); a.update(zip(H, free + ((total - sum(free)) % q,)))
                go({**st, "closed": True, "c": c, "core": sum(ys[:core_size]), "pool": ys[core_size:], "a": a, "view": view + [a[j] for j in P] + [c]},
                   w / ((q - 1) * 2 ** k * q ** (k - 1)))
        elif kind == "answer":
            last = all(j == i or j in st["z"] for j in H)
            for v in ([(zsum(st) - sum(st["z"][j] for j in H if j != i)) % q] if last else range(q)):
                go({**st, "z": {**st["z"], i: v}, "view": view + [v]}, w if last else w / q)
        else:
            rest = [j for j in H if j != i]; closed = st["closed"]
            for y, F in itertools.product([st["pool"][-1]] if closed else (0, 1), range(q)):
                fits = []
                for ev, mv in itertools.product(itertools.product(range(q), repeat=len(rest)), repeat=2):
                    e = {**st["e"], **{pair(i, j): v for j, v in zip(rest, ev)}}; m = {**st["m"], **{pair(i, j): v for j, v in zip(rest, mv)}}
                    a = (2 * y + sum(sg(i, j) * e[pair(i, j)] for j in P if j != i)) % q
                    t = {**st, "honest": rest, "F": {**st["F"], i: F}, "e": e, "m": m, "a": {**st["a"], i: a},
                         "pool": st["pool"][:-1] if closed and fault != 2 else st["pool"],
                         "view": view + [F, y] + [v[pair(i, j)] for j in P if j != i for v in (e, m)]}
                    if closed and a != st["a"][i]: continue
                    if i in st["z"] and (y + st["c"] * lam[i] * F + sum(sg(i, j) * m[pair(i, j)] for j in P if j != i)) % q != st["z"][i]: continue
                    if closed and i not in st["z"] and all(j in st["z"] for j in rest) and fault != 1 and sum(st["z"][j] for j in rest) % q != zsum(t): continue
                    fits.append(t)
                for t in fits: go(t, w / ((1 if closed else 2) * q * len(fits)))
    go({"view": [], "closed": False, "honest": [0, 1, 2], "z": {}, "F": {}, "e": {}, "m": {}, "a": {}, "pool": (), "core": 0, "c": 0}, Fr(1))
    return out

def distance(x, y):
    return sum(abs(x.get(k, 0) - y.get(k, 0)) for k in x.keys() | y.keys()) / 2

good = []

def case(name, q, T, lam, share, runs):
    for seed, s, faults in runs:
        r = real(q, T, lam, share(s), seed)
        first = pick(seed, [], False, P, [], T)[0]
        for fault in faults:
            d = distance(r, sim(q, T, lam, s, seed, fault))
            good.append((d == 0) == (fault == 0))
            print(name, "strategy", seed, "first move", first, "secret", s,
                  ("true simulator", "fault: no constraint at a closing by corruption", "fault: pool nonce left in the sum")[fault],
                  "views", len(r), "distance", "exactly 0" if d == 0 else round(float(d), 4), flush=True)

# A 3-of-3 sharing over F_3 with 2 F_0 + 2 F_1 + 2 F_2 = s.
case("A", 3, 3, (2, 2, 2), lambda s: [(a, b, (2 * s - a - b) % 3) for a in range(3) for b in range(3)], [(n, n % 3, (0, 1, 2)) for n in (1, 2, 3, 4, 41, 99)])
# A sharing over F_3 in which each single share is uniform, with 2 F_0 + 2 F_1 + 0 F_2 = s. After a corruption as the first move none is left, so no fault can show.
case("B", 3, 2, (2, 2, 0), lambda s: [((s + a) % 3, (s + 2 * a) % 3, a) for a in range(3)], [(1, 1, (0, 1, 2)), (2, 2, (0, 1, 2)), (41, 2, (0,))])
print("%d of %d comparisons end as expected" % (sum(good), len(good)))
sys.exit(0 if all(good) else 1)
