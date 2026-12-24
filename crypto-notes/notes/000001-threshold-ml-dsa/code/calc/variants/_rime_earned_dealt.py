"""The dealt key on small groups for rime_earned_groups.py: classes, dealer, copies, rests and shares modulo p'."""
from functools import lru_cache
from itertools import combinations
from math import comb, lcm, sqrt

import numpy as np

from _glaze_groups import key_of
from _inputs_kit import H
from _rime_capped_parts import Q, mat_vec
from _rime_earned_public import ML, RHO, ROWS, Key, Z, num, row, values

P1 = 2 ** 20 - 3
# rows 0 and 8 to 10 sign, and rows 31 to 34 serve the plays; SIZE gives the size of a group
ROWS.update({0: ("groups", 87, 7, 10, (106000, 36000, 16000, 55000), 34, (0.7, 0.45), 0, 1.2, 2, 3, 24, (8, 7), 8),
             8: ("groups", 87, 7, 10, (106000, 36000, 16000, 55000), 34, (0.7, 0.45), 0, 1.18, 2, 3, 24, (8, 7), 8),
             9: ("groups", 87, 13, 19, (115000, 40000, 19000, 60000), 41, (0.7, 0.45), 0, 1.28, 10, 24, 192, (4, 3), 8),
             10: ("groups", 87, 17, 25, (118000, 42000, 20000, 65000), 41, (0.7, 0.45), 0, 1.27, 24, 56, 448, (4, 3), 8),
             31: ("groups", 87, 7, 10, (106000, 34000, 15000, 55000), 27, (0.7, 0.45), 0, 1.28, 8, 8, 32, (1, 1), 1),
             32: ("groups", 87, 7, 10, (106000, 34000, 15000, 55000), 27, (0.7, 0.45), 0, 1.28, 8, 1, 24, (1, 1), 1),
             33: ("counts", 87, 7, 10, (106000, 34000, 15000, 55000), 27, (0.7, 0.45), 1, 1.0, 8, 1, 24, (1, 1), 1),
             34: ("groups", 87, 7, 10, (106000, 34000, 15000, 55000), 27, (0.7, 0.45), 0, 1.03, 4, 1, 24, (1, 1), 1)})
SIZE = {0: 2, 8: 3, 9: 3, 10: 5, 31: 2, 32: 2, 33: 2, 34: 2}


def numbers(number, narrow=1):
    """The numbers of a class in integers: the size of a group, squared steps by size and part, weights, and their unit."""
    r = row(number)
    c = key_of(r.T, r.N, SIZE[number])
    unit = 2 ** 24 * lcm(*range(1, c.m + 1)) * lcm(*c.kappa.values())
    return dict(h=c.h, steps={z: tuple(c.steps(z, x) // narrow for x in r.dev) for z in c.alpha}, w={p: int(w * unit) for p, w in c.weights(r.T).items()}, unit=unit)


def cd(number, nums): return H("class", ROWS[number], P1, nums)


def budget(number, nums):
    r = row(number)
    c = key_of(r.T, r.N, nums["h"])
    return max(sum(comb(c.m, z) * c.omega[z] * 1024 * x * x / (nums["steps"][z][b] - 4) for z in c.alpha) for b, x in enumerate(r.dev))


def lagrange(points, x, at, mod=P1):
    """The weight of the point x in the value at the place at."""
    a = b = 1
    for y in points:
        if y != x:
            a, b = a * (at - y) % mod, b * (x - y) % mod
    return a * pow(b, -1, mod) % mod


@lru_cache(3000)
def draw(label, s1, s2, n1, n2): return np.rint(np.random.default_rng(num(label)).normal(size=n1 + n2) * np.repeat([sqrt(s1), sqrt(s2)], [n1, n2])).astype(np.int32)


def copy(r, salt, sid, seeds, own, nums, z, x):
    """The copy of the set z at the window x, in steps of 1/32, from the seeds that a member holds."""
    rest = [a for a in range(r.N) if a not in x]
    root = H("root", sid, x, own if len(x) == 1 else b"".join(seeds[tuple(sorted(x + g))] for g in combinations(rest, nums["h"] - len(x))))
    return draw(H("copy", salt, z, x, root), *nums["steps"][len(z)], r.n1, r.n2)


def rest(r, i, S, record, store, nums, failed=(), fault=None):
    """The rest with no rounding. A failed copy gives zeros and is named, and a fault of the build moves one value of one copy."""
    total, bad = np.zeros(r.n1 + r.n2, np.int64), False
    for (z, x), w in key_of(r.T, r.N, nums["h"]).rest(i, S, nums["w"]).items():
        if (z, x) in failed:
            bad = True
            continue
        total += w * copy(r, record["salt"], record["sid"], store["seeds"], store["own"], nums, z, x).astype(np.int64)
        if (z, x) == fault:
            total[0] += w * 2 ** 16
    return total / (32 * nums["unit"]), bad


def drawn(r, i, record, store, nums, failed=()):
    """A digest of the own copy, of one copy for each partner, and of the rest for one set. A failed copy among these gives None."""
    one = lambda z: copy(r, record["salt"], record["sid"], store["seeds"], store["own"], nums, z, z)
    S, sets = tuple(sorted((i + a) % r.N for a in range(r.T))), [(i,)] + [tuple(sorted((i, l))) for l in range(r.N) if l != i]
    x, bad = rest(r, i, S, record, store, nums, failed)
    if bad or any((z, z) in failed for z in sets):
        return None
    return H("drawn", record["cd"], i, one(sets[0]), [one(z) for z in sets[1:]], np.rint(2 ** 20 * x))


def tag(kid, i, store): return H("store", kid, i, store["pair"], store["own"], H(b"".join(store["seeds"][g] for g in sorted(store["seeds"]))), store["share"], store["drawn"])
def describe(number, serial=0): return dict(form=ROWS[number][0], row=number, T=ROWS[number][2], N=ROWS[number][3], serial=serial)


class Dealt(Key):
    """A deal. It runs the steps of the dealer on these fresh bytes. lax names dropped rules, spoil a fault of the dealer's build, and form another version byte."""

    def __init__(k, number, serial=0, fresh=b"", lax=(), spoil=None, form=None):
        k.row = r = row(number)
        k.desc, k.nums = {**describe(number, serial), **(dict(form=form) if form else {})}, numbers(number, 4 if spoil == "narrow" else 1)
        k.ahat, k.dev, m = ML.expand_a(r.ps, RHO), np.repeat(r.dev, [r.n1, r.n2]), r.N - r.T + 1
        k.m0, sums = key_of(r.T, r.N, SIZE[number]).variance(r.T), cd(number, k.nums)
        did = H("did", k.desc, cd(number, numbers(number)))
        key = H("deal", 0 if "did in the key" in lax else did, sums, fresh)
        rec, seeds = dict(row=number, cd=sums, did=did, sid=H(key, "sid"), salt=H(key, "salt")), {g: H(key, 1, g) for g in combinations(range(r.N), k.nums["h"])}
        k.store = [dict(own=H(key, 1, (i,)), seeds={g: x for g, x in seeds.items() if i in g}, pair={l: H(key, 2, min(i, l), max(i, l)) for l in range(r.N) if l != i}) for i in range(r.N)]
        k.s = sum((copy(r, rec["salt"], rec["sid"], x["seeds"], x["own"], k.nums, (i,), (i,)) + draw(H(key, 3, i), *[8192 * m * m] * 2, r.n1, r.n2).astype(np.int64) + 16 * m) // (32 * m) for i, x in enumerate(k.store))
        k.f = [k.s[:r.n1] % P1] + [values(P1, r.n1, key, "shares", d) * (spoil != "degree" or d < r.T - 1) for d in range(1, r.T)]
        for i, x in enumerate(k.store):
            x["share"] = sum(c * pow(i + 1, d, P1) % P1 for d, c in enumerate(k.f)) % P1
        low = sum(lagrange(range(1, r.T), i + 1, 0) * k.store[i]["share"] % P1 for i in range(r.T - 1)) % P1
        k.refused = "degree" not in lax and any((a == b).all() for a, b in zip(low.reshape(-1, 256), k.f[0].reshape(-1, 256)))
        k.kept = k.f[-1] if "erase" in lax else None
        k.t1, k.t0 = ML.power2round((mat_vec(k.ahat, k.s[:r.n1] % Q, Z) + k.s[r.n1:]) % Q)
        if spoil == "flat":
            k.t1, k.t0 = 0 * k.t1, abs(k.t0)
        if spoil in ("negative", "wide"):
            k.t1[0], k.t0[0] = (0, -1) if spoil == "negative" else (1, 4097)
        k.pk = rec["pk"] = ML.pk_encode(RHO, k.t1)
        rec.update(t1=k.t1, t0=k.t0)
        k.record, k.gid = rec, H("id", rec)
        for i, x in enumerate(k.store):
            x["drawn"] = drawn(r, i, rec, x, k.nums)
            x["tag"] = tag(k.gid, i, x)
        k.a1, k.base, k.memo, k.true = ML.columns(k.ahat)[1], -(k.t1 << 13) % Q, {}, {}

    def truth(k, i, S):
        if (i, S) not in k.true:
            k.true[i, S] = rest(row(k.record["row"]), i, S, k.record, k.store[i], k.nums)[0]
        return k.true[i, S]


deal = lru_cache(None)(Dealt)
