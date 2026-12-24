"""Classes of the key on groups of five to nine at 17 of 25, with weights for each size of set, and the chain of seeds (proofs/rime-earned-nearer.md)."""
import json
from pathlib import Path

import numpy as np
from numba import njit

import _group_keys as GK
from _group_keys import BITS, C, Fr, Key

STORE = Path(__file__).resolve().parent/"_earned_larger_groups.json"
MIX = {"17": {17: 1}, "mix": {17: 1, 19: 1}}
class Tuned(Key):
    """A key whose variances make a sum of exponents T' sqrt(T' m_0) over the sizes of mix least."""
    def __init__(s, h, mix, g0=3, t=17, n=25): s.mix = mix; super().__init__(t, n, h, g0)
    def fit(s, turns=1500):
        share = {z: 1/s.m for z in s.omega}
        for _ in range(turns):
            alpha = {z: C(s.m, z)*s.omega[z]/share[z] for z in share}; part = dict.fromkeys(share, 0.0)
            for T, lam in s.mix.items():
                terms, w, d = s.least(T, alpha); tot = sum(x*x*y for x, y in zip(w, d))
                for (p, *_), x, y in zip(terms, w, d): part[p[0]] += lam*T**1.5/tot**.5*x*x*y
            part = {z: (share[z]*part[z])**.5 for z in share}; share = {z: max(part[z]/sum(part.values()), 1e-9) for z in share}
        up = lambda x, e: GK.ceil(x/10.0**e)*Fr(10)**e
        return {z: up(a/.9994, GK.floor(GK.log10(a/.9994)) - 3) for z, a in alpha.items()}
class Stored(Key):
    """A class from the table: variances, and for each size the weights for two and three signers in units of 2^-24."""
    def __init__(s, h, tune): s.data = json.loads(STORE.read_text())["%d|%s" % (h, tune)]; super().__init__(17, 25, h, 3)
    def fit(s): return dict(enumerate(map(Fr, s.data["alpha"].split()), start=1))
    def least(s, size, alpha):
        terms = s.terms(size)[1]; whole = iter(s.data[str(size)]); return terms, [next(whole)/2**BITS if p[1] > 1 else 0 for p, *_ in terms], None
def search():
    out = {}
    for h, tune in [(h, t) for h in range(5, 10) for t in MIX]:
        k = GK.KEYS[17, 25, 5] if (h, tune) == (5, "17") else Tuned(h, MIX[tune])
        out["%d|%s" % (h, tune)] = dict(alpha=" ".join("%g" % k.alpha[z] for z in k.alpha), **{str(T): [int(w*2**BITS) for p, w in k.weights(T).items() if p[1] > 1] for T in range(17, 26)})
    STORE.write_text(json.dumps(out).replace("},", "},\n"))
# ---- the chain: each group has one member that is sent its seed, and all others derive it from the seed of the group less this member ----
def out_of(G, n):
    if len(G) == 2: return G[1] if G[1] - G[0] <= (n - 1)//2 or 2*(G[1] - G[0]) == n else G[0]
    return G[sum(G) % len(G)]
def up(G, n): return tuple(x for x in G if x != out_of(G, n))
def dealer(G, n): return G[0] if len(G) == 1 else dealer(up(G, n), n)
@njit
def _out(mask, s, n):
    tot, low, r = 0, -1, 0
    for u in range(n):
        if mask >> u & 1:
            tot += u
            if low < 0: low = u
    if s == 2: return tot - low if 2*(tot - 2*low) <= n else low
    r = tot % s
    for u in range(n):
        if mask >> u & 1:
            if r == 0: return u
            r -= 1
    return -1
@njit
def _dealer(mask, s, n):
    while s > 1: mask ^= 1 << _out(mask, s, n); s -= 1
    u = 0
    while not mask >> u & 1: u += 1
    return u
@njit
def loads(n, top):
    """For each size and party, the seeds that it is sent and those that it sends."""
    got, sent = np.zeros((top + 1, n), np.int64), np.zeros((top + 1, n), np.int64)
    for mask in range(1 << n):
        s, m = 0, mask
        while m: m &= m - 1; s += 1
        if 2 <= s <= top: got[s, _out(mask, s, n)] += 1; sent[s, _dealer(mask, s, n)] += 1
    return got, sent
@njit
def flat(n, h):
    """The seeds that each party deals if each set of h has one, dealt by the member of rank x mod h for the set at place x."""
    g, dealt, x = np.arange(h), np.zeros(n, np.int64), 0
    while True:
        dealt[g[x % h]] += 1; x += 1; i = h - 1
        while i >= 0 and g[i] == n - h + i: i -= 1
        if i < 0: return dealt
        g[i] += 1
        for j in range(i + 1, h): g[j] = g[j - 1] + 1
@njit
def opened(n, m, h, tries):
    """The share of pairs of an honest set and a member i for which some link of i inside the set holds no seed that i deals, and the share of its inner groups that it does not deal."""
    np.random.seed(h); hits, held, other = 0, 0, 0
    for _ in range(tries):
        x = np.random.permutation(n)[:m]; safe = 0
        for sub in range(1, 1 << (m - 1)):
            mask, s = 1 << x[0], 1
            for a in range(m - 1):
                if sub >> a & 1: mask |= 1 << x[a + 1]; s += 1
            if s > h: continue
            held += 1
            if _dealer(mask, s, n) == x[0]: safe |= sub
            else: other += 1
        hits += safe != (1 << (m - 1)) - 1
    return hits/tries, other/held
if __name__ == "__main__": search()
