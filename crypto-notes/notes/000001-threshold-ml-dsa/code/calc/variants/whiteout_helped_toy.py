"""Helped Whiteout on a model at full size: N holders make nonce pieces, T answer after the message.

Run: python3 whiteout_helped_toy.py   (signs for a stock verifier, measures what T - 1 corrupt signers see, and drops three rules on pads)
Real: the sizes of ML-DSA-65, the rows of proofs/whiteout-helped.md (section 2) with all N holders as makers, shares, pads, masks, steering, and the verifier of a library.
Ideal: samplers are numpy's, seeded by hashes, and a record of dealt places stands for the nonce that a Deal spends. Commitments, tags and the ledger are left out.
The corrupt parties read all messages and their own state. The judge knows the key, and measures the width of the noise that is left on it. No play goes on to recover the key.
"""
import hashlib
import importlib
import itertools
import sys
from pathlib import Path

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
st, ml = importlib.import_module("_steer"), importlib.import_module("_mldsa")
Q, SETS, ZETAS, expand_a, mat_vec, message_hash, pk_encode, power2round, times = (
    getattr(ml, x) for x in "Q SETS ZETAS expand_a mat_vec message_hash pk_encode power2round times".split())
FRESH = itertools.count()      # stands for a signer's own randomness, which no two sessions share

ps, ROOTS, PEAK = SETS[65], np.exp(1j * np.pi * np.outer(2 * np.arange(128) + 1, np.arange(256)) / 256), 640
st.FILTER[65] = 10**9
H = lambda *x, n=64: hashlib.shake_256(repr(x).encode()).digest(n)
rng = lambda *x: np.random.default_rng(int.from_bytes(H(*x, n=32), "little"))
checks = []
def check(name, ok): checks.append(ok); print("ok  " if ok else "FAIL", name, flush=True)


class Refused(Exception):
    """A party refuses a request of Deal. The arguments name the party and the rule."""


class Field:
    """Shares, pads and masks modulo a prime of 18, 19 or 20 bits."""
    def __init__(s, nu): s.m = {18: 2**18 - 5, 19: 2**19 - 1, 20: 2**20 - 3}[nu]
    def lagrange(s, i, S):
        x = 1
        for j in S:
            if j != i: x = x * j * pow(j - i, -1, s.m) % s.m
        return x


class Group:
    def __init__(g, N, T, s1w, s2w, sig1, sig2, nu, bw, outer, flips, seed):
        g.N, g.T, g.R, g.bw, r = N, T, Field(nu), bw, rng("dealer", seed)
        rho = r.bytes(32); g.A = expand_a(ps, rho)
        g.s1, g.s2 = np.rint(r.normal(0, s1w, 1280)).astype(np.int64), np.rint(r.normal(0, s2w, 1536)).astype(np.int64)
        g.t = (mat_vec(g.A, g.s1, ZETAS) + g.s2) % Q
        g.t1, t0 = power2round(g.t); g.pk = pk_encode(rho, g.t1); g.kid = H("key", g.pk)
        co = [r.integers(0, g.R.m, 1280) for _ in range(T - 1)]
        g.share = {}
        for i in range(1, N + 1):
            acc = np.zeros(1280, np.int64)
            for a in reversed(co): acc = i * (acc + a) % g.R.m
            g.share[i] = (acc + g.s1) % g.R.m
        g.pair = {(i, j): r.bytes(32) for i in range(1, N + 1) for j in range(i, N + 1)}
        g.w1, g.w2 = sig1 / N**.5, ((sig2**2 - 49 * s2w**2) / N - (Q / 2**bw)**2 / 12)**.5
        g.key = st.Key(ps, g.A, t0, sig2, outer, flips)
        g.drop, g.dealt = set(), set()
    def admit(g, i, M, rid, k):
        """Two tests of Deal at party i: the request lists all makers, and this place was not dealt before."""
        for rule, ok in (("makers", len(M) == g.N), ("once", (i, rid, k) not in g.dealt)):
            if not ok and rule not in g.drop: raise Refused(i, rule)
        g.dealt.add((i, rid, k))
    def K(g, i, j): return g.pair[min(i, j), max(i, j)]
    def cell(g, label, i, j, *x): return rng(label, g.K(i, j), i, j, *x).integers(0, g.R.m, 1280)
    def draw(g, r): return np.rint(r.normal(0, g.w1, 1280)).astype(np.int64), np.rint(r.normal(0, g.w2, 1536)).astype(np.int64)
    def enc(g, y, e): return ((((mat_vec(g.A, y, ZETAS) + e) % Q << g.bw) + Q // 2) // Q) % (1 << g.bw)
    def dec(g, v): return ((v % (1 << g.bw)) * Q + (1 << g.bw - 1)) >> g.bw
    def deal(g, j, rid, S, k, M):
        """Helper j: its piece follows from its own key and the batch, so a second Deal would give the same bytes."""
        g.admit(j, M, rid, k)
        y, e = g.draw(rng("helper-nonce", g.K(j, j), rid, k, j, next(FRESH) if "own key" in g.drop else None))
        return g.enc(y, e), (y - sum(g.cell("hand", j, i, rid, k) for i in S)) % g.R.m, y, e
    def answer(g, i, S, J, rid, k, rq, y, c):
        z = y + sum(g.cell("hand", j, i, rid, k) for j in J) + times(c, g.R.lagrange(i, S) * g.share[i] % g.R.m)
        for l in S:
            if l != i: z = z + (1 if l > i else -1) * g.cell("mask", min(i, l), max(i, l), rq)
        return z % g.R.m
    def session(g, S, rid, k, msg, J=None, rid_of=None):
        J = [j for j in range(1, g.N + 1) if j not in S] if J is None else J
        [g.admit(i, S + J, rid, k) for i in S]
        dealt = {j: g.deal(j, rid, S, k, S + J) for j in J}
        own = {i: g.draw(rng("token", i, rid, k, next(FRESH))) for i in S}
        w = g.dec(sum(g.enc(*own[i]) for i in S) + sum(d[0] for d in dealt.values()))
        mu = message_hash(g.pk, b"", msg); shift, w1, ct, c = st.steer(g.key, mu, w)
        if (abs(ROOTS @ c)**2).max() > PEAK: return None
        rq = H("request", g.kid, rid, k, msg, S, w.tobytes(), ct)
        zs = {i: g.answer(i, S, J, (rid_of or {}).get(i, rid), k, rq, own[i][0], c) for i in S}
        z = (sum(zs.values()) + sum(d[1] for d in dealt.values()) + g.R.m // 2) % g.R.m - g.R.m // 2
        return dict(sig=st.combine(ps, g.A, g.t1, w1, ct, c, (z + shift) % Q), z=z, c=c, own=own, dealt=dealt, zs=zs, w=w, rq=rq)
    def mid(g, x): return (x + g.R.m // 2) % g.R.m - g.R.m // 2
    def seen(g, run, C):
        """What hides c s1 from the set C: the opened sum less the pieces of C and the true shift."""
        x = run["z"] - times(run["c"], g.s1) - sum(run["own"][i][0] for i in run["own"] if i in C) - sum(d[2] for j, d in run["dealt"].items() if j in C)
        return ((x + g.R.m // 2) % g.R.m - g.R.m // 2).std()


def sign(g, S, n):
    pk, good, tries = MLDSA65PublicKey.from_public_bytes(g.pk), 0, 0
    while good < n:
        tries += 1; msg = b"message %d" % good
        run = g.session(S, H("batch", tries // 32, S), tries % 32, msg)
        if run and run["sig"]:
            pk.verify(run["sig"], msg); good += 1
    return good / tries


class Half(Group):
    """Helpers lend only the second noise, as pads modulo q that the signers add before they commit."""
    def __init__(g, *a): super().__init__(*a); g.w1 = a[4] / g.T**.5
    def pad(g, j, i, rid, k): return rng("hand-second", g.K(i, j), j, i, rid, k).integers(0, Q, 1536)
    def rnd(g, v): return (((v % Q << g.bw) + Q // 2) // Q) % (1 << g.bw)
    def session(g, S, rid, k, msg):
        J = [j for j in range(1, g.N + 1) if j not in S]
        d = {j: (g.draw(rng("helper-nonce", g.K(j, j), rid, k, j))[1] - sum(g.pad(j, i, rid, k) for i in S)) % Q for j in J}
        own = {i: g.draw(rng("token", i, rid, k, next(FRESH))) for i in S}
        body = {i: g.rnd(mat_vec(g.A, own[i][0], ZETAS) + own[i][1] + sum(g.pad(j, i, rid, k) for j in J)) for i in S}
        w = g.dec(sum(body.values()) + sum(g.rnd(x) for x in d.values()))
        shift, w1, ct, c = st.steer(g.key, message_hash(g.pk, b"", msg), w)
        if (abs(ROOTS @ c)**2).max() > PEAK: return None
        rq = H("request", g.kid, rid, k, msg, S, w.tobytes(), ct)
        z = (sum(g.answer(i, S, [], rid, k, rq, own[i][0], c) for i in S) + g.R.m // 2) % g.R.m - g.R.m // 2
        mine = z - sum(own[i][0] for i in S[1:])       # what T - 1 signers see of signer S[0], given even the unrounded corrections
        v = g.dec(body[S[0]]) + sum(d[j] + sum(g.pad(j, i, rid, k) for i in S[1:]) for j in J)
        left = ml.centred((v + times(c, g.t) - mat_vec(g.A, mine % Q, ZETAS) - times(c, g.s2)) % Q)
        return dict(sig=st.combine(ps, g.A, g.t1, w1, ct, c, (z + shift) % Q), left=left.std())


for name, form, a, S, n in [("3 of 5, rung 2, 18 bits", Group, (5, 3, 64, 64, 28000, 18000, 18, 12, 16, 0), [1, 3, 4], 120),
                            ("13 of 25, rung 2, 18 bits", Group, (25, 13, 64, 64, 28000, 18000, 18, 13, 16, 0), list(range(7, 20)), 120),
                            ("17 of 25, rung 3, 20 bits", Group, (25, 17, 64, 8, 117000, 18000, 20, 13, 16, 0), list(range(2, 19)), 120),
                            ("67 of 100, rung 2, 19 bits", Group, (100, 67, 64, 64, 56000, 18000, 19, 14, 16, 0), list(range(20, 87)), 30),
                            ("13 of 25, rung 2, helpers lend the second noise only", Half, (25, 13, 64, 64, 69500, 18000, 20, 13, 16, 0), list(range(1, 14)), 80)]:
    g = form(*a, name); p = sign(g, S, n)
    print(f"{name}: {n} signatures pass the stock verifier, {p:.3f} of the sessions sign")
    check("most sessions sign", p >= .9)
x = g.session(S, b"view", 0, b"m")["left"]
print(f"there, 12 signers see c s2 under noise of {x:,.0f}; 13 pieces give {g.w2 * 13**.5:,.0f}, and one gives {g.w2:,.0f}")
check("the lent second noise hides", abs(x / (g.w2 * 13**.5) - 1) < .06)

g = Group(25, 13, 64, 64, 28000, 18000, 18, 13, 16, 0, "views"); S = list(range(1, 14)); C = S[1:]
J = list(range(14, 26)); full = 28000
r = g.session(S, b"a", 0, b"m")
print("noise on c s1 beside 12 corrupt signers, over the whole width:", round(g.seen(r, C) / full, 3), "expected", round((13 / 25)**.5, 3))
check("13 of 25 pieces hide the shift", abs(g.seen(r, C) / full - (13 / 25)**.5) < .04)
check("beside 12 corrupt helpers too", abs(g.seen(r, J) / full - (13 / 25)**.5) < .04)
x = g.mid(r["zs"][1] - sum(g.cell("mask", 1, l, r["rq"]) for l in C) - times(r["c"], g.R.lagrange(1, S) * g.share[1] % g.R.m)).std() / g.R.m
y = g.mid(r["dealt"][14][1] + sum(g.cell("hand", 14, i, b"a", 0) for i in C)).std() / g.R.m
print(f"single messages less the masks and pads of the 12: the honest response less its share {x:.3f} of the modulus, a correction {y:.3f}; uniform is 0.289")
check("single messages look uniform", abs(x - .289) < .02 and abs(y - .289) < .02)
r = g.session(S, b"c", 0, b"m", rid_of={1: b"other"})
print("a signer on another batch name:", round(g.seen(r, C) / g.R.m, 3), "of the modulus; uniform is 0.289")
check("split batch names leave a uniform sum", abs(g.seen(r, C) / g.R.m - .289) < .02)


def no_helper(rid): return g.seen(g.session(S, rid, 0, b"m", J=[]), C) / full


def twice(rid, k=0):
    """Two sessions, on the places 0 and k of one batch. The 12 subtract the sums and their own pieces. Gives the noise on (c - c') s1, for each challenge."""
    a, b = g.session(S, rid, 0, b"m"), g.session(S, rid, k, b"m2")
    return (a["z"] - b["z"] - times(a["c"] - b["c"], g.s1) - sum(a["own"][i][0] - b["own"][i][0] for i in C)).std() / full / 2**.5


def repeats(rid):
    """The coordinator sends one request to a helper 64 times, and takes the mean of the differences of its corrections for the first piece. Gives the error over the width of a piece."""
    d = [g.deal(14, rid, S, 0, S + J) for _ in range(64)]
    guess = np.mean([g.mid(d[0][1] - v[1]) for v in d], axis=0)
    return (guess - d[0][2]).std() / g.w1


def play(move, drop):
    """The figure that a move leaves with these rules dropped, or the refusal that ends it."""
    g.drop = set(drop)
    try:
        return round(move(H(move.__name__, drop)), 3)
    except Refused as e:
        return "refused by party %d, rule %s" % e.args


for text, move, runs in (("a request that lists no helper; one piece is 0.2", no_helper, [((), "refused by party 1, rule makers"), (("makers",), .2)]),
                         ("one place serves two sessions; one piece is 0.2", twice, [((), "refused by party 1, rule once"), (("once",), .2)]),
                         ("two places serve two sessions; 13 pieces are 0.721", lambda rid: twice(rid, 1), [((), .721)]),
                         ("64 repeats of a request to a helper; the error on its piece", repeats, [((), "refused by party 14, rule once"), (("once",), 1), (("once", "own key"), .125)])):
    for drop, want in runs:
        got = play(move, drop)
        check("%s: dropped %s: %s" % (text, " and ".join(drop) or "none", got), got == want if isinstance(want, str) else not isinstance(got, str) and abs(got / want - 1) < .08)

# The leak adds up as the ledger says: least squares on one polynomial of s2, in the roots. The sums c s2 plus noise are drawn directly, at the width of 13 pieces, with no sessions.
r, sig, s = np.random.default_rng(1), 18000 * (13 / 25)**.5, np.random.default_rng(2).normal(0, 64, 256)
sv, num, den = ROOTS @ s, np.zeros(128, complex), np.zeros(128)
for k in range(20000):
    c = np.zeros(256); c[r.choice(256, 49, replace=False)] = r.choice([-1, 1], 49); cv = ROOTS @ c
    num += cv.conj() * (cv * sv + ROOTS @ r.normal(0, sig, 256)); den += abs(cv)**2
err, pred = (abs(num / den - sv)**2).mean()**.5 / 16, sig / (49 * 20000)**.5
print(f"from 20,000 noisy sums least squares reads s2 within {err:.1f}; the ledger's rule gives {pred:.1f}")
check("the measured leak is the ledger's", abs(err / pred - 1) < .15)
print(f"\n{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
