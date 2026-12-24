"""The key from four dropped rules of the chain of seeds, at 17 of 25 on groups of five, for the stock ML-DSA-87 verifier (proofs/rime-earned-nearer.md).

Run: python3 earned_nearer_chain_key.py   (about six minutes)
The parties are those of earned_nearer_larger_groups_toy.py, on vectors at full size: the class for h = 5 of Table A4 at the widths (0.7, 0.45). Parties 0 to 15 cheat. They run the plain code,
pool what their runs hold and keep all messages. The thief then forms the first part of the key by named steps and signs a message that nobody approved. The judge compares this part with
the true one and asks the stock verifier. Each move runs with its rule dropped, and under all rules.
Ideal: hashes, the KEM, identity signatures and samplers (rounded normals). Points and shares are modulo q where the text has p', and the moves read only that the modulus is a prime.
Three moves read the messages of key generation alone. The fourth also needs releases, far more than can run at the widths of a row. There the steps of signing up to the response are ideal:
a nonce comes from the law that the test leaves, at widths too narrow for any test to run. The script checks this law on the test itself at a wider nonce, checks the rule for the error at four widths,
and prints the count for a row. The count holds for one rule of falling and one choice of sets.
"""
import hashlib
import sys
from copy import copy as twin
from functools import cache, lru_cache
from itertools import combinations
from math import log2, sqrt

from numba import njit
from scipy.special import ndtri

import _group_keys_parties as P
import earned_nearer_larger_groups_toy as chain
from _earned_larger_groups import dealer, out_of
from _few import rime
from _group_keys_parties import *

ML = rime("_mldsa")
PS, Q, ZETAS, T, N, SIZE = ML.SETS[87], ML.Q, ML.ZETAS, 17, 25, 5
times, image, centred = ML.times, ML.mat_vec, njit(ML.centred)
C, HOLD = tuple(range(16)), tuple(range(16, 25))
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
ALL = [G for z in range(2, SIZE + 1) for G in combinations(range(N), z)]
DEALER = {G: dealer(G, N) for G in [(i,) for i in range(N)] + ALL}
SENT, DEALT = {}, {}
for G in ALL:
    SENT.setdefault((DEALER[G], out_of(G, N)), []).append(G)
    DEALT.setdefault(DEALER[G], []).append(G)
def above(G): return tuple(sorted(G + tuple(x for x in range(N) if x not in G)[:SIZE - len(G)]))      # the first set of h that holds G


class Whole(Vectors):
    """Vectors of ML-DSA-87, rests with no rounding and no key check."""

    rows = {10: (T, N, SIZE, T)}
    def __init__(a): a.ml, a.q, a.ps, a.rho, a.matrix, a.copy = ML, Q, PS, np.repeat([0.7, 0.45], [a.n1, a.n2]), cache(a.matrix), lru_cache(5000)(a.copy)
    def rest(a, terms, m, over): return sum(float(w) * x for w, x in terms) / 32
    def passes(a, net, rest, row): return True
    def tested(a, rest, row, m): return None


class Plain(World):
    """No table of what follows from what, since the thief computes each value itself."""

    def __init__(n, seed=0, drop=()): super().__init__(seed, drop, Whole())
    def rule(n, parents, child): pass
    def show(n, x): return x


class Quick:
    """The steps of the toy on tables of groups, with the same rules."""

    def groups(s): return ALL
    def deals(s, G): return DEALER[G]
    def between(s, a, b): return SENT.get((a, b), []) if s.net.on("box by receiver") else DEALT.get(a, [])
    def check(s, i): pass

    def secret(s, G):
        if ("seed", G) not in s.memo:
            s.memo["seed", G] = chain.seed(s, G)
        return s.memo["seed", G]

    def root(s, G):
        """The link of a pair."""
        if ("link", G) not in s.memo:
            more = [j for j in range(N) if j not in G]
            s.memo["link", G] = s.net.G(tuple(s.secret(tuple(sorted(G + x))) for z in range(SIZE - 1) for x in combinations(more, z)), "link", s.sid, G)
        return s.memo["link", G]

    def under(s, G): return G if len(G) == 1 or s.net.on("chain rises") else above(G)      # the group whose seed the root reads
    def croot(s, G): return s.net.F(s.secret(s.under(G)), "root", s.sid, G)

    def copy(s, i, Z, W): return s.a.copy(None, s.net.F(s.croot(W), "copy", s.salt, Z, W), s.key.alpha[len(Z)])


class Making(Quick, chain.Chained): pass
class Holding(Quick, chain.Holder): pass
P.Run, P.Host = Making, Holding


def thief(g, guess=lambda pool: {}):
    """A reader on the code of the build. It holds the seeds of the cheaters' runs and the guessed ones, and zeros for the own seeds of holders."""
    x, pool = twin(g.runs[0]), {G: v for c in C for G, v in g.runs[c].seeds.items()}
    x.seeds, x.memo = {(a,): ZERO for a in HOLD} | pool | guess(pool), {}
    return x


def sent_out(a): return next(G for c in C for G in SENT.get((a, c), []) if len(G) == 2)      # a pair that a deals and that sends out a cheater
def own_seeds(pool): return {(a,): pool[sent_out(a)] for a in HOLD}
def pair_seeds(pool): return {G: pool[sent_out(DEALER[G])] for G in combinations(HOLD, 2)}


def by_points(guess):
    """Sixteen points of each holder's polynomial go to cheaters. One link between holders gives a further one, and so the part."""
    def move(g):
        x, s1 = thief(g, guess), sum(g.runs[c].mine[:PS.n1] for c in C)
        for i in HOLD:
            points = {}
            for j in C + (HOLD[HOLD.index(i) - 1],):
                e, v = g.sent[2][i][1][j][0], x.stream(i, j, PS.n1)
                points[j + 1] = v if e is None else (e - v) % Q
            s1 = s1 + through(points, 0, Q)
        return centred(s1)
    return move


@njit
def challenge():
    """c' = c - 1, with 59 signs at the places 1 to 255."""
    c = np.zeros(256, np.int64)
    for at in np.random.permutation(255)[:59]:
        c[1 + at] = 1 - 2 * np.random.randint(0, 2)
    return c


@njit
def released(seed, count, A, t, mine, theirs, centre, dev):
    """Releases on one set. The ideal part draws the summed nonce of its holders, and gives the sum of their responses less the masks toward cheaters, and the sum of their opened points.
    mine is the sum of their weighted shares, and centre that of their rests in steps of 2^-20. The thief adds its own weighted shares, which leaves the nonce plus c' s in both parts."""
    np.random.seed(seed)
    n1, cs, out = len(mine), np.zeros((count, 256), np.int64), np.empty((count, len(dev)), np.int64)
    for k in range(count):
        cs[k] = c = challenge()
        y = np.rint(np.random.randn(len(dev)) * dev - times(c, centre) / 2.0 ** 20).astype(np.int64)
        z, g = (y[:n1] + times(c, mine)) % Q, (image(A, y[:n1], ZETAS) + y[n1:]) % Q
        out[k, :n1] = z = centred(z + times(c, theirs))
        out[k, n1:] = centred(g - image(A, z, ZETAS) + times(c, t))
    return cs, out


def solved(A, t, s2):
    """The first part from rows 1 to 7 of t = A s1 + s2, by seven equations at each place of the transform."""
    right, out = [ML.ntt(x % Q, ZETAS) for x in (t[256:] - s2).reshape(7, 256)], np.zeros((7, 256), np.int64)
    for at in range(256):
        m = [[int(x) for x in A[r + 1, :, at]] + [int(right[r][at])] for r in range(7)]
        for r in range(7):
            m[r:] = sorted(m[r:], key=lambda x: x[r] == 0)
            m[r] = [x * pow(m[r][r], -1, Q) % Q for x in m[r]]
            m = [x if x is m[r] else [(a - x[r] * b) % Q for a, b in zip(x, m[r])] for x in m]
        out[:, at] = [x[7] for x in m]
    return centred(np.concatenate([ML.intt(x, ZETAS) for x in out]))


SETS = [(tuple(i for i in HOLD if i not in HOLD[a:a + 3]), 1) for a in (0, 3, 6)] + [(HOLD, -2)]
SHARE, SPREAD = [sqrt(6)] * 3 + [6], (3 * sqrt(6) + 6) ** 2      # the best split of the releases among these sets, and the variance of the sum in units of V / (59 count)
ROW = np.repeat([28619, 15765, 10186], [PS.n1, 256, PS.n2 - 256]) / 10186      # the deviations of row 14 for V_1, V_W and V_A, over the last


def by_means(var, count, seen):
    """Let d be the key less the rests of the holders of a set, which the mean of its releases gives. On three sets of six holders and on all nine, d1 + d2 + d3 - 2 d4 holds no own copy.
    The thief adds each other copy whose root reads a seed of a cheater. It rounds the rows 1 to 7 of the second part, whose nonces are the narrowest, and solves for the first part."""
    def move(g):
        assert g.p[16].rec or g.load(HOLD)
        x, w, out, A = thief(g), key_of(T, N, SIZE).weights(T), 0, ML.expand_a(PS, g.rec["rho"])
        for no, (B, factor) in enumerate(SETS):
            S = C[:T - len(B)] + B
            for i in B:
                g.p[i].ok.add(S)
                assert (10, S) in g.p[i].tested or g.p[i].keys(row=10, set=S)
            kept = [g.p[i].tested[10, S] for i in B]      # for the ideal part alone
            theirs = sum(g.runs[c].share * weight([j + 1 for j in S], c + 1, 0, Q) % Q for c in S if c in C) % Q
            top, low, n = 0, 0, round(count * SHARE[no] / sum(SHARE))
            for at in range(0, n, 256):
                c, z = released(1000 * no + at // 256, min(256, n - at), A, g.rec["t"], sum(y["share"] for y in kept) % Q, theirs, np.rint(2 ** 20 * sum(y["rest"] for y in kept)).astype(np.int64), ROW * sqrt(var * len(B)))
                c, z = np.fft.fft(c * TWIST.conj()), np.fft.fft(z.reshape(len(z), -1, 256) * TWIST.conj())
                top, low = top + (c.conj()[:, None] * z).sum(0), low + (abs(c) ** 2).sum(0)
            d = (np.fft.ifft(top / low) * TWIST).real.ravel()
            known = sum(float(u) * x.copy(i, Z, W) for i in B for (Z, W), u in x.key.rest(i, S, w).items() if set(x.under(W)) & set(C)) / 32
            out = out + factor * (d + known)
        off = out - g.net.hidden(g.rec["salt"], g.all)      # for the print alone
        seen.append([f(y) for y in (off[:PS.n1], off[PS.n1 + 256:]) for f in (np.std, lambda y: int((abs(y) < .5).sum()))])
        return solved(A, g.rec["t"], np.rint(out[PS.n1 + 256:]).astype(np.int64))
    return move


def forged(rec, s1):
    """A plain signer on the first part alone, with no test that hides it."""
    A, rng, t1 = ML.expand_a(PS, rec["rho"]), np.random.default_rng(1), ML.power2round(rec["t"])[0]
    pk = ML.pk_encode(rec["rho"], t1)
    for _ in range(300):
        y = rng.integers(-PS.gamma1 + 2000, PS.gamma1 - 2000, PS.n1)
        w1 = ML.decompose(PS, ML.mat_vec(A, y % Q, ML.ZETAS))[0]
        ct = hashlib.shake_256(ML.message_hash(pk, b"", b"aim") + ML.w1_encode(PS, w1)).digest(PS.ctilde)
        c = ML.sample_in_ball(PS, ct)
        z = y + times(c, s1)
        x = (ML.mat_vec(A, z % Q, ML.ZETAS) - times(c, t1 << 13)) % Q
        h = ML.decompose(PS, x)[0] != w1
        if abs(z).max() < PS.gamma1 - PS.beta and h.sum() <= PS.omega and (ML.use_hint(PS, h, x) == w1).all():
            return ML.stock_verify(PS, pk, b"", b"aim", ML.sig_encode(PS, ct, z, h))
    return False


@lru_cache(2)
def made(*drop):
    g = Group(Plain(0, drop), (10,), C)
    assert g.generate() and not g.net.refused
    return g


def played(move, *drop):
    """The number of right values in the first part, and the verdict on the forgery."""
    g = made(*drop)
    s1 = move(g)
    return int((s1 == g.net.hidden(g.rec["salt"], g.all)[:PS.n1]).sum()), forged(g.rec, s1)


@njit
def law(x, var, lm, count):
    """The test on the first part, on a rest in steps of 2^-10. Gives the mean of the kept nonces along c' x in units of c' x, and their variance there in units of V."""
    np.random.seed(5)
    total, square, kept = 0.0, 0.0, 0
    while kept < count:
        v, y = times(challenge(), x) / 1024.0, np.rint(np.random.randn(len(x)) * sqrt(var))
        if np.log(np.random.rand()) <= -(y @ v) / var - (v @ v) / var / 2 - lm:
            total, square, kept = total + (y @ v) / (v @ v), square + ((y + v) @ v) ** 2 / (v @ v) / var, kept + 1
    return total / count, square / count


if __name__ == "__main__":
    bad = []
    def check(name, holds): print(("ok   " if holds else "FAIL ") + name, flush=True); bad.extend([] if holds else [name])
    text = lambda a, b: "%d of 1792 values of the first part right, and the forgery %s; under the rule %d, and it %s" % (a[0], "passes" if a[1] else "fails", b[0], "passes" if b[1] else "fails")
    good = lambda a, b: a == (PS.n1, True) and b[0] < 9 and not b[1]
    for rule, guess, name in (("hash in chain", own_seeds, "no hash at a step; the seed of a pair is the own seed of its dealer"), ("set in chain", pair_seeds, "no group in the label; all pairs of a dealer share a seed"),
                              ("box by receiver", lambda pool: {}, "boxes for all receivers; cheaters hold the seeds of all groups")):
        a, b = played(by_points(guess), rule), played(by_points(guess))
        check("%s: %s" % (name, text(a, b)), good(a, b))
    seen, rule = [], lambda var, count: sqrt(SPREAD * var / 59 / count)
    fits = lambda var, count, x: abs(x[0] / ROW[0] / rule(var, count) - 1) < .06 and abs(x[2] / rule(var, count) - 1) < .06
    print("a chain that falls: the root of two to four parties reads the seed of the first set of five that holds them; the rule for the error is (%.0f V / 59 n)^(1/2) on n releases" % SPREAD)
    for var, count in ((16, 2 ** 12), (64, 2 ** 14)):
        a, b = played(by_means(var, count, seen), "chain rises"), played(by_means(var, count, seen))
        check("%d releases at V_A = %d: %s" % (count, var, text(a, b)), good(a, b))
        check("   errors of the means %.3f on the second part and %.3f on the first (rule %.3f and %.3f); under the rule of the chain %.2f and %.2f, with %d and %d values right"
              % (seen[-2][2], seen[-2][0], rule(var, count), ROW[0] * rule(var, count), seen[-1][2], seen[-1][0], seen[-1][3], seen[-1][1]), fits(var, count, seen[-2]))
    a = played(by_means(64, 2 ** 12, seen), "chain rises")
    check("a quarter of these releases leaves the error %.3f (rule %.3f), %d values of the second part are right, and the forgery fails" % (seen[-1][2], rule(64, 2 ** 12), seen[-1][3]), fits(64, 2 ** 12, seen[-1]) and not a[1])
    mean, var = law(np.rint(1024 * made().p[16].tested[10, C[:T - 9] + HOLD]["rest"][:PS.n1]).astype(np.int64), 750.0 ** 2, 2.0, 2 ** 14)
    check("the test itself, at V = 750^2 and ln M = 2: along c' x kept nonces have the mean %.2f c' x and the variance %.2f V, where the law has -1 and 1" % (mean, var), abs(mean + 1) < .06 and abs(var - 1) < .04)
    for name, dev in (("second part (V_A = 10,186^2)", 10186), ("first part (V_1 = 28,619^2)", 28619)):
        need = SPREAD * dev ** 2 / 59 * (2 * ndtri(1 - (1 - 2 ** (-1 / PS.n1)) / 2)) ** 2
        print("scaled to row 14 of proofs/rime-earned.md (D = 115), on these sets: rounding the %s gives the key with chance 1/2 after 2^%.1f releases, or 2^%.1f attempts of each holder"
              % (name, log2(need), log2(115 * need * (2 * sqrt(6) + 6) / sum(SHARE))))
    sys.exit(1 if bad else 0)
