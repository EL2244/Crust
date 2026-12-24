"""A toy of the capped signer with places fixed by a basis: all T parties sign, for a stock ML-DSA-65 verifier.

Run: python3 rime_levers_basis_toy.py [T signatures]   (a few minutes);  python3 rime_levers_basis_toy.py make   writes the stored basis again

Each nonce is drawn by Klein's sampler on a coset, so that PLACES coefficients of its image lie at centres of cells, and a redraw levels the normalisers.
Offsets are sums of two short lattice vectors. The rest is the toy of rime_capped_toy.py. The basis is stored, since reductions differ between processors.
"""
import hashlib
import sys
from math import ceil, log, sqrt
from pathlib import Path

import numpy as np
from numba import njit
from scipy.special import ndtr

import rime_capped_toy as toy
from _rime_capped_parts import CELL, ML, Q, fits, mat_vec, refine, round_all, scores, times, weigh
from _rime_levers_basis import along, best, block, bound, factor, klein, level, lower, mix, nearest, reduce, ripple, seysen, start, valid, weights

ps, Z, H, num, stream, size = toy.ps, toy.Z, toy.H, toy.num, toy.stream, toy.size
PLACES, COLS, S1, SW = 180, 300, 130000, 85000
STORE = Path(__file__).resolve().parent / "_rime_levers_basis"      # the stem of _rime_levers_basis_x.txt and _rime_levers_basis_wrap.txt
RHO = H("rho", 0, n=32); AHAT = ML.expand_a(ps, RHO); A = block([c[:256] for c in ML.columns(AHAT)], PLACES, COLS)
def make():
    w = weights(A, S1 / sqrt(17), SW / sqrt(17)); B = reduce(start(A), w, [(2, 60), (10, 40), (20, 300)]); B = reduce(B, w, [(30, 600), (36, 600)], seg=60)
    store(B)
def store(B): np.savetxt(f"{STORE}_x.txt", B[:, :COLS], "%d"); np.savetxt(f"{STORE}_wrap.txt", (B[:, COLS:] - ML.centred(-16 * (B[:, :COLS] % Q @ A.T % Q))) // Q, "%d")
def load(): x, wrap = (np.loadtxt(f"{STORE}_{part}.txt", np.int64) for part in ("x", "wrap")); return np.hstack([x, ML.centred(-16 * (x % Q @ A.T % Q)) + Q * wrap])


class Sampler:
    """What a party computes from a basis at its variances."""
    def __init__(s, B, v1, vw):
        s.B, s.w = np.ascontiguousarray(B), weights(A, sqrt(v1), sqrt(vw)); s.L, s.q = factor(B * s.w)
        s.to = np.ascontiguousarray(s.q[COLS:] * s.w[COLS:, None]); g = np.diag(s.L)
        s.top, s.bound = np.array([1 + ripple(1 / x) if x > 1 / 3 else 1.0 for x in g]), bound(g)
@njit
def draw(ahat, zetas, v1, L, to, top, B, places, cols, shift):
    """One draw: y, E and the chance to keep."""
    y = np.empty(1280, np.int64)
    for i in range(1280): y[i] = int(np.rint(np.random.normal() * sqrt(v1))) if i >= cols else 0
    p = (-16 * (mat_vec(ahat, y, zetas)[:places] - shift[:places]) + 4190208) % 8380417 - 4190208
    x, keep = klein(L, along(p.astype(np.float64), to), top); v = np.zeros(cols + places, np.int64); v[cols:] = p
    for i in range(len(x)):
        if x[i] != 0: v += int(x[i]) * B[i]
    y[:cols] = v[:cols]
    return y, v[cols:], keep
@njit
def nonces(seed, count, ahat, zetas, v1, va, step, most, n, L, to, top, B, places, cols, level):
    np.random.seed(seed); y, u, k, e = np.empty((count, 1280), np.int64), np.empty((count, 1536), np.int64), np.empty((count, 1536), np.int64), np.empty((count, 1536))
    draws, zero = 0, np.zeros(1536, np.int64)
    for j in range(count):
        while True:
            draws += 1; y[j], E, keep = draw(ahat, zetas, v1, L, to, top, B, places, cols, zero)
            if level and np.random.random() > keep: continue
            u[j] = mat_vec(ahat, y[j], zetas)
            if round_all(u[j, places:], va, step, most, True, k[j, places:], e[j, places:]): break
        k[j, :places], e[j, :places] = n * (E & 15), E / 16
    return y, u, k, e, draws


class Public:
    """Offsets from 2 r short vectors with both signs, (2 r)^2 in all, and the rule for the refined places."""
    def __init__(p, B, sa, sb, m, n, r=32, centred=True):
        p.n, p.step, p.m = n, CELL // n, [round(m * (256 - PLACES) / 256)] + [m] * 5; p.count = sum(p.m)
        w = weights(A, S1, SW); L = factor(B * w)[0]; rows = np.stack([B[i] - mix(nearest(L, L[i].copy(), i), B) for i in range(2 * r)])[:, :COLS]
        u = np.zeros((4 * r, 1280), np.int64); u[:, :COLS] = np.vstack([rows[:r], -rows[:r], rows[r:], -rows[r:]])
        if not centred: u[:] = 0; u[np.arange(4 * r), np.arange(4 * r)] = 1
        p.u, p.r = u, 2 * r; p.o = np.stack([mat_vec(AHAT, x, Z) for x in u])
        p.table = np.concatenate([(((p.o[:p.r, PLACES:] + b[PLACES:]) % Q + p.step // 2) // p.step % n).astype(np.uint8) for b in p.o[p.r:]])
        score, p.far = scores(sa, sb, p.count * 1536 / (1536 - PLACES), n); p.J = len(p.table); p.score, p.s0 = np.tile(score, 2).astype(np.int32), level(score, 4 / p.J, 1536 - PLACES)
    def steer(p, low): return best(low[PLACES:], p.table, p.score)[0]
    def offset(p, e): a, b = e % p.r, p.r + e // p.r; return p.u[a] + p.u[b], (p.o[a] + p.o[b]) % Q
    def places(p, low, e, ties):
        if not 0 <= e < p.J: return None
        x = low[PLACES:] + p.table[e]
        if p.score[x].sum() > p.s0: return None
        key = np.concatenate([np.full(PLACES, 1 << 60), p.far[x % p.n] * 2**32 + ties[PLACES:]]).reshape(6, 256)
        return np.sort(np.concatenate([256 * r + np.argsort(key[r])[:p.m[r]] for r in range(6)]))


def rate(B, s1, sa, sb, sw, m, n, r, trials, centred=True):
    """The chance that the hints fit, exact over the hidden noise, and the chance that z fits beside the named offset."""
    rng, pub, out, zs = np.random.default_rng(sa + sb + m), Public(B, sa, sb, m, n, r, centred), [], []
    for t in range(trials):
        low = rng.integers(0, n, 1536).astype(np.uint8); low[:PLACES] = 0; e = pub.steer(low); I = pub.places(low, e, rng.integers(0, 2**32, 1536))
        if I is None: continue
        u, o = pub.offset(e); a, dev = low * float(pub.step) + o, np.full(1536, float(sa)); a[I] += rng.normal(size=len(I)) * sqrt(sa * sa - sb * sb); dev[I], dev[:PLACES] = sb, sw
        out.append(fits((a + CELL / 2) % CELL - CELL / 2 + times(ML.sample_in_ball(ps, rng.bytes(48)), rng.integers(-4095, 4097, 1536)), dev))
        zs.append(np.prod(ndtr((524092 - u) / s1) - ndtr((-524092 - u) / s1)))
    width = (1536 / ((1536 - PLACES - pub.count) / sa**2 + pub.count / sb**2 + PLACES / sw**2)) ** 0.5
    return pub.count, width, np.mean(out), np.std(out) / sqrt(len(out)), np.mean(zs), (1 - 2 * ndtr(-524092 / s1)) ** 1280, len(out) / trials


# T: first width, coarse, fine, refined places in a full row, steps of a cell, ratio of grids, modulus of a refinement, widths left, shares left untested, M, K, slots
ROWS = {9: (124000, 40000, 17000, 40, 24, 4, 62, (5.19, 1.72), (0.533, 0.334), 1.201, 3, 2),
        13: (127000, 40000, 19000, 34, 31, 4, 77, (5.28, 1.75), (0.342, 0.226), 1.267, 10, 4),
        17: (127000, 42000, 20000, 48, 32, 4, 84, (5.19, 1.72), (0.522, 0.358), 1.265, 25, 4)}


class Group(toy.Group):
    def __init__(g, T, B, r=32, own=None):
        s1, sa, sb, m, g.n, g.r, g.nd, left, x, g.M, g.K, g.slots = ROWS[T]
        g.T, g.closed, g.v1, g.va, g.vb, g.vw, g.x = T, True, s1 * s1 / T, sa * sa / T, sb * sb / T, SW * SW / T, np.repeat(x, [1280, 1536])
        g.step = CELL // g.n; g.fine = g.step // g.r; w = np.empty(17); g.most = weigh(9.0 * g.step, g.va, g.step, w)[1]
        eta = 0.75 * g.vb * (g.va - g.vb) / (g.va - g.vb / 4); g.most2 = weigh(9.0 * g.fine, eta, g.fine, w)[1] * sqrt(g.vb * (g.va - g.vb) / g.va / eta)
        g.ahat, g.pub = AHAT, Public(B, sa, sb, m, g.n, r); g.nb, g.s = g.pub.count, Sampler(B if own is None else own, g.v1, g.vw); g.lowered = Sampler(B, .75 * g.v1, g.vw - g.vb / 4)
        dev = np.repeat(np.array(left) / np.sqrt(1 - np.array(x)), [1280, 1536])
        g.e = [np.rint(1024 * dev * np.random.default_rng(num(H("piece", T, i))).normal(size=2816)).astype(np.int64) for i in range(T)]
        g.t = [(mat_vec(AHAT, e[:1280] >> 10, Z) + (e[1280:] >> 10)) % Q for e in g.e]
        g.t1, _ = ML.power2round(sum(g.t) % Q); g.pk = ML.pk_encode(RHO, g.t1); g.gid = H("group", g.pk, T, hashlib.shake_256(B.tobytes()).digest(64)); g.parties = [Party(g, i) for i in range(T)]
    def pads(g, which, i, sd):
        p = toy.Group.pads(g, which, i, sd)
        if which == 1: p[:, :PLACES] = 0
        return p
    def draw(g, seed, count, level=True): s = g.s; return nonces(seed, count, AHAT, Z, g.v1, g.va, g.step, g.most, g.n, s.L, s.to, s.top, s.B, PLACES, COLS, level)
    def var(g, I): v = np.repeat([g.v1, g.vw, g.va], [1280, PLACES, 1536 - PLACES]); v[1280 + I] = g.vb; return v


class Party(toy.Party):
    def commit(p):
        g = p.g; p.count += 1; p.tk = H("token", g.gid, p.i, H("fresh bytes", p.i, p.count, n=48)); p.sd = [H("seed", w, p.tk, n=48) for w in (1, 2)]
        p.y, p.u, p.k, p.err, n = g.draw(num(H("nonce", p.tk)), g.K); p.draws += n
        p.cm = tuple(H("commit", w + 1, g.gid, p.i, s) for w, s in enumerate(p.sd)); p.stage = "open"; p.sent += 128 + size((1536 - PLACES) * g.K, 16 * g.n) + PLACES * g.K // 2
        return p.cm, (p.k + g.pads(1, p.i, p.sd[0]) + g.n * g.pads(2, p.i, p.sd[1])[0]) % (16 * g.n)
    def sign(p, sds):
        g = p.g; p.step("sign", "dead"); p.flags = set(); assert len(sds) == g.T and all(H("commit", 2, g.gid, i, s) == p.cms[i][1] for i, s in enumerate(sds))
        p.ch = g.challenges(p.mu, p.low, p.fine, sds, p.sets, p.named, p.live); p.flags, p.used = set(), set(); coin = np.random.default_rng(num(H("coin", p.tk, sds)))
        for j, (w1, ct, c) in p.ch.items():
            var, y, v = g.var(p.sets[j]), np.concatenate([p.y[j], p.err[j]]), (1 - g.x) * times(c, g.e[p.i]) / 1024
            if log(coin.random()) <= -(y * v / var).sum() - (v * v / var).sum() / 2 - log(g.M): p.flags.add(j)
        p.sent += ceil(g.K / 8); p.stage = "respond"
        return p.flags
    def respond(p, j):
        g = p.g; assert p.stage == "respond" and j in p.flags and j % g.slots not in p.used; p.used.add(j % g.slots); p.sent += 3040
        z = p.y[j] + times(p.ch[j][2], g.e[p.i][:1280] >> 10); assert abs(z).max() < 2**18; return z


def sign(g, msg, L):
    P = g.parties
    while True:
        sw, sds, low, named, fines, live, fine = toy.ahead(g); sd2 = [p.reveal(msg, live, fine) for p in P]; good = set.intersection(*[p.sign(sd2) for p in P])
        L["rounds"] += 2; L["live"] += len(P[0].ch); L["pass"] += len(good)
        for j in sorted({j % g.slots: j for j in sorted(good, reverse=True)}.values()):
            zs = [p.respond(j) for p in P]; w1, ct, c = P[0].ch[j]; L["rounds"] += 1; L["asked"] += 1; L["seen"].append((c, zs[0]))
            r = (mat_vec(AHAT, sum(zs) + g.pub.offset(named[j])[0], Z) - times(c, g.t1 << 13)) % Q; L["hints"] += (ML.decompose(ps, r)[0] != w1)[:PLACES].sum()
            sig = toy.combine(g, w1, ct, c, sum(zs) + g.pub.offset(named[j])[0])
            if sig: return sig
def one_party(g, count=1200, tests=300):
    rng = np.random.default_rng(5); y, u, k, err, _ = g.draw(3, count); w = np.empty((count, 2816))
    for j in range(count):
        I = np.concatenate([256 * r + (PLACES if r == 0 else 0) + rng.choice(256 - (PLACES if r == 0 else 0), m, replace=False) for r, m in enumerate(g.pub.m)]); w[j] = 1 / g.var(I)
        refine(j, u[j], k[j], err[j], I, g.va, g.vb, g.fine, g.r, g.most2)
    full = np.stack([times(ML.sample_in_ball(ps, rng.bytes(48)), g.e[0]) / 1024 for _ in range(tests)]); v = full * (1 - g.x); yw = np.hstack([y, err]) * w
    keep = np.minimum(1, np.exp(-yw @ v.T - w @ (v * v).T / 2) / g.M); along, energy, aim = yw @ full.T + w @ (full * full).T, w @ (full * full).T, w @ (full * full * g.x).T
    true = ((16 * u[:, :PLACES] + np.rint(16 * err[:, :PLACES]).astype(np.int64)) % Q == 0).all(); top = np.bincount(k[:, :PLACES].ravel() // g.n, minlength=16) * 16 / (count * PLACES)
    return keep.mean() * g.M, (keep * along).sum() / (keep * energy).sum(), along.sum() / energy.sum(), aim.sum() / energy.sum(), true, y[:, :COLS].std() / sqrt(g.v1), err[:, :PLACES].std() / sqrt(g.vw), abs(top - 1).max()
def cosine(g, level, count=1500):
    """The mean of cos(2 pi x) over the coordinates x along the 20 longest Gram-Schmidt vectors, and its value for an exact Gaussian."""
    y, u, k, err, _ = g.draw(11, count, level); v = np.hstack([y[:, :COLS], 16 * err[:, :PLACES]]) * g.s.w; q_, b = g.s.q, np.diag(g.s.L); at = np.argsort(-b)[:20]
    return np.cos(2 * np.pi * (v @ q_)[:, at] / b[at]).mean(), np.exp(-2 * np.pi**2 / b[at]**2).mean()
def sublattice(B, hostile, D=1024):
    """A file whose last rows are multiplied by D. The coefficients of y that only these rows touch become multiples of D, so responses show c s_1 there."""
    free = [t for t in range(COLS) if np.nonzero(B[:, t])[0].min() >= len(B) - 40]; first = min(np.nonzero(B[:, t])[0].min() for t in free); C = B.copy()
    if hostile: C[first:] *= D; seysen(lower(C, weights(A, S1, SW)), C)
    g = Group(9, B, own=C); rng = np.random.default_rng(2); y = g.draw(4, 60)[0]; s = g.e[0][:1280] >> 10; rows, rhs, at = [], [], [t for t in free if t >= 256]
    for j in range(60):
        c = ML.sample_in_ball(ps, rng.bytes(48)); z = y[j] + times(c, s); Cm = np.stack([times(c, r) for r in np.eye(256, dtype=np.int64)], 1)
        rows += [Cm[t - 256] for t in at]; rhs += [(z[t] + D // 2) % D - D // 2 for t in at]
    got = np.rint(np.linalg.lstsq(np.array(rows, float), np.array(rhs, float), rcond=None)[0])
    return valid(A, C, g.s.w), g.s.bound, len(at), (got == s[256:512]).mean()
def singular(B, w):
    """Three singular files: a sublattice with one row at zero, a copied row, and a copied row beside doubled rows that bring the rounded determinant back to q^places."""
    a, b = B.copy(), B.copy(); a[-40:] *= 1024; a[100] = 0; b[100] = b[3]; c = b.copy()
    c[-round((PLACES * log(Q) + np.log(w).sum() - np.log(np.diag(lower(b, w))).sum()) / log(2)):] *= 2
    return a, b, c
def installs(B, T, row=None):
    """The signer's tests among T signers, in floating point: lattice, determinant and least length; the floors on the chance to keep; the bounds on the inverse, the coefficients mu and the lengths. Then the two values of the floors."""
    s1, sa, sb, _, n = ROWS[row or T][:5]; v1, va, vb, vw, step = s1 * s1 / T, sa * sa / T, sb * sb / T, SW * SW / T, CELL // n
    ws = [weights(A, sqrt(x), sqrt(y)) for x, y in ((v1, vw), (.75 * v1, vw - vb / 4))]
    if not all(valid(A, B, w) for w in ws): return (False, None, None), None
    Ls = [lower(B, w) for w in ws]; kept = [(16 * n * step / Q / (1 + ripple(sqrt(a) / step))) ** (1536 - PLACES) / bound(np.diag(L)) for a, L in zip((va, va - vb / 4), Ls)]
    small = abs(np.linalg.inv(B.astype(float))).sum(0).max() <= 2**36 and all(abs(L / np.diag(L)).max() <= 2**8 and np.diag(L).max() <= 4 for L in Ls)
    return (True, kept[0] >= 0.06 and kept[1] >= 2**-8, bool(small)), kept
def late(B, after, sessions=8, bits=8):
    """The coordinator wants a challenge hash with chosen first bits. It names the offset before or after the top bits of party 0 open."""
    g = Group(9, B); hits = total = 0
    for _ in range(sessions):
        sw, sds, low, named, fines, live, fine = toy.ahead(g); P = g.parties; sd2 = [p.reveal(b"m", live, fine) for p in P]; pads = [g.pads(2, i, s) for i, s in enumerate(sd2)]
        for j in live[:2]:
            d = fine[j] - sum(x[1][j] for x in pads); true = (low[j] - g.n * sum(x[0][j] for x in pads)) % (16 * g.n); seen = true if after else (low[j] - g.n * sum(x[0][j] for x in pads[1:])) % (16 * g.n)
            first = lambda idx, e: hashlib.shake_256(P[0].mu + ML.w1_encode(ps, g.high(idx, d, P[0].sets[j], e))).digest(1)[0] >> (8 - bits)
            e = next((e for e in range(4096) if first(seen, e) == 0), 0); hits += first(true, e) == 0; total += 1
    return hits, total


if __name__ == "__main__":
    if sys.argv[1:] == ["make"]: make(); sys.exit(0)
    ok, B = [], load()
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    w = weights(A, S1 / sqrt(17), SW / sqrt(17)); L = lower(B, w); g_ = np.diag(L); inv = abs(np.linalg.inv(B * w) * w[:, None]).sum(0).max()
    print("%d places on %d columns: longest %.2f and shortest 2^%.1f Gram-Schmidt length at 17 signers; column sums of the inverse under 2^%d; entries under 2^%d; coefficients mu under 2^%d" % (PLACES, COLS, g_.max(), np.log2(g_.min()), ceil(np.log2(inv)), ceil(np.log2(abs(B).max())), ceil(np.log2(abs(L / g_).max()))))
    got = [installs(B, T) for T in ROWS]; far = B.copy(); far[-1] += 4096 * B[0]
    check("the stored basis passes the tests at 9, 13 and 17 signers, with %.3f, %.3f, %.3f against 0.06 and 2^%.1f, 2^%.1f, 2^%.1f against 2^-8 for the chance to keep" % (*(x[1][0] for x in got), *(np.log2(x[1][1]) for x in got)), all(all(x[0]) for x in got))
    check("the same tests refuse the basis before reduction by the floors and the size bounds, the stored one among 25 signers by the floors, and one with a row moved along the first by the size bounds (seen to fail)",
          [installs(*x)[0] for x in ((start(A), 17), (B, 25, 17), (far, 17))] == [(True, False, False), (True, False, True), (True, True, False)])
    s0, s1, s2 = singular(B, w)
    check("three singular files are refused; two pass the upper bound on the determinant alone, and the third passes both bounds with no least length (seen to fail)",
          not any(valid(A, x, w) or installs(x, 17)[0][0] for x in (s0, s1, s2)) and not any(valid(A, x, w, least=0) for x in (s0, s1)) and all(valid(A, x, w, (0, 1.5), 0) for x in (s0, s1)) and valid(A, s2, w, least=0))
    print("first, coarse, fine and wide width, steps of a cell, offsets: refined places, harmonic width, rate of hints, error; rate of z with and without the offset; share with an offset")
    for s1, sa, sb, sw, m, n, r, k in ((124000, 40000, 17000, 85000, 40, 24, 32, 100), (127000, 42000, 20000, 85000, 48, 32, 32, 100), (127000, 44000, 19000, 70000, 40, 33, 32, 100), (127000, 44000, 19000, 85000, 40, 33, 32, 100),
                                        (130000, 46000, 21000, 85000, 48, 33, 32, 100), (130000, 50000, 22000, 85000, 48, 33, 32, 100), (127000, 44000, 19000, 85000, 40, 33, 128, 40), (130000, 50000, 22000, 85000, 48, 33, 128, 40)):
        print("  %d, %d, %d, %d, %d, %d: %d, %d, %.2f, %.3f; %.3f, %.3f; %.2f" % (s1, sa, sb, sw, n, 4 * r * r, *rate(B, s1, sa, sb, sw, m, n, r, k)), flush=True)
    a, b = rate(B, 130000, 42000, 18000, SW, 34, 33, 32, 60)[2], rate(B, 130000, 42000, 18000, SW, 34, 33, 32, 60, False)[2]
    check("hints fit with chance %.2f; with offsets that are not centred %.3f (seen to fail)" % (a, b), a > 0.6 and b < 0.05)
    for T, count in ([(int(sys.argv[1]), int(sys.argv[2]))] if len(sys.argv) > 2 else [(9, 60), (13, 12), (17, 4)]):
        g = Group(T, B); L = dict(rounds=0, live=0, asked=0, hints=0, seen=[], **{"pass": 0}); good = 0
        for m in range(count): msg = b"message %d" % m; good += ML.stock_verify(ps, g.pk, b"", msg, sign(g, msg, L))
        p = g.parties[0]; per = 224 + size((1536 - PLACES) * g.K, 16 * g.n) + PLACES * g.K // 2 + size(g.nb * g.K, g.nd) + 2 * ceil(g.K / 8)
        print("%d of %d: %.1f kB, %.1f attempts and %.1f rounds after the message per signature; %d B per attempt; %.2f draws per nonce; bounds on the sampler's normalisers %.2f, lowered %.2f; live %.3f; all pass %.4f (M^-T %.4f); combined %d of %d; %.2f hints on the fixed places"
              % (T, T, max(x.sent for x in g.parties) / count / 1e3, p.opened / count, L["rounds"] / count, per / g.K, p.draws / p.opened, g.s.bound, g.lowered.bound, L["live"] / p.opened, L["pass"] / L["live"], g.M**-T, count, L["asked"], L["hints"] / L["asked"]))
        check("the stock verifier accepts %d of %d" % (good, count), good == count)
    if len(sys.argv) > 2: sys.exit(0 if all(ok) else 1)
    r, left, bare, aim, true, d1, dw, flat = one_party(g)
    check("one party: accept rate times M %.3f; share of the shift left %.2f (%.2f wanted), with no test %.2f (seen to fail)" % (r, left, aim, bare), abs(r - 1) < 0.012 and abs(left - aim) < 0.12 and bare - aim > 0.3)
    check("points lie at centres; deviations over their targets %.3f and %.3f; top bits within %.3f of uniform" % (d1, dw, flat), true and abs(d1 - 1) < 0.01 and abs(dw - 1) < 0.01 and flat < 0.04)
    (a, want), (b, _) = cosine(g, True), cosine(g, False)
    check("mean cosine %.3f with the redraw (%.3f wanted), %.3f without (seen to fail)" % (a, want, b), abs(a - want) < 0.012 and want - b > 0.02)
    (v0, n0, c0, f0), (v1, n1, c1, f1) = sublattice(B, False), sublattice(B, True)
    check("a sublattice of the same bound (%.2f against %.2f): 60 responses, %d coefficients each, give %.2f of a polynomial of the key part, and the test of the determinant refuses it; a true file gives %.2f" % (n1, n0, c1, f1, f0), f1 == 1 and not v1 and v0 and f0 < 0.2)
    (h0, t0), (h1, t1) = late(B, False), late(B, True)
    check("eight chosen bits of the challenge hash: %d of %d if the offset is named before the top bits open, %d of %d after (seen to fail)" % (h0, t0, h1, t1), h0 <= 1 and h1 == t1)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
