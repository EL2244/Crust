"""Signers on cores (proofs/cores.md, proofs/cores-joined.md): a cut that shows its side gives a polynomial of s2.

Run:  python3 cores_cut_toy.py        (numpy, scipy and cryptography, about three minutes)

A core has a lift in a range of length q, and the start of this range is the cut. The adders are exact sums of indices, and no pad, tag or check is played.
Part 1, local tests, one row: psi' = x - 8c(2 s2 + 1). The coordinator sees psi', w1, c, J and, in step 8, the dithers. These fix the lift of psi', so the side of the cut. It knows no summand.
  Play A drops the rule that J lies on the grid of the kept places, so the cut moves into the window and passing openings show it.
  Play B drops the test of the window before the dithers show, so refused openings show the cut where it lies.
  Only places near the cut tell anything. They are sampled directly, by the choice of one summand, and the rule places = 256 * 1200 / q for each opening turns them into openings.
  Play A has 13 dealers at b = 18, and play B has 14 at b = 19. Up to these sizes the two are one computation.
Part 2, Nunatak, play A at full size on one line of 13 summands: 12 cheaters know 12 of them, and read the side from a release. The script measures the rate of bounds on c s2,
  and a linear program solves bounds that are sampled at this rate.
"""
import sys
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, minimize
from scipy.special import log_ndtr
from nunatak_cores_toy import *

bad = []
def check(text, good): print("ok  " if good else "FAIL", text, flush=True); bad.extend([] if good else [text])
NEAR = 600


def opened(dealers, b, delta, x, s, rnd):
    """Openings at places whose residue before the challenge is x. It gives what the coordinator sees."""
    n = len(x); J = (rnd.integers(0, 1 << R2, n) << (R - R2)) + delta
    xi = rnd.integers(0, Q, (dealers, n)); xi[-1] = (x - 16 * CELL * J - xi[:-1].sum(0)) % Q
    top = ((((-xi) % 16) << b) + (enc(xi) >> (23 - b))).sum(0) % (1 << (b + 4)) >> (b + 4 - R2)
    u = rnd.integers(0, 16, (dealers, n)).sum(0); w1 = (((top + (J >> (R - R2))) >> (R2 - 4)) + u) % 16
    c = np.zeros((n, 256), np.int8)
    np.put_along_axis(c, np.argsort(rnd.random((n, 256)), axis=1)[:, :TAU], rnd.choice([-1, 1], (n, TAU)).astype(np.int8), axis=1)
    return dict(psi=(x - 8 * (c @ s)) % Q, w1=w1, u=u, c=c, J=J)


def sides(v, at):
    """The distance of psi' from the residue at, and the side: 1 if psi' + 8c(2 s2 + 1) lies above the cut. It follows from the lift of psi' less q w1, which its residues modulo q and 16 give."""
    low = (v["u"] - 8 * v["c"].sum(1)) % 16
    lift = centre(v["psi"] + Q * ((low - v["psi"]) % 16) - Q * v["w1"] - at, 16 * Q)
    return centre(v["psi"] - at) + v["J"] / 2 ** (R - 4), np.where(np.abs(lift) < Q // 2, 1, -1)


def fit(a, side, c, mean, dev):
    c = c.astype(np.float32)
    def cost(p):
        u = side * (a + 8 * (c @ p[:256].astype(np.float32)) - p[256]) / dev; l = log_ndtr(u); g = np.exp(-u * u / 2 - l) / np.sqrt(2 * np.pi) * side / dev
        return -l.sum(), -np.r_[8 * (g.astype(np.float32) @ c), -g.sum()].astype(float)
    p = minimize(cost, np.r_[np.zeros(256), mean], jac=True, method="L-BFGS-B", options=dict(maxiter=3000)).x
    return np.clip(2 * np.round((p[:256] - 1) / 2) + 1, -7, 7)


def local(name, dealers, b, delta, at, counts, seed, shown=True):
    """Entries of 2 s2 + 1 that the fit finds, for each count of openings (as a power of two)."""
    rnd = np.random.default_rng(seed); s = 2 * rnd.integers(-4, 4, 256) + 1; kap = 1 << (23 - b); mean = (dealers - 1) * kap / 2
    need = [round(2 ** e * 256 * 2 * NEAR / Q) for e in counts]; got = []
    while sum(len(g[0]) for g in got) < need[-1]:
        v = opened(dealers, b, delta, (at + rnd.integers(-4000, 4000, 100000)) % Q, s, rnd)
        if not shown: v["u"] = rnd.integers(0, 16, len(v["u"]))
        a, side = sides(v, at); keep = np.abs(centre(v["psi"] - at) - mean) < NEAR; got.append((a[keep], side[keep], v["c"][keep]))
    a, side, c = (np.concatenate(x) for x in zip(*got))
    right = [int((fit(a[:n], side[:n], c[:n], mean, kap * (dealers / 12) ** .5) == s).sum()) for n in need]
    print(f"     {name}, key {seed}: " + ", ".join(f"{r} of 256 from 2^{e} openings" for r, e in zip(right, counts)) + f"; places read as below the cut {(side < 0).mean():.2f}", flush=True)
    return right


def rule(e):
    rnd = np.random.default_rng(e); s = 2 * rnd.integers(-4, 4, 256) + 1; n = 0
    for _ in range(2 ** e // 256): n += int((np.abs(centre(opened(13, 18, 1, rnd.integers(0, Q, 65536), s, rnd)["psi"] - 16 * CELL) - 192) < NEAR).sum())
    return n, 2 ** e * 256 * 2 * NEAR / Q


print("Part 1, local tests")
for e in (11, 13):
    n, want = rule(e); check(f"places near the cut in 2^{e} whole openings: {n}, by the rule {want:.0f}", abs(n - want) < 4 * want ** .5)
A = [local("A, J off the grid, 13 dealers, b = 18", 13, 18, 1, 16 * CELL, (18, 19, 19.5), k) for k in range(1, 7)]
check("A: the fit misses entries at 2^18 passing openings, at most one at 2^19 and none at 2^19.5", all(r[0] < 255 <= r[1] and r[2] == 256 for r in A))
check("control, J on the grid, the same places: the fit finds little", local("J on the grid", 13, 18, 0, 16 * CELL, (19.5,), 1)[0] < 64)
B = [local("B, dithers before the test, 14 dealers, b = 19", 14, 19, 0, 0, (17.5, 18.5), k) for k in range(1, 7)]
check("B: the fit misses entries at 2^17.5 openings and none at 2^18.5", all(r[1] == 256 > r[0] for r in B))
check("control, dithers of refused openings stay hidden: the fit finds little", local("dithers hidden", 14, 19, 0, 0, (18.5,), 1, shown=False)[0] < 64)


def released(low, count, b=18):
    """Attempts up to count releases, with the low bits low in J. It gives attempts, false lifts, bounds near the cut and bounds that the key breaks."""
    kap = 1 << (23 - b); up, down = int(np.ceil(T * kap - Q / 2 ** b)), T + 16; A, s1, s2, t, t1, t0, pk = keygen(); mu = message_rep(pk, b"x"); att = rel = false = near = broken = 0
    while rel < count:
        n = nonce(); xi = rng.integers(0, Q, (T, K, 256)); a = (-xi) % 16; idx = (a << b) + (enc(xi) >> (23 - b)); X = Q * a + xi
        m, m2, u2 = rng.integers(-4, 5, (T, L, 256)), rng.integers(-4, 5, (T, K, 256)), rng.integers(0, 16, (T, K, 256))
        y = ((n["xi"] + n["g"] - n["u"].sum(0)) * inv(8) - G - m.sum(0)) % Q; w = (intt(mat(A, ntt(y))) + m2.sum(0)) % Q
        d = rng.integers(0, Q, (T, K, 256)); d[0] = (w + (u2.sum(0) - xi.sum(0)) * inv(16) - d[1:].sum(0)) % Q
        if (d == Q - 1).any(): continue
        J = ((d // CELL).sum(0) + (1 << (R - 5)) + T // 2 + 2 - low) % (1 << R) >> (R - R2) << (R - R2) | low
        w1 = (((idx.sum(0) >> (b - R2 + 4)) + (J >> (R - R2)) >> (R2 - 4)) + u2.sum(0)) % 16
        att += 1; c = sample_in_ball(challenge(mu, w1)); cs2 = mul(c, s2); x = (xi.sum(0) + 16 * CELL * J) % Q; p2 = (x - 16 * cs2) % Q
        v = (p2 + w1 - 8 * G) // 16 + mul(c, t0); psi = (n["xi"] + 8 * mul(c, s1)) % Q
        if not ((p2 >= up + 16 * BETA) & (p2 < Q - down - 16 * BETA)).all() or ((v > G2) | (v <= -G2)).sum() > OMEGA: continue
        if not ((psi >= LO + 8 * BETA) & (psi < Q - UP - 8 * BETA)).all(): continue
        rel += 1; z = (psi + n["g"] - n["u"].sum(0)) // 8 - G - m.sum(0)
        # The cheaters lack the low mask of signer 0, the low part of its term and its dither. The arc of psi' follows all the same.
        known = (intt(mat(A, ntt(z))) - mul(c, t) + m2[1:].sum(0) - d[1:].sum(0) - d[0] // CELL * CELL + CELL * J) % Q
        arc = np.abs(np.stack([centre(Q * k + p2 - 16 * known, 16 * Q) for k in range(16)]) + 8 * CELL).argmin(0); below = (arc - w1) % 16 == 1
        # The gaps of the cheaters' summands move the cut by a known amount, and the hidden summand fills its cells, so the cut is sharp.
        cut = 16 * CELL * low + (X[1:] - idx[1:] * (Q / 2 ** b)).sum(0) - (J - low) / 2 ** (R - 4); th = (cut - p2) / 16
        false += int((centre(X.sum(0) + 16 * CELL * J + Q * (u2.sum(0) - w1), 16 * Q) != x).sum()); near += int((np.abs(th) < 45).sum())
        broken += int(((np.abs(th) < 45) & np.where(below, cs2 > th + .2, cs2 < th - .2)).sum())
    return att, false, near, broken


def solved(count, seed):
    rnd = np.random.default_rng(seed); s = rnd.integers(-4, 5, 256); cols = np.argsort(rnd.random((count, 256)), axis=1)[:, :TAU]; sign = rnd.choice([-1, 1], (count, TAU))
    th = rnd.uniform(-45, 45, count); below = (sign * s[cols]).sum(1) < th; d = np.where(below, 1, -1)
    rows = sp.csr_matrix(((sign * d[:, None]).ravel(), cols.ravel(), np.arange(0, TAU * count + 1, TAU)), shape=(count, 256))
    ends = np.where(below, np.floor(th + .2), -np.ceil(th - .2)) + .5
    r = linprog(np.r_[np.zeros(256), -1], A_ub=sp.hstack([rows, np.ones((count, 1))]).tocsr(), b_ub=ends, bounds=[(-4, 4)] * 256 + [(None, None)], method="highs-ipm")
    return int((np.rint(r.x[:256]) == s).sum())


print("Part 2, Nunatak")
att, false, near, broken = released(1, 300); rate = near / att
check(f"J off the grid: {att} attempts, 300 releases, {false} false lifts, {near} bounds ({rate:.3f} an attempt), {broken} broken by the key", near > 40 and broken == 0)
att, false, near, broken = released(0, 100)
check(f"control, J on the grid: {att} attempts, 100 releases, {false} false lifts, {near} bounds", false == near == 0)
got = {e: [solved(round(rate / 6 * 2 ** e), k) for k in (1, 2)] for e in (20, 21)}
for e in got: print(f"     bounds of 2^{e} attempts ({round(rate / 6 * 2 ** e)} on a polynomial): {got[e][0]} and {got[e][1]} of 256")
check("the program misses entries on the bounds of 2^20 attempts and none on those of 2^21", min(got[21]) == 256 > max(got[20]))
sys.exit(bool(bad))
