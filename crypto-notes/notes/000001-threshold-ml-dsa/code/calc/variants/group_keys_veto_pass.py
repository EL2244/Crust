"""The pass of the format beside a key at the bound of the tied form, and after restarts that pick t0, on rows 12 to 14 (proofs/glaze-group-keys.md, limit 1).

Run: python3 group_keys_veto_pass.py   (about nine minutes on four cores)
An attempt is steered by the rule of specs/glaze.md, section 8, on ML-DSA-87 with cells of 11 bits, uniform columns of A, uniform cells and fresh challenges. Its chance
to pass is then summed exactly over the hidden noise. All cases share columns, cells and challenges, so their differences have small errors. 1. A vector of norm 15,000,
the bound of Proposition 9, is added to the key in six shapes, under a new t0 for each attempt. 2. Runs give uniform vectors t0, and the cheaters keep the longest of 16,
1,000 or 2^20, the cap on runs. With a vector e in the key they keep the run with the longest t0 - e. This case lets each run pass the size test, which a vector at
the bound passes with chance under 2^-40, so it is an upper figure. 3. How much of the spread of the pass over keys the length of t0 explains on row 12, and whether the
matrix adds to it. Ideal: the noise is normal on the reals at the row's total deviations, and t0 is uniform. An honest key less its rests widens the noise by under
0.01% and is left out. Errors of 1 and 2 are standard errors over 64 matrices, each with 250 attempts and its own 2^20 runs.
Controls: the stored pass of glaze_format_87.py on Glaze's row for 17 of 25, twelve times the bound, and the shortest t0 of 1,000, which must raise the pass.
"""
import os
from math import isqrt, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from numba import njit

os.environ["GLAZE_SET"] = "87"
from _group_keys_rows import ROWS, format_pass
from glaze_format import BETA, CELL, CELLS, G2, K, L, OMEGA, Q, ROWS87, TAU, beyond, challenge, rot

BOUND, CAP, MATRICES, ATTEMPTS = 15000, 2 ** 20, 64, 250
SHAPES = ("spread", "one polynomial", "one root", "one root in all rows", "one entry", "first part")
CASES = ("honest", *SHAPES, "long", "16", "1,000", "cap", "cap, spread", "cap, one entry", "shortest")


@njit
def times(c, v):
    wide, out = np.concatenate((-v, v), axis=1), np.zeros_like(v)
    for e in range(256):
        if c[e] != 0:
            for r in range(v.shape[0]):
                for k in range(256):
                    out[r, k] += c[e] * wide[r, 256 + k - e]
    return out


@njit
def low_bits(stream, run, out):
    """The vector t0 of a run: 2,048 values of 13 bits from a counter under SplitMix64."""
    for w in range(64 * K):
        x = (np.uint64(stream) * np.uint64(2 ** 40) + np.uint64(run) * np.uint64(512) + np.uint64(w)) * np.uint64(0x9E3779B97F4A7C15)
        x = (x ^ (x >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
        x = (x ^ (x >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
        x ^= x >> np.uint64(31)
        for j in range(4):
            out[j * 64 * K + w] = np.int64(x >> np.uint64(16 * j) & np.uint64(8191)) - 4095


@njit
def kept(stream, first, runs, e, sign):
    """For each line of e, the t0 among these runs with the largest sign |t0 - e|^2. The lines are rounded to integers for this choice."""
    t, best, at = np.empty(256 * K, np.int64), np.full(len(e), -(1 << 62)), np.zeros(len(e), np.int64)
    for run in range(first, first + runs):
        low_bits(stream, run, t)
        for a in range(len(e)):
            s = 0
            for j in range(256 * K):
                s += (t[j] - e[a, j]) * (t[j] - e[a, j])
            if sign * s > best[a]:
                best[a], at[a] = sign * s, run
    out = np.empty((len(e), 256 * K), np.int64)
    for a in range(len(e)):
        low_bits(stream, at[a], out[a])
    return out.reshape(len(e), K, 256)


@njit
def columns(seed):
    """The first two columns of a matrix, with the phases that Steer reads."""
    np.random.seed(seed)
    a0, a1 = np.random.randint(0, Q, (K, 256)), np.random.randint(0, Q, (K, 256))
    p0, p = (a0 * 65536 + Q // 2) // Q % 65536, (a1 * 65536 + Q // 2) // Q % 65536
    c0, p1 = np.empty((512, 256 * K), np.int32), np.empty((8, K, 256), np.int64)
    for e in range(512):
        c0[e] = ((rot(p0, e) + 8) % 65536 // 16 % 256).ravel()
    for b in range(8):
        p1[b] = rot(p, b) % 65536
    return a0, a1, c0, p1


@njit
def offset(a0, a1, c0, p1, signers, r0):
    """Steps 1 to 5 of Steer: the low parts after the best offset and the six places nearest an edge. Then the admissible choices of step 6, the first alone if unranked."""
    x = np.random.randint(0, CELLS, (K, 256))
    summed = (CELL * x + CELL // 2 * signers) % Q
    phase = (summed * 65536 + Q // 2) // Q % 65536
    best, bb, be = 1 << 60, 0, 0
    for b in range(8):
        c1 = ((phase + p1[b] + 2048 + 8) % 65536 // 16 % 256).astype(np.int32).ravel()
        for e in range(512):
            s = np.int32(0)
            for j in range(256 * K):
                u = (c1[j] + c0[e, j]) & np.int32(255)
                d = max(np.int32(r0) - min(u, np.int32(256) - u), np.int32(0))
                s += d * d
            if s < best:
                best, bb, be = s, b, e
    point = (summed + rot(a0, be) + rot(a1, bb)) % Q
    low = point % (2 * G2)
    low = np.where(low > G2, low - 2 * G2, low)
    low = np.where(point - low == Q - 1, low - 1, low)
    choices, cs = [], []
    for j in range(64):
        c, fit = challenge()
        if fit and (x[0, 0] % 16 != 0 or not choices):
            choices.append(j)
            cs.append(c)
    return low, np.argsort(-np.abs(low.ravel()), kind="mergesort")[:6], choices, cs


@njit
def pick(low, near, choices, cs, t0, r1):
    """Steps 6 and 7: the values lo - 2 gamma2 m + c t0 of the admissible choice with the least score, and its place in the list."""
    least, y, at = 1 << 62, low, -1
    for n in range(len(choices)):
        yn = low + times(cs[n], t0)
        for f in range(6):
            if choices[n] >> f & 1:
                yn[near[f] // 256, near[f] % 256] -= 2 * G2 * (1 if low[near[f] // 256, near[f] % 256] >= 0 else -1)
        cost = 0
        for v in yn.ravel():
            g = G2 - abs(v)
            m = max(r1 - abs(g), 0) ** 2
            cost += m if g >= 0 else 2 * r1 * r1 - m
        if cost < least:
            least, y, at = cost, yn, n
    return y.astype(np.float64), at


@njit
def hints(y, d2):
    """The chance that UseHint returns w1 at all places with at most OMEGA hints."""
    fits = np.zeros(OMEGA + 1)
    fits[0] = 1.0
    for v in y.ravel():
        if G2 - abs(v) < 8 * d2:
            p, far = beyond(G2 - abs(v), d2) + beyond(G2 + abs(v), d2), beyond(2 * G2 - abs(v), d2)
            for j in range(OMEGA, 0, -1):
                fits[j] = fits[j] * (1 - p) + fits[j - 1] * (p - far)
            fits[0] *= 1 - p
    return fits.sum()


@njit
def box(z, d1):
    out = 1.0
    for v in z.ravel():
        out *= 1 - beyond(2 ** 19 - BETA - v, d1) - beyond(2 ** 19 - BETA + v, d1)
    return out


@njit
def matrix(seed, signers, d1, d2, r0, r1, second, first, cap, attempts):
    """The mean pass in each case on one matrix, and the mean squared length of t0 in the cases honest, 16, 1,000 and cap."""
    a0, a1, c0, p1 = columns(seed)
    aims = np.zeros((3, 256 * K), np.int64)
    aims[1], aims[2] = np.rint(second[0]).ravel(), np.rint(second[4]).ravel()
    last, inside = kept(2 * seed, 0, cap, aims, 1), box(np.zeros((L, 256)), d1)
    out, squares = np.zeros(14), np.zeros(4)
    for n in range(attempts):
        low, near, choices, cs = offset(a0, a1, c0, p1, signers, r0)
        if not choices:
            continue
        keys = [kept(2 * seed + 1, 2048 * n + a, runs, aims[:1], sign)[0] for a, runs, sign in ((0, 1, 1), (1, 16, 1), (17, 1000, 1), (1017, 1000, -1))]
        y, at = pick(low, near, choices, cs, keys[0], r1)
        out[0] += hints(y, d2) * inside
        for a in range(5):
            out[1 + a] += hints(y - times(cs[at], second[a]), d2) * inside
        out[6] += hints(y, d2) * box(times(cs[at], first), d1)
        out[7] += hints(y - times(cs[at], 12 * second[0]), d2) * inside
        for place, t0, e in ((8, keys[1], -1), (9, keys[2], -1), (10, last[0], -1), (11, last[1], 0), (12, last[2], 4), (13, keys[3], -1)):
            y, at = pick(low, near, choices, cs, t0, r1)
            out[place] += hints(y - times(cs[at], second[e]) if e >= 0 else y, d2) * inside
        for a, t0 in enumerate((keys[0], keys[1], keys[2], last[0])):
            squares[a] += (t0 * t0).sum()
    return out / attempts, squares / attempts


@njit
def fixed_keys(seed, signers, d2, r0, r1, count, attempts):
    """The chance that the hints pass for each of these keys on one matrix, on the even and on the odd attempts, and the squared lengths of t0."""
    a0, a1, c0, p1 = columns(seed)
    t0, out = np.random.randint(-4095, 4097, (count, K, 256)), np.zeros((2, count))
    for n in range(attempts):
        low, near, choices, cs = offset(a0, a1, c0, p1, signers, r0)
        for a in range(count if choices else 0):
            out[n % 2, a] += hints(pick(low, near, choices, cs, t0[a], r1)[0], d2)
    return 2 * out / attempts, (t0 * t0).sum(2).sum(1)


reach = lambda d2: (isqrt(d2 * d2 + TAU * 2 ** 26 // 12) * 24 // 10 * 65536 // Q // 16, d2 * 24 // 10)
spread = lambda job: fixed_keys(job[0], job[1], float(job[2]), *reach(job[2]), *job[3:])


def run(job):
    if len(job) == 6:
        return spread(job[1:])
    seed, signers, d1, d2, cap = job
    rng, wave = np.random.default_rng(seed), np.cos(pi * 37 * np.arange(256) / 256)
    second, first = np.zeros((5, K, 256)), np.zeros((L, 256))
    second[0], second[1, 1], second[2, 1], second[3], second[4, 1, 5], first[0, 5] = rng.standard_normal((K, 256)), rng.standard_normal(256), wave, wave, 1, BOUND
    second *= BOUND / np.sqrt((second ** 2).sum((1, 2)))[:, None, None]
    return matrix(seed, signers, float(d1), float(d2), *reach(d2), second, first, cap, ATTEMPTS)


if __name__ == "__main__":
    rows, glaze = {no: ROWS[no - 1].line.row for no in (12, 13, 14)}, ROWS87[0]
    jobs = [(1000 * no + s, r.signers, r.dev1, r.dev2, CAP) for no, r in rows.items() for s in range(MATRICES)] + [(s, *glaze[2:5], 1) for s in range(1, 17)]
    more = [("keys", 100 + s, rows[12].signers, rows[12].dev2, 12, 1000) for s in range(32)]
    run((0, 17, 115000, 23500, 1)), run(("keys", 0, 17, 23500, 1, 2))
    with Pool() as pool:
        done = pool.map(run, more + jobs, 1)
    keys, done = done[:32], done[32:]
    mean = lambda x: (x.mean(), x.std(ddof=1) / sqrt(len(x)))
    values = np.arange(-4095, 4097.) ** 2
    ok, falls = True, {}
    print("1. row: deviations | pass; the cost model's | points lost beside a vector of norm %d: %s | control, twelve times the bound: pass" % (BOUND, ", ".join(SHAPES)))
    for a, (no, r) in enumerate(rows.items()):
        x = np.array([y[0] for y in done[a * MATRICES:(a + 1) * MATRICES]])
        falls[no] = {c: mean(100 * (x[:, 0] - x[:, j])) for j, c in enumerate(CASES)}
        model = format_pass(r.fmt, r.dev1, r.dev2, 0)
        ok = ok and abs(x[:, 0].mean() - model) < 0.015 and x[:, 7].mean() < 0.01 and falls[no]["shortest"][0] < -1
        print("  %d: %d, %d | %.3f +- %.3f; %.3f | %s | %.3f" % (no, r.dev1, r.dev2, *mean(x[:, 0]), model, ", ".join("%.2f +- %.2f" % falls[no][c] for c in SHAPES), x[:, 7].mean()))
    print("2. row | points lost to the longest t0 of 16, 1,000 and 2^20 runs | at 2^20 runs beside a vector at the bound: spread, one entry | control, the shortest of 1,000")
    for no in rows:
        print("  %d | %s | %s | %.1f" % (no, *(", ".join("%.1f +- %.1f" % falls[no][c] for c in cs) for cs in (CASES[8:11], CASES[11:13])), falls[no]["shortest"][0]))
    z = (np.array([y[1] for y in done[:3 * MATRICES]]).mean(0) - 256 * K * values.mean()) / sqrt(256 * K * values.var())
    ok = ok and abs(z[0]) < 0.02
    print("  the squared length of t0 over its mean, in deviations: one run %.2f; the longest of 16, 1,000 and 2^20: %.2f, %.2f, %.2f" % tuple(z))
    halves, length = 100 * np.array([x[0] for x in keys]) * box(np.zeros((L, 256)), rows[12].dev1), np.array([x[1] for x in keys]) / sqrt(256 * K * values.var())
    within, x = halves - halves.mean(2, keepdims=True), length - length.mean(1, keepdims=True)
    slope = (within.mean(1) * x).sum() / (x * x).sum()
    left, across = within - slope * x[:, None], halves.mean(2) - slope * length.mean(1)[:, None]
    apart = lambda a: np.array(mean((a[:, 0] * a[:, 1]).ravel())) * x.size / (x.size - 33)  # the product of the two halves holds no noise in the mean
    ok = ok and apart(left) @ (1, 2) < apart(within)[0] / 16
    print("3. row 12, 12 keys on each of 32 matrices, 1,000 attempts, in points | variance over keys without the noise of the attempts %.2f +- %.2f | slope in the squared length %.2f | variance that the length leaves %.3f +- %.3f"
          " | deviation over the matrices %.2f, where the noise alone gives %.2f" % (*apart(within), slope, *apart(left), across.mean(1).std(ddof=1), sqrt(((across[:, 0] - across[:, 1]) ** 2).mean()) / 2))
    stored = next(l for l in Path(__file__).with_name("glaze_format_87.out").read_text().splitlines() if l.startswith("17 of 25, 40"))
    seen, there = mean(np.array([y[0][0] for y in done[3 * MATRICES:]])), float(stored.split("|")[-1])
    ok = ok and abs(seen[0] - there) < 3 * sqrt(seen[1] ** 2 + float(stored.split("|")[1].split(",")[1]) ** 2 / 40)
    print("control, Glaze's row for 17 of 25 at %d, %d: %.3f +- %.3f, where glaze_format_87.out has %.3f on 40 keys" % (*glaze[3:5], *seen, there))
    print("all checks and controls hold" if ok else "A CHECK OR A CONTROL FAILS")
