"""How far the ledger of an honest key runs over its mean charge, with uniform fit challenges and under the pick.

Run: python3 rime_levers_ledger_spread.py

Serves the room of the ledger in the rows of proofs/rime-capped-levers.md (section 4), and the margin of Q in section 9 of specs/rime-capped-levers.md. A response on (I, c') adds |c'(zeta)|^2 to
128 sums and C^T Sigma(I)^-1 C to one matrix for each of the five scored rows. A spread is the largest sum, or the largest eigenvalue of the five matrices, over Q mean charges, less 1 and times sqrt Q.
The rows are those with a ledger and a pick, as rime_levers_costs.out prints them for the proof and as _rime_levers_integers.json holds them for the specification.
Each run fixes one t and names 20 offsets among 2^16 by the rule of rime_levers_joined_rates.py. A response takes the positions of one of them, permuted inside each row (places of a row are
exchangeable and do not read t0), a new summed refinement and new challenges. The score of the pick reads c' t0, so on one key it favours the roots where t0 is small.
The drift at a root is the mean of |c'(zeta)|^2 / 48 over the best k less that over all g fit candidates, which are uniform. Let x be the sum of |t0(zeta)|^2 over the scored rows, over its mean, less 1.
The drift is fitted as -slope x. Since x >= -1 the slope bounds the fitted drift on each key. Part 3 reads sums and matrices directly on four long runs.
Ideal: the score is the expected number of hints, or Tri of the specification on its rows, in floating point; the search for an offset takes the score of the toy; no pair is refused by Omega;
and the coordinator does not choose among the attempts that all accept.
"""
import json
import re
import sys
from math import erfc, sqrt
from multiprocessing import Pool

import numpy as np
from numba import njit

from _rime_capped_parts import CELL, ML, Q, times
from rime_levers_costs import HEAD, HERE
from rime_levers_joined_rates import Rule

ROOTS = np.exp(1j * np.pi * np.outer(2 * np.arange(128) + 1, np.arange(256)) / 256)
ROWS = {}      # name: coarse, fine and wide width of the sum, m, L, L_0; k, g; Q; whether the score is Tri
for f in (x.split(" | ") for x in (HERE / "rime_levers_costs.out").read_text().splitlines() if re.match(re.escape(HEAD) + r", \d+ of \d+, 2\^", x)):
    n = [list(map(float, re.findall(r"[\d.]+", x))) for x in f]; T = int(n[0][2]); _, w, a, b, _ = (round(x * sqrt(T), -2) for x in n[1])
    if n[4][1] and n[6][1] < n[6][2]: ROWS[f[0][len(HEAD) + 2:]] = (int(a), int(b), int(w), int(n[2][3]), int(n[2][0]), int(n[2][4])), (int(n[6][1]), int(n[6][2])), 2 ** n[8][0], False
for o in json.loads((HERE / "_rime_levers_integers.json").read_text())["rows"]:
    if o["big1"] and o["nk"] < o["ng"]: ROWS["row %d (%d of %d)" % (o["number"], o["t"], o["n"])] = (*(round(sqrt(o["t"] * 2**40 / o[x])) for x in ("ba", "bb", "bw")), o["m"], o["l"], o["l0"]), (o["nk"], o["ng"]), o["q"], True
light = lambda t0: (lambda x: x / x.mean() - 1)((abs(t0[256:].reshape(5, 256) @ ROOTS.T) ** 2).sum(0))


@njit
def responses(seed, count, a0, inI, dev0, more, t0, k, g, tri, roots, U, D, G, H):
    """Charges count responses: U holds the sums, D their drift, G the autocorrelations, and H, unless it is empty, the products on the refined places of each scored row."""
    np.random.seed(seed); done, at = 0, np.empty(48, np.int64)
    while done < count:
        j = np.random.randint(len(a0)); p = np.concatenate((np.random.permutation(256), 256 + np.random.permutation(256), 512 + np.random.permutation(256), 768 + np.random.permutation(256), 1024 + np.random.permutation(256), 1280 + np.random.permutation(256)))
        a, I, dev = a0[j][p], np.flatnonzero(inI[j][p]), dev0[j][p]
        for i in I: a[i] = (a[i] + np.random.normal() * more + CELL / 2) % CELL - CELL / 2
        near = I[np.argsort(-np.abs(a[I]))[:8]]; cs, fs, score, n = np.zeros((g, 256), np.int64), np.empty((g, 128)), np.zeros(g), 0
        for cand in range(256):
            if np.random.random() >= 49 / 512: continue
            cs[n] = 0; f = np.zeros(128, np.complex128)
            for e in 1 + np.random.permutation(255)[:48]: cs[n, e] = 2 * np.random.randint(2) - 1; f += cs[n, e] * roots[e]
            fs[n] = f.real**2 + f.imag**2
            if ((fs[n] ** 2).mean() - 48**2) / 2 > 2048 or fs[n].max() > 490: continue
            if k < g:
                v = a + times(cs[n], t0); score[n] = 0
                for b in range(8):
                    if cand >> b & 1: v[near[b]] -= np.sign(a[near[b]]) * CELL
                for i in range(1536):
                    x = (CELL / 2 - abs(v[i])) / dev[i]
                    if tri: s = min(max(1 - x / sqrt(6), 0), 2); score[n] += s * s if s <= 1 else 2 - (2 - s) ** 2
                    elif x < 6: score[n] += erfc(x / sqrt(2))
            n += 1
            if n == g: break
        if n < g: continue
        order = np.argsort(score); w = order[np.random.randint(k)]; c = cs[w]; U += fs[w]; D += fs[order[:k]].sum(0) / k - fs.sum(0) / g; done += 1; at[:] = np.flatnonzero(c)
        for x in at:
            for y in at: G[(x - y) % 256] += c[x] * c[y] * (1 if x >= y else -1)
        for i in I[:len(I) * (len(H) > 0)]:      # row i of the product by c has the entry c[x], with a sign, in column i - x
            r, h = i % 256, H[i // 256 - 1]
            for x in at:
                sign, hx = c[x] * (1 if r >= x else -1), h[(r - x) % 256]
                for y in at: hx[(r - y) % 256] += sign * c[y] * (1 if r >= y else -1)
def run(job):
    """form: no pick, the pick, or a pick whose score reads the t0 of another key. steps: log2 of the responses after which the matrices are read, or one count with no matrices."""
    name, key, form, steps = job; (sa, sb, sw, m, n, n0), (k, g), _, tri = ROWS[name]; rng = np.random.default_rng([list(ROWS).index(name), key, form]); pub, ns = Rule("toy", sa, sb, m, n, n0, 128), np.repeat([n0, n], [256, 1280])
    t1, t0 = ML.power2round(rng.integers(0, Q, 1536)); read, a0, inI = t0 if form < 2 else rng.integers(-4095, 4097, 1536), [], []
    while len(a0) < (20 if form else 1):
        pub.key(t1 << 13, False); low = rng.integers(0, ns).astype(np.uint8); e = pub.steer(low); I = pub.places(low, e, rng.integers(0, 2**32, 1536))
        if I is not None: a0.append((low * (CELL // ns) + pub.offset(e, low)[1] + CELL / 2) % CELL - CELL / 2); inI.append(np.isin(np.arange(1536), I))
    a0, inI = np.array(a0), np.array(inI); dev = np.where(inI, float(sb), np.repeat([float(sw), float(sa)], [256, 1280])); k, g = (k, g) if form else (1, 1)
    U, D, G, H, done, out = np.zeros(128), np.zeros(128), np.zeros(256, np.int64), np.zeros((5 * (len(steps) > 1), 256, 256), np.int64), 0, []
    d, mean = np.arange(256)[:, None] - np.arange(256), 48 * ((256 - m) / sa**2 + m / sb**2) / 256
    for lq in steps:
        responses(rng.integers(2**32), 2**lq - done, a0, inI, dev, sqrt(sa * sa - sb * sb), read, k, g, tri, np.ascontiguousarray(ROOTS.T), U, D, G, H); done = 2**lq; N = np.where(d >= 0, 1, -1) * G[d % 256]
        if len(H): out.append(((U.max() / 48 - done) / sqrt(done), (max(np.linalg.eigvalsh(N / sa**2 + h * (1 / sb**2 - 1 / sa**2))[-1] for h in H) / mean - done) / sqrt(done)))
    x, y = light(t0), D / 48 / done; b = -(x @ y) / (x @ x)
    return dict(spread=out, slope=b, err=sqrt(((y + b * x) ** 2).sum() / 126 / (x @ x)), drift=-b * x.min(), sums=all(np.trace(h) == 48 * m * done for h in H) and G[0] == 48 * done and abs(U.mean() / 48 / done - 1) < 1e-9)


if __name__ == "__main__":
    ok, few, long = [], ("13 of 13, 2^20", "9 of 9, 2^24", "17 of 17, 2^24"), ("13 of 13, 2^20", "9 of 9, 2^24", "17 of 17, 2^24", "9 of 13, 2^24")
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    jobs = [(r, 9, 1, (13, 15, 17)) for r in long] + [(r, key, 1, (13,)) for r in ROWS for key in (0, 1)] + [(r, key, 0, (10, 12, 14)) for r in few for key in range(4)] + [(r, 0, 2, (13,)) for r in long]
    with Pool(4) as pool: got = dict(zip(jobs, pool.map(run, jobs, 1)))
    check("each response charges 48 at the mean root and 48 m on the diagonal of a row", all(x["sums"] for x in got.values()))
    span = lambda v, f="%.1f": (f + " to " + f) % (min(v), max(v))
    print("1. Uniform fit challenges, four runs a row: spread of the sums, of the matrices at Q = 2^10 | 2^12 | 2^14")
    for r in few: print("  %s: %s" % (r, " | ".join(", ".join(span([got[r, key, 0, (10, 12, 14)]["spread"][i][j] for key in range(4)]) for j in (0, 1)) for i in range(3))))
    flat = np.array([y for j, x in got.items() if j[2] == 0 for y in x["spread"]])
    check("the sums spread by %s sqrt Q and the matrices by %s, with means of %.1f and %.1f, under the rooms of 5 and 6; a room of 1 is passed in each run (seen to fail)" % (span(flat[:, 0]), span(flat[:, 1]), *flat.mean(0)), (1 < flat).all() and (flat < (5, 6)).all())
    rng = np.random.default_rng(1); least = np.quantile([light(rng.integers(-4095, 4097, 1536)).min() for _ in range(4000)], (.5, .01))
    print("2. Under the pick, two keys a row and 2^13 responses each. On 4,000 keys the least x has the median %.2f and the 1%% quantile %.2f. Row; k of g: slope in %% of Q (error); drift on the two keys in %%; at the median key in %% and in sqrt Q, for the Q of the row" % tuple(least))
    slope = {r: np.mean([got[r, key, 1, (13,)]["slope"] for key in (0, 1)]) for r in ROWS}
    for r, (_, pick, q, _) in ROWS.items():
        v = [got[r, key, 1, (13,)] for key in (0, 1)]; print("  %s; %d of %d: %.2f (%.2f); %.2f, %.2f; %.2f, %.0f" % (r, *pick, 100 * slope[r], 50 * np.hypot(v[0]["err"], v[1]["err"]), 100 * v[0]["drift"], 100 * v[1]["drift"], -100 * slope[r] * least[0], -slope[r] * least[0] * sqrt(q)))
    z = lambda form: [x["slope"] / x["err"] for j, x in got.items() if j[2] == form]
    check("each slope lies %.0f errors or more over 0; if the score reads the t0 of another key it lies within %.1f errors of 0 (seen to fail)" % (min(z(1)), max(map(abs, z(2)))), min(z(1)) > 4 > max(map(abs, z(2))))
    print("3. Under the pick, one further key a row: spread of the sums, of the matrices at Q = 2^13 | 2^15 | 2^17; both at 2^17 in % of Q; fitted drift in %")
    v = {r: got[r, 9, 1, (13, 15, 17)] for r in long}
    for r, x in v.items(): print("  %s: %s; %.2f, %.2f; %.2f" % (r, " | ".join("%.1f, %.1f" % y for y in x["spread"]), *(100 * y / 2**8.5 for y in x["spread"][2]), 100 * x["drift"]))
    check("the largest eigenvalue lies at most %.1f sqrt Q over the largest sum under the pick, and at most %.1f with uniform challenges" % (a := max(y[1] - y[0] for x in v.values() for y in x["spread"]), b := (flat[:, 1] - flat[:, 0]).max()), a < b + .3)
    for name, rows in (("proof", [r for r in ROWS if not ROWS[r][3]]), ("specification", [r for r in ROWS if ROWS[r][3]])):      # both take Q as 1.02 times the responses that the cap needs: price() of _rime_levers.py, part 8 of rime_levers_integers.out
        x = 1 / (1 + max(slope[r] for r in rows)); check("rows of the %s: if the spread takes the whole room, the drift ends a key after %.3f Q responses or later, and the cap needs Q / 1.02 = 0.980 Q" % (name, x), x > 1 / 1.02)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
