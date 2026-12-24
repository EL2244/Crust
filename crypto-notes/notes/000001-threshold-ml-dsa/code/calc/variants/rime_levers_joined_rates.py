"""How often a response combines under a centred row, alone and joined with a fixed coefficient and the pick, beside the model of _rime_levers.py.

Run: python3 rime_levers_joined_rates.py [trials]

Serves the caption of Tables 2 and 3 in proofs/rime-capped-levers.md. Two files are read: the stored basis of rime_levers_centred_toy.py (blocks up to 36, nearest plane in floating point)
and the file of Glaze's maker in specs/reference (blocks up to 20, Centre of specs/glaze-centred.md). Each fits its own matrix.
Part 1 takes a centred row alone at 2^12 indices, at six sets of widths. Part 2 takes four rows of Table 2 from _rime_levers_rows.json, at 2^16 indices. There the offset also holds -2^13 t1,
256 candidates move the eight refined places nearest an edge, a challenge is fit if its constant term is 1 and the rest passes both filters, and the pick is uniform among the best k of the first g.
A trial draws uniform indices and a uniform t, names the index of least score, draws the summed refinement and the challenges four times, and computes the chance over the hidden noise exactly.
Ideal: candidates are ranked by the expected number of hints in floating point, sums of refinements do not wrap, and c' s_1 and c' s_2 (deviations under 300) are left out, as in the model.
Errors are over named offsets. The model's rate of combining holds a margin of 0.005. A last line sets the model beside the rates of Table 4, read from rime_levers_centred_toy.out.
"""
import json
import re
import sys
from math import log, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.special import ndtr

import _rime_levers as RL
import _sized_steer as glaze
import rime_levers_centred_toy as toy
from _rime_capped_parts import CELL, ML, Q, fits, mat_vec, times, turn
from _rime_levers_basis import along, mix, nearest
from _rime_levers_parts import edge
from rime_levers_costs import HEAD, KEEP, STORE
from rime_levers_rates import flipped

ps, Z, FILES = toy.ps, toy.Z, ("toy", "Glaze")


class Rule(toy.Public):
    """The rule of the toy on either file. high is 2^13 t1, or 0; a rule that is blind leaves it out of the target on row 0."""
    def __init__(p, file, *row):
        super().__init__(toy.load(), ML.expand_a(ps, toy.RHO if file == "toy" else glaze.RHO), *row); p.file = file
        if file == "Glaze":
            p.v[0, :256] = glaze.ROWS[512]; p.t0 = np.stack([turn(mat_vec(p.ahat, p.v[0], Z), a) for a in range(512)]); p.turns = (p.t0[:, 256:] % Q).astype(np.int32)
    def key(p, high, blind): p.high, p.blind, p.kept = high, blind, {}
    def centre(p, low0, i):
        if i not in p.kept:
            w = (np.frombuffer(low0, np.uint8).astype(np.int64) * (CELL // p.n0) + turn(p.a1[:256], i) - p.high[:256] * (not p.blind)) % Q; u = np.zeros(1280, np.int64); u[256 + i] = 1
            if p.file == "toy": u[:256] = mix(nearest(p.L, along(ML.centred(16 * w % Q).astype(float), p.to), 512), p.X)
            else: u[:256] = glaze.centre(((glaze.phase(w) + 128) >> 8) % 16, glaze.DU, glaze.MU, glaze.ROWS[:512])
            p.kept[i] = u, (mat_vec(p.ahat, u, Z) - p.high) % Q
        return p.kept[i]


def fit(c):
    """The challenge less its fixed coefficient, or None."""
    if c[0] != 1: return None
    c = c.copy(); c[0] = 0; f = toy.toy.spectrum(c)
    return c if ((f * f).mean() - 48**2) / 2 <= 2048 and f.max() <= 490 else None
def rate(job):
    """For each named offset: the chance that the hints fit at the pick, at the first fit candidate and among the worst k, the chance that z fits, the squares of the rest on row 0 and of the offset."""
    file, s1, sa, sb, sw, m, n, n0, centres, pick, trials, blind = job; rng = np.random.default_rng([FILES.index(file), s1, sa, sb, sw, m, centres]); out = []
    pub, ns = Rule(file, sa, sb, m, n, n0, centres), np.repeat([n0, n], [256, 1280])
    for _ in range(trials):
        t1, t0 = ML.power2round(rng.integers(0, Q, 1536)); pub.key((t1 << 13) * bool(pick), blind); low = rng.integers(0, ns).astype(np.uint8); e = pub.steer(low); I = pub.places(low, e, rng.integers(0, 2**32, 1536))
        if I is None: continue
        u, o = pub.offset(e, low); dev = np.repeat([float(sw), float(sa)], [256, 1280]); dev[I] = sb; got = np.zeros(3)
        for _ in range(4):
            a = low * (CELL // ns) + o.astype(float); a[I] += rng.normal(size=len(I)) * sqrt(sa * sa - sb * sb); a = (a + CELL / 2) % CELL - CELL / 2
            if not pick: got += fits(a + times(ML.sample_in_ball(ps, rng.bytes(48)), t0), dev); continue
            (k, g), near, v = pick, I[np.argsort(edge(a[I]))[:8]], []
            for cand in range(256):
                c = fit(ML.sample_in_ball(ps, rng.bytes(48)))
                if c is not None: v.append(flipped(a, near, cand) + times(c, t0))
                if len(v) == g: break
            if len(v) < g: continue      # no pick
            f = np.array([fits(x, dev) for x in v]); order = np.argsort([(ndtr((x - CELL / 2) / dev) + ndtr((-x - CELL / 2) / dev)).sum() for x in v], kind="stable")
            got += f[order[:k]].mean(), f[0], f[order[-k:]].mean()
        out.append((*got / 4, np.prod(ndtr((524092 - u) / s1) - ndtr((-524092 - u) / s1)), (a[:256]**2).mean(), (u[:256]**2.0).mean()))
    return np.array(out)


# first, coarse, fine and wide width, refined places in a row, steps of a cell on five rows and on row 0; the grids are those of the toy at these widths
ALONE = [(124000, 40000, 17000, 60000, 40, 24, 22), (127000, 40000, 19000, 60000, 34, 31, 22), (127000, 42000, 20000, 60000, 48, 32, 24),
         (127000, 44000, 19000, 60000, 40, 33, 24), (127000, 44000, 19000, 80000, 40, 33, 22), (130000, 46000, 21000, 60000, 48, 33, 24)]
CELLS = ((9, 24), (13, 24), (17, 24), (17, 30))
def stored(T, cap):
    v = json.loads(STORE.read_text())["%s|3|%d|%d|%d" % (HEAD, T, T, cap)]; r = dict(zip(KEEP, v), pick=v[-2], grid=v[-1])
    r["row"] = (*(int(r[x]) for x in ("s1", "sa", "sb", "sr")), int(r["nb"]) // 5, r["grid"][0], RL.row_grid(T, r["sr"], .25 * (cap <= 26), r["sb"])); return r


if __name__ == "__main__":
    N, ok, rows = int(sys.argv[1]) if len(sys.argv) > 1 else 300, [], [stored(*c) for c in CELLS]
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    jobs = [(f, *r["row"], 128, r["pick"], N, False) for f in FILES for r in rows] + [(f, *w, 8, None, N, False) for f in FILES for w in ALONE] + [(f, *rows[0]["row"], 8, rows[0]["pick"], N // 6, True) for f in FILES]
    with Pool(4) as pool: got = pool.map(rate, jobs, 1)
    err = lambda x: x.std(ddof=1) / sqrt(len(x)); gaps = {}
    print("1. A centred row alone, 4,096 indices, %d trials. File; coarse, fine and wide width, refined places: named offsets; hints fit (error), model, model less rate; rest on row 0, offset" % N)
    for j, x in zip(jobs[8:20], got[8:20]):
        model = RL.fits(j[2], j[3], 0, j[4], 5 * j[5], 0, 256, log(4096)); gaps.setdefault((1, j[0]), []).append(model - x[:, 0].mean())
        print("  %s; %d, %d, %d, %d: %d; %.3f (%.3f), %.3f, %+.3f; %d, %d" % (j[0], *j[2:5], 5 * j[5], len(x), x[:, 0].mean(), err(x[:, 0]), model, gaps[1, j[0]][-1], round(sqrt(x[:, 4].mean()), -2), round(sqrt(x[:, 5].mean()), -2)))
    print("2. Centred row, one fixed coefficient and the pick, 65,536 indices, %d trials. File; signers, log2 of the cap; first, coarse, fine and wide width, m, L, L_0; k of g: named offsets;" % N)
    print("   hints fit at the first fit candidate, at the pick (model); z fits (model); combines (error), model, rate less model")
    for j, x, (T, cap), r in zip(jobs, got, CELLS * 2, rows * 2):
        c, e = x[:, 0] * x[:, 3], next(p[2] for p in RL.PICKS if list(p[:2]) == r["pick"]); h = RL.picked(r["ph"], e); gaps.setdefault((2, j[0]), []).append(c.mean() - r["c"])
        print("  %s; %d, %d; %d, %d, %d, %d, %d, %d, %d; %d of %d: %d; %.3f, %.3f (%.3f); %.3f (%.3f); %.3f (%.3f), %.3f, %+.3f" % (j[0], T, cap, *r["row"], *r["pick"], len(x), x[:, 1].mean(), x[:, 0].mean(), h, x[:, 3].mean(), (r["c"] + .005) / h, c.mean(), err(c), r["c"], gaps[2, j[0]][-1]))
    for (part, f), v in gaps.items(): print("part %d, file of %s: %s from %+.3f to %+.3f" % (part, f, ("model less rate", "rate less model")[part - 1], min(v), max(v)))
    table = re.findall(r"^  \d+, (\d+), (\d+), (60000), (\d+), \d+ and \d+, (\d+) x 512: \d+, ([.\d]+),", (STORE.parent / "rime_levers_centred_toy.out").read_text(), re.M)
    print("the %d rates of Table 4 for the centred row: model less rate %s" % (len(table), ", ".join("%+.3f" % (RL.fits(int(a), int(b), 0, int(w), int(n), 0, 256, log(512 * int(c))) - float(x)) for a, b, w, n, c, x in table)))
    check("the model lies over no rate by more than three errors", all(g < 3 * err(x[:, 0]) for g, x in zip(gaps[1, "toy"] + gaps[1, "Glaze"], got[8:20])) and all(-g < 3 * err(x[:, 0] * x[:, 3]) for g, x in zip(gaps[2, "toy"] + gaps[2, "Glaze"], got)))
    check("the pick raises the rate of hints over the first fit candidate at each row; a pick among the worst k lowers it by %.3f to %.3f (seen to fail)" % (min(y := [(x[:, 1] - x[:, 2]).mean() for x in got[:8]]), max(y)), all(x[:, 0].mean() > x[:, 1].mean() > x[:, 2].mean() for x in got[:8]))
    check("control: if the target on row 0 leaves out 2^13 t1, hints fit with chance %.3f and %.3f (seen to fail)" % tuple(x[:, 0].mean() for x in got[20:]), all(x[:, 0].mean() < 0.1 for x in got[20:]))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
