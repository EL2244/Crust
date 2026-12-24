#!/usr/bin/env python3
"""What a centred row gains in unaided Moulin, Graupel and Nilas (ideas/test-hidden/fewer-attempts.md, A centred row beyond Rime).
Run: python3 centred_others.py   (some minutes on four cores)

The row is centred on a true file by the pick of proofs/block-sessions.md, section 5 (_centred_pick.py): one Centre for each attempt, and offsets
u + X^e v_0 + X^e' v_1 on the first column. All runs use the matrix of the file. No design here has a specification or code for this row.
1. Moulin: whole signatures at the variance of specs/moulin-signing.md. The set at the scales (4, 16) follows the rules of block_signing_bound.py.
2. Graupel: the model of graupel/attempts.py (uniform w and t0, a normal response, the rates of its test), with the chance that hints and z fit computed for each pick.
3. Nilas at 17 signers: for each form of offsets the total noise at which sessions fail as often as on the row of specs/nilas.md, and the budget and life that
   the rules of short-keys/_rows.py and lives.py give there, with responses as long as needed. w is uniform and the noise normal. Sixteen offsets take the score
   of the specification, and 8,192 take Moulin's. The proof of Nilas is not restated for these forms.
Errors are one deviation, from the spread over keys.
"""
import re
import sys
from decimal import Decimal
from importlib import import_module
from math import sqrt
from multiprocessing import Pool

import numpy as np
from scipy.special import ndtr

import _centred_pick as CP
import block_signing_bound as B

CALC, M, K, L, R, Q = CP.ROOT / "code" / "calc", CP.M, CP.K, CP.L, CP.R, CP.Q
sys.path[:0] = [str(CALC / "graupel"), str(CALC / "short-keys")]
G, rows, ring, lives = (import_module(m) for m in ("attempts", "_rows", "_ring", "lives"))
KEYS, EACH, EDGE, checks = 40, 100, M.GAMMA1 - M.BETA - 0.5, []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name)


# ---- 1. Moulin
def wide(dither):
    """The set at the scales (4, 16): the least B in steps of 10^-8, the window by the rule, and its figures."""
    form = dict(CP.PLAIN, g=(4, 16), d=(CP.PLAIN["d"][0], dither), G=160)
    bound = B.ceil(B.figures(form)["need"] * 10**8) / Decimal(10**8)
    form.update(lo=B.ceil(54 * bound * form["var"]) + 4 * B.J, hi=B.OMEGA - B.ceil(Decimal("100.8") * bound * form["var"]))
    x = B.figures(form, bound)
    return form, x, x["dual"] < -442 and all(a > b for a, b in zip(x["sr"], B.SETS["first"]["cert"])) and x["pmax"] * (9 * bound).exp() <= Decimal("0.989")


# ---- 2 and 3. Picks on a uniform commitment
def picks(job):
    """For EACH attempts on one t0: the low parts that the hints see and the offset on the first polynomial, or None. kind: moulin (8,192 offsets) or a radius (16 offsets)."""
    seed, centred, kind, signers, keeps = job
    rng, a = np.random.default_rng(seed), L.expand_a(CP.REDUCED[0])
    matrix, t0 = L.Matrix(a), rng.integers(-4095, 4097, 1536)
    t0 = np.concatenate([L.rotations(t0[i:i + 256]) for i in range(0, 1536, 256)])
    shares = rng.integers(0, Q, (signers, EACH, 1536))
    w, w14 = shares.sum(0) % Q, CP.rd(shares).sum(0) % 2**14
    v0, v1, u = np.eye(256, dtype=np.int64)[0], np.zeros(256, np.int64), np.zeros((EACH, 256), np.int64)
    if centred:
        f = CP.File(CP.REDUCED[1])
        v0, v1, u = f.v0, f.on(CP.rd(a[0, 1]))[0], f.on(w14[:, :256])
    table, moved, out = CP.tables(a, matrix, v0, v1), matrix.times(np.c_[u, np.zeros((EACH, 1024), np.int64)].T).T, []
    for i in range(EACH):
        mu = rng.bytes(64)
        if kind == "moulin":
            at = (w14[i] + CP.rd(moved[i])) % 2**14
            tried = ((k, K.challenge(mu, table.moved(at, k))) for k in np.argsort(table.scores(at), kind="stable")[:16].tolist())
            k, (w1, _, c, _) = next((x for x in tried if keeps(x[1][2])), (None, [None] * 4))
            if k is None:
                out.append(None)
                continue
            low, turn = L.centre(w[i] + moved[i] + table.product(k) - w1 * 2 * M.GAMMA2, Q), K.Offsets.vector(k)
        else:
            lows = L.decompose((w[i] + moved[i] + table.first[:16]) % Q)[1]
            k = int(np.argmin((np.maximum(0, kind - M.GAMMA2 + np.abs(lows)).astype(float) ** 2).sum(1)))
            low, c, turn = lows[k], ring.challenges(rng, 1)[0].astype(np.int64), np.eye(512, dtype=np.int64)[k]
        out.append((low + t0 @ c, u[i] + L.rotations(v0) @ turn[:256] + L.rotations(v1) @ turn[256:512]))
    return out


def fits(pick, first, second):
    """The chance of at most 55 hints under noise of deviation second, with z in its box at deviation first."""
    if pick is None:
        return 0.0
    box = np.prod(ndtr((EDGE - pick[1]) / first) - ndtr((-EDGE - pick[1]) / first)) * (1 - 2 * ndtr(-EDGE / first)) ** 1024
    return R.hint_counts(pick[0], second)[:M.OMEGA_HINTS + 1].sum() * box


def graupel(job):
    signers, centred, seed, seconds = job
    all_picks, first = picks((seed, centred, "moulin", signers, G.admissible)), sqrt(G.SIGMA1**2 + signers * G.DITHER1**2)
    return [np.mean([fits(p, first, sqrt(s * s + signers * d * d)) for p in all_picks]) for s, d in seconds]


row = lambda gap: rows.nilas(17, gap=gap, bits=(11, 20, 5))
spread = lambda r: sqrt(17 * (rows.width(r["y1"]) ** 2 + 49 * rows.width(r["s1"]) ** 2))
any_challenge = lambda c: True


def nilas(job):
    """The mean chance of a failed session at each total noise. Sixteen offsets are scored at the radius of that noise."""
    many, centred, seed, gaps = job
    once = many and picks((seed, centred, "moulin", 1, any_challenge))
    return [1 - np.mean([fits(p, first, gap) for p in once or picks((seed, centred, rows.radius(gap), 1, None))]) for gap, first in gaps]


def level(fails, gaps, target):
    """The noise at which the mean rate of failure meets the target, on a quadratic in the logarithm."""
    roots = np.roots(np.polyfit(gaps, np.log(np.mean(fails, 0) / target), 2))
    return float(min(roots.real, key=lambda x: abs(x - np.mean(gaps))))


if __name__ == "__main__":
    with Pool(4) as pool:
        form, x, holds = wide(B.SETS["first"]["d"][1])
        _, y, narrow = wide(CP.PLAIN["d"][1])
        least = sqrt(B.SETS["first"]["cert"][1] ** 2 + form["var"] / (640 * 16**2))
        print("1. Unaided Moulin at the scales (4, 16): B = %.8f; a dither on the second part needs %.0f for the certified rest %d" % (x["B"], least, B.SETS["first"]["cert"][1]))
        check("the dithers %.0f and %.0f leave rests %.0f and %.0f, and the mean of the dual sum is 2^%.0f" % (*x["se"], *x["sr"], x["dual"]), holds)
        check("control: the dither %.0f leaves the rest %.0f and does not smooth (2^%.0f)" % (y["se"][1], y["sr"][1], y["dual"]), not narrow)
        print("signers | attempts: listed; plain; centred | fewer | the test accepts | signed of all, refused by the verifier | deviation of row 0, of the offset")
        for t in (3, 17, 32, 40):
            a, b = CP.cell(pool, CP.PLAIN, t, KEYS, CP.REDUCED, "unit"), CP.cell(pool, form, t, KEYS, CP.REDUCED)
            print("%d | %.3f; %.3f +- %.3f; %.3f +- %.3f | %.1f%% | %.4f; %.4f | %d of %d, %d; %d of %d, %d | %.0f, %.0f" % (t, M.ATTEMPTS["small", t], a["attempts"], a["spread"], b["attempts"], b["spread"],
                  100 - 100 * b["attempts"] / M.ATTEMPTS["small", t], a["test"], b["test"], a["signed"], a["n"], a["refused"], b["signed"], b["n"], b["refused"], b["row"], b["offset"]))
            check("the plain run returns the listed attempts, the direct counts meet both rates, and no signature is refused",
                  abs(a["attempts"] - M.ATTEMPTS["small", t]) < 4 * a["spread"] + 0.002 and all(abs(z["signed"] / z["n"] - z["p"]) < 4 * sqrt(0.25 / z["n"]) and z["refused"] == z["changed"] == 0 for z in (a, b)))
        a, b = CP.cell(pool, form, 17, 8, CP.REDUCED, "unit"), CP.cell(pool, form, 17, 8, CP.REDUCED, "other")
        check("control: at these scales 17 signers take %.2f attempts with no centred row and %.2f with the file under another matrix" % (a["attempts"], b["attempts"]), min(a["attempts"], b["attempts"]) > M.ATTEMPTS["small", 17])

        text = (CALC / "graupel" / "attempts.out").read_text()
        forms = [("stock key", 32876, G.DITHER2), ("stock key, wider second part", 41095, 1643.3)]      # as in graupel/attempts.py
        print("2. Graupel: form, signers | attempts: attempts.py; plain; centred | fewer")
        for t in (3, 17, 67):
            runs = [np.array(pool.map(graupel, [(t, c, [t, i], [(k * G.SCALE, d) for _, k, d in forms]) for i in range(KEYS)])) for c in (False, True)]
            lock = G.rest(t) / (1 - 2 * ndtr(-524091.5 / sqrt(G.SIGMA1**2 + t * G.DITHER1**2))) ** 1280
            for j, (name, k, _) in enumerate(forms):
                part = text[text.index(name + ": the test accepts"):]
                rate = float(re.search(r"accepts ([\d.]+),", part).group(1))
                fit, error, listed = map(float, re.search(r"T = %d: .*? fit ([\d.]+) \+- ([\d.]+); attempts ([\d.]+)" % t, part.split(": the test accepts")[1]).groups())
                (a, da), (b, db) = ((1 / (rate * lock * r[:, j].mean()), r[:, j].std(ddof=1) / sqrt(KEYS) / r[:, j].mean()) for r in runs)
                print("second deviation %.0f, %d | %.3f; %.3f +- %.3f; %.3f +- %.3f | %.1f%%" % (k * G.SCALE, t, listed, a, a * da, b, b * db, 100 - 100 * b / a))
                check("the plain run meets attempts.py within four deviations", abs(a / listed - 1) < 4 * np.hypot(da, error / fit))

        base = rows.nilas(17)
        steps = {(False, False): (base["gap"],), (False, True): (16000, 17500, 19000), (True, False): (16000, 17500, 19000), (True, True): (20000, 21500, 23000)}
        fails = {f: np.array(pool.map(nilas, [(*f, [17, i], [(g, spread(row(g))) for g in gaps]) for i in range(KEYS)])) for f, gaps in steps.items()}
        target, life = fails[False, False][:, 0], lambda r: lives.life((r["B"], 0, 2402))[0]
        print("3. Nilas at 17 signers: the row has the total noise %.0f, B = %d and a life of %.0f; sessions fail with %.4f +- %.4f" % (base["gap"], base["B"], life(base), target.mean(), target.std(ddof=1) / sqrt(KEYS)))
        listed = float(re.search(r"^17 ([\d.]+) ", (CALC / "short-keys" / "failures.out").read_text(), re.M).group(1)) / 100
        check("this rate meets the %.1f%% of failures.py, on 6,000 sessions, within three deviations" % (100 * listed), abs(target.mean() - listed) < 3 * sqrt(listed / 6000) + 0.0005)
        print("form | total noise at that rate | B, and over the row's | life, and over the row's | bits of a response | cap on nonces, which the proof takes below 8,192")
        for name, f in (("16 offsets, centred", (False, True)), ("8,192 offsets", (True, False)), ("8,192 offsets, centred", (True, True))):
            out = [np.delete(np.arange(KEYS), i) for i in range(KEYS)]
            gap, again = level(fails[f], steps[f], target.mean()), np.array([level(fails[f][o], steps[f], target[o].mean()) for o in out])
            error, r = sqrt(KEYS - 1) * again.std(), row(gap)
            more = (row(gap + error)["B"] - row(gap - error)["B"]) / 2 / base["B"]
            print("%s | %.0f +- %.0f | %d, %.2f +- %.2f | %.0f, %.2f | %d | %d" % (name, gap, error, r["B"], r["B"] / base["B"], more, life(r), life(r) / life(base), (2 * r["z_sup"]).bit_length(), r["cap"]))
            check("the noise lies inside the widths that ran", steps[f][0] < gap < steps[f][-1])
        plain = np.array(pool.map(nilas, [(False, False, [17, i], [(17500, spread(row(17500)))]) for i in range(8)])).mean()
        check("control: at 17,500 the offsets of the specification fail with %.2f" % plain, plain > 5 * target.mean())
    sys.exit(0 if all(checks) else 1)
