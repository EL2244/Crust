"""Constants, rates, losses and bytes of the keys for the joined narrow test.

Run:  python3 narrow_joined_keys.py        (about four minutes)

1. The ramp at width 3.03, in squared steps of 2^-10. 2. Sample at each variance. 3. Rates of key generation: rests by importance sampling and a union
bound, as in rime_wider_checks.py, and the check on s2 by draws. 4. Ranges of codes and matrices, and the comparison on all D. 5. The new hop and the bits
lost, with the table for teams in _narrow_tables.txt (format of _local_tables.txt, from all-live/solve.py). 6. Added terms. 7. Bytes, rounds and streams. No lattice instance is priced here.
"""
import importlib
import sys
from fractions import Fraction as Fr
from math import ceil, comb, exp, log, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy import optimize, stats

import _circulant as CI
import _cores as CO
from _local_tables import TABLES

HERE, Q, bad = Path(__file__).resolve().parent, 8380417, []
sys.path[:0] = [str(HERE.parent / x) for x in ("rime", "all-live")]
divergence = importlib.import_module("_divergence").divergence


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(path, a, b, *swaps, **space):
    text = path.read_text()
    text = text[text.index(a):text.index(b)]
    for x, y in swaps:
        text = text.replace(x, y)
    space.update(__file__=str(path), __name__=path.name)
    exec(text, space)
    return space


ROWS = {"majority": dict(f=8, T=17, table="cores, ramp", code="25,8:2,3,7", b=20, cells=(7, 3), l=256),
        "helped": dict(f=12, T=25, table="cores, 25 sign", code="25,12:2,5,9", b=19, cells=(8, 4), l=260),
        "teams": dict(f=8, T=25, table="teams", code="25,8:2,3,7", b=20, cells=(8, 4), l=256)}
head, *body = (HERE / "_narrow_tables.txt").read_text().splitlines()
TABLES["teams"] = dict(zip(("B", "slope"), map(float, head.split("; ")[1:7:5])), h=4, n=12, order=181.0, table=[int(x, 16) for x in " ".join(body).split()])
N, T, f, g, BETA, RHO = 25, 17, 8, 9, (14840, 5904, 4183), Fr(303, 100) ** 2 * 2 ** 20
v, w = ceil(Fr("0.0005744") * RHO), ceil(Fr("11.18") * RHO)
npieces, ngroups = comb(N - f, g), comb(N - f, 3)
kept = lambda w: 1 / (Fr(1, npieces * v) + Fr(comb(g, 3) ** 2, ngroups) / w) / RHO
v0 = 1 / (1 / v + comb(g, 3) / w)
grid = log2(3 * npieces) + 1 - pi ** 2 * v0 / log(2)
emb, lamK = log2(1280) + np.logaddexp2(grid, -112.8), (npieces + ngroups) * (1280 * 2 ** -92.43 + 2 ** -118.1)
print(f"1. v {v:,}, w {w:,}; hidden pieces {npieces:,}, groups {ngroups}; kept variance less 1 {float(kept(w) - 1):.1e}; least deviation {sqrt(v0):.0f} steps; 3 n theta 2^{grid:.0f}; Lambda_emb 2^{emb:.2f}; Lambda_K 2^{log2(lamK):.1f}")
check("the hidden sum keeps 3.03^2, Lambda_emb is under 2^-102, and noise that is 1% narrower fails", kept(w) >= 1 > kept(Fr(99, 100) * w) and emb < -102)
left = {k: 1 / k - sum(BETA[a] * comb(k - 1, a) * comb(g - k, 2 - a) for a in range(3)) / 2 ** 20 for k in range(1, g + 1)}
r1 = (v * sum(comb(T - 1, k - 1) * comb(N - T, g - k) * x * x for k, x in left.items()) + w * sum((BETA[a] / 2 ** 20) ** 2 * comb(T - 1, a) * comb(N - T, 2 - a) for a in range(3))) / 2 ** 20
reach = log2(2 ** 20 * 2520 * 12.7 * (sqrt(v) * sum(comb(T - 1, k - 1) * comb(N - T, g - k) * abs(x) for k, x in left.items()) + sqrt(w) * comb(N - 1, 2) * max(BETA) / 2 ** 20))
print(f"   a rest has variance {r1:.4f}, {r1 * 2 ** 20 / RHO:.4f} of the hidden sum (printed 0.1394), and stays under 2^{reach:.1f} before its rounding; the whole s1 has deviation {sqrt(comb(N, g) * v) / 2 ** 10:.0f}")
check("the rest returns the printed 0.1394", round(float(r1 * 2 ** 20 / RHO), 4) == 0.1394)

if __name__ == "__main__":
    jobs = [(124000 ** 2, 12, 0), (-(-1183 ** 2 // 4), 1, 0), (124000 ** 2, 17, 0), (124000 ** 2, 25, 0), (2 ** 31, 1, 0), (w, 1, 0), (-(-1183 ** 2 // 9), 1, 0), (-(-1183 ** 2 // 13), 1, 0), (v, 1, 0), (55500, 1, 2 ** 70)]
    with Pool(2) as pool:
        got = [x[0] for x in pool.map(divergence, jobs, 1)]
    print("2. Sample:", ", ".join("%.0f: 2^%.2f" % (a / b, x) for (a, b, _), x in zip(jobs[:-1], got)), "| control, 2^-34 of mass moved: 2^%.2f" % got[-1])
    check("Sample keeps 2^-92.43 at all nine variances, and the control does not", max(got[:-1]) <= -92.43 < got[-1])

    K = sqrt(2 * 1700)
    C = part(HERE / "rime_wider_checks.py", "class Check", "def ring_sample", ("50 * ", "K * "), ("25 * ", "K / 2 * "), ("np.convolve(stats.gamma.pdf(x, 5), stats.gamma.pdf(x, 6, scale=b))[:len(x)]", "stats.gamma.pdf(x + step / 2, 5)"), K=K, np=np, stats=stats, optimize=optimize, sqrt=sqrt, log=log)["Check"](0)
    room = Fr(27, 2000) ** 2 * (Fr(124000 ** 2, 17) - Fr(64 * 1183 ** 2, 9))
    rests, at = N * comb(N - 1, T - 1), lambda x: float(x) / (256 * r1)
    union = [rests * C.chance(at(room) * s) for s in (1, 0.97, 1.03)]
    print(f"3. The test of a rest leaves {at(room) / 245:.3f} times the mean shift; union bound over {rests:,} rests {union[0]:.3f}, of which {rests * C.within(at(room)):.3f} by sampling and the rest by a Chernoff bound; {union[1]:.3f} and {union[2]:.3f} at 0.97 and 1.03 of this room")
    rng, tw = np.random.default_rng(1), np.exp(1j * np.pi * np.arange(256) / 256)
    auto = lambda x: (np.fft.ifft((np.abs(np.fft.fft(x * tw)) ** 2).sum(-2)) * np.conj(tw)).real
    a = np.concatenate([auto(rng.normal(size=(2000, 5, 256))) for _ in range(20)])
    level = 1.1 * (245 + K * sqrt(5))
    seen, model, wider = (49 * a[:, 0] + 2 * np.sqrt(1700 * (a[:, 1:128] ** 2).sum(1)) > 256 * level).mean(), C.within(level), C.within(level / 1.02)
    near = lambda p: abs(seen - p) < 3 * sqrt(p / 40000)
    check("control: whole rests in the ring fail at %.4f, the model gives %.4f, and %.4f at 2%% more variance" % (seen, model, wider), near(model) and not near(wider))
    om, ok = np.ceil(64 * np.cosh(0.9 * (np.arange(8) - 3.5))).astype(int), []
    for _ in range(20):
        k = rng.integers(0, 8, (2000, 6, 256))
        c = np.rint(auto(2.0 * k - 7))
        ok.append((om[k].sum(2).max(1) <= 91186) & (c[:, 0] <= 4 * 8602) & (np.abs(c[:, 1:128]).max(1) <= 4 * 781))
    s2, masks = np.mean(ok), stats.binom.sf(4, 138, 2 ** -10)
    print(f"   weights {om[4:].tolist()}, largest sum {256 * om.max():,}; the check on s2 passes {s2:.3f} of 40,000 keys; five masks of 138 fail with {masks:.1e}; a run passes {s2 * (1 - masks) * (1 - union[0]):.2f} or more on the ramp; kappa = 1 + 2^{log2((Q / (Q - 1)) ** 134 - 1):.2f}")
    check("the check passes 94% as printed, and kappa is under 1 + 2^-15", abs(s2 - 0.944) < 0.006 and (Q / (Q - 1)) ** 134 < 1 + 2 ** -15 and Q - 1 == 1023 << 13)

    signs = lambda shape: (rng.integers(0, 128, shape) < 90) * rng.choice([-1.0, 1.0], shape)
    fourth, room = np.arange(1280).reshape(5, 256) % 4 > 0, 0.0151 ** 2 * (124000 ** 2 / 12 - 16 * 1183 ** 2)      # a team has three signs at one place in four
    a = np.concatenate([auto(sum(signs((2000, 5, 256)) for _ in range(3)) + fourth * signs((2000, 5, 256))) for _ in range(10)])
    x = 49 * a[:, 0] + 2 * np.sqrt(1700 * (a[:, 1:128] ** 2).sum(1))
    piece = dict(majority=1, helped=0.998, teams=(x <= room).mean())
    check("teams: the test leaves %.3f times the mean shift, and a piece passes with %.4f; control: %.2f at nine tenths of this room" % (room / (49 * 1280 * 3.75 * 90 / 128), piece["teams"], (x <= 0.9 * room).mean()), piece["teams"] > 0.997 > 0.9 > (x <= 0.9 * room).mean())

    def lines(m, b):
        """kappa+ and kappa- of Lemma 3 on cores for each line of a matrix, without the 16."""
        steps, rows = CO.network(m)
        z, zero = {}, lambda ops: sum(x * z.get(i, 0) - (x < 0) * abs(x) for i, x in ops)
        for new, i, x, j, y in steps:
            z[new] = zero([(i, x), (j, y)])
        size = lambda r, s: sum(max(s * p[r], 0) * c for p, c in m["cols"])
        return [(ceil(size(r, 1) * 2 ** (23 - b) + size(r, -1) + (-zero(row.items()) - 1) * Q / 2 ** b), ceil(size(r, 1) + size(r, -1) * 2 ** (23 - b) + zero(row.items()) * Q / 2 ** b)) for r, row in enumerate(rows)]

    D = np.arange(Q, dtype=np.int64)
    rest = D * 2 ** 21 - (D * 2 ** 21 + Q // 2) // Q * Q
    print("4. Ranges (kappa+, kappa-): the code with its 16 | all codes and matrices for this f at b = 19 and 20, least sum | spares on any matrix, least and largest sum")
    for name, r in ROWS.items():
        code, small = [(p, m + 16) for p, m in CI.ranges(next(c for c in CI.CODES if c["name"] == r["code"]), r["b"])], [m for m in CO.MATRICES if m["f"] == r["f"]]
        other = [(p, m + 16) for b in (19, 20) for p, m in sum([lines(x, b) for x in small] + [CI.ranges(c, b) for c in CI.CODES if c["f"] == r["f"]], [])]
        spare = [y for x in small for y in lines(x, 21)]
        ends = [(p + 2280 + y, Q - m - 2280 - x) for p, m in code + other for x, y in spare]
        lo, hi = min(x for x, _ in ends), max(y for _, y in ends)
        s = lambda lo, hi: (-(-(lo * 2 ** 21 - rest) // Q), (hi * 2 ** 21 - rest) // Q)
        fits = lambda lo, hi: bool((s(lo, hi)[0] >= 0).all() and (s(lo, hi)[0] <= s(lo, hi)[1]).all() and (s(lo, hi)[1] < 2 ** 21).all())
        print("  ", name, code, "|", min(map(sum, other)), "|", min(map(sum, spare)), max(map(sum, spare)))
        check(f"{name}: all ranges are positive with sums of 64 or more, and 0 <= s- <= s+ < n on all D; control: not with hi = q + 8", min(map(sum, code + other)) >= 64 and min(map(min, code + other + spare)) >= 0
              and fits(lo, hi) and fits(max(x for x, _ in ends), min(y for _, y in ends)) and not fits(lo, Q + 8))

    M = part(HERE / "narrow_test_moment.py", '"""', 'print("1. Controls")')
    A = part(HERE.parent / "all-live" / "tables.py", '"""', "for row in rows():")
    print("5. Row: p^h; log2 Xi'; Lambda'/alpha'; largest log2 Xi; Lambda/alpha; Lambda_s | bits lost at 2^-128: the main bound; the open window")
    for name, r in ROWS.items():
        t = TABLES[r["table"]]
        h, n, al, R = t["h"], t["n"], t["order"], A["Rule"](t["B"], 10, [x / 2.0 ** 63 for x in t["table"]], 2.0 ** -57)
        worst = max(A["xi"](R, x, 1 - 64 * 1183 ** 2 * n / (h * 124000 ** 2), [al])[0][0] for x in range(h, n + 1))
        y = 2.1 * n * R.D0 * max(1, R.p / (1 - R.p)) + 2.0 ** -108
        lam, ls = 2.0 ** (65 + worst) + n * 2.0 ** 69 * al * al * y * y / (2 * (1 / R.p - 1)), n * 2.0 ** 69 * (2820 * 2 ** -92.43 + 2 ** -116)
        new = lambda m: 2.0 ** 69 * R.p ** h * M["xi"](8, m, 64, *r["cells"], 1 / 64, 0.9, 91186 / 64 / 256, 49 * 8602 + 2 * sqrt(1700 * 127) * 781) / 64
        ramp = name == "majority"
        outer = lambda x: ((x * (1 - 1 / al) + lam / al / log(2)) * (1 - 2 ** -14) + (ls + ramp * lamK) / log(2) - h * log2(piece[name])) + 128
        start = -128 + ramp * log2(1 + 2 ** -14)
        r["lost"] = outer(start * (1 - 1 / 64) + new(142.5) / log(2)) + log2(1 + 2 ** -15), outer(start)
        print("   %s: %.3f; %.1f; %.3f; %.1f; %.3f; %.4f | %.2f; %.2f" % (name, R.p ** h, log2(new(142.5) * 64 / R.p ** h) - 69, new(142.5), worst, lam / al, ls, *r["lost"]))
        check(f"{name}: the rule of the profile holds, fails one unit under the margin, and the open window lies " + ("under" if name == "teams" else "within 0.2 bit under") + " the 1.12 of local_cores_tables.out", new(142.5) < 0.2 and new(141.5) > 0.25 and (0 if name == "teams" else 0.92) < r["lost"][1] <= 1.12)
        if name == "teams":
            gamma, moved = 1 - 3 * 64 * 1183 ** 2 / 124000 ** 2, [x / 2.0 ** 63 + 2.0 ** -30 * (i == 100) for i, x in enumerate(t["table"])]
            fewer, off = A["xi"](R, 3, gamma, [al])[0][0], A["xi"](A["Rule"](t["B"], 10, moved, 2.0 ** -57), 4, gamma, [al])[0][0]
            check("the table for teams: gamma %.4f, pass rate %.6f, slope %.4f, n D_1 2^%.0f; controls: three makers %.1f, an entry moved by 2^-30 %.1f; one response alone lies at chi-square 2^%.0f" % (
                gamma, R.p, (-log(R.p) - R.B ** 2 / 2) / R.B, log2(y / 2.1), fewer, off, 2 * log2(R.norm(gamma))), abs((-log(R.p) - R.B ** 2 / 2) / R.B - t["slope"]) < 1e-3 and y < 0.021 and fewer > worst + 1 and off > worst + 3)

    print("6. Added terms, log2, at 2^128 calls, 2^69 attempts and 2^62 batches: calls of H'; links; weights; zero tests; nonces; the challenge")
    for name, r in ROWS.items():
        call = log2(14 * (2.0 ** -r["l"] * (1 + (name == "helped")) + float(Q) ** -11))
        print("   %s: %.1f; %.1f; %.1f; %.1f; %.1f; %.1f" % (name, 128 + call, 62 + log2(float(Q) ** -9 + (Q + 1) * 2.0 ** (43 - r["l"])), 128 - 252, 69 + log2(3 * (r["f"] + 2) + 3 * (r["f"] + 1)) - 206, log2(TABLES[r["table"]]["n"]) + 69 + 128 - 384, 69 + 128 - 384))
    check("weights cancel with under 2^-252, and a zero test passes with under 2^-206", float(Q) ** -11 + 2 * 2.0 ** -256 < 2.0 ** -252 and float(Q) ** -9 < 2.0 ** -206)

    SE = part(HERE / "seed_engine_costs.py", '"""', 'print("1. Controls")')
    sets = lambda size, more=2: comb(N, size) * (size - more) * 32 / N / 1e6
    check("controls: the set-up of seeds sends 73 and 21 MB and keeps 87 and 24, and Pingo deals 21 MB of pieces", [round(x) for x in (sets(13), sets(17), comb(24, 12) * 32e-6, comb(24, 8) * 32e-6, sets(9, 1))] == [73, 21, 87, 24, 21])
    print("7. Key generation: kB sent for signs of the key, parts, masks with their bits, test, public key, check; all; received; rounds; GB of streams | set-up MB sent; store MB")
    for name, r in ROWS.items():
        f_, ramp = r["f"], name == "majority"
        two, one, keys, flat = (2 * f_ + 1) / N, (f_ + 1) / N, comb(N - 1, f_), N > 3 * f_
        signs, tree, test = 3 * 1536 + 138 * 10 + 134 * 13 + 8, 138 * 9, 134 * (1 + 84 + 1)
        x = SE["batch"](N, f_, 1, residues=signs + tree + 6 * 768 + 128 * 1536 + 134 * 86, l=r["l"], flat=flat)
        sent = [23 / 8 * (3 * 1536 + 8) * two, 160 * (23 + 10 * ramp), 23 / 8 * (tree + signs - 3 * 1536 - 8) * two, 23 / 8 * test * two, (32 + 4416) * one, x["sent"]]
        down = 23 / 8 * (signs + tree + test) + (12 if name == "teams" else 24) * 3680 + 1600 * ramp + 4448 + x["down"]
        stream = 23 * keys * (signs + 138 * 8 + 134 * 84) + 23 * 1280 * ((11 if name == "teams" else 24) * comb(N - 2, f_) + keys) + x["stream"]
        setup, store = sets(N - f_) + ramp * (sets(9) + sets(3)) + flat * 0.121, 32e-6 * (keys + ramp * (comb(24, 8) + comb(24, 2)) + flat * 6380)
        print("   %s: %s; %.0f; %.0f; %d; %.0f | %.0f; %.0f" % (name, ", ".join("%.1f" % (y / 1e3) for y in sent), sum(sent) / 1e3, down / 1e3, 2 + 13 + (1 if flat else max(map(len, x["blocks"])) + 2), stream / 8e9, setup, store))
    print("   rests on the ramp, scaled from Pingo's counts by 5/11: %.1e additions, %.0f GB of streams and about %.0f GB of memory" % (5.3e10 * 5 / 11, 32 * 5 / 11, 6.5 * 5 / 11))
    sys.exit(1 if bad else 0)
