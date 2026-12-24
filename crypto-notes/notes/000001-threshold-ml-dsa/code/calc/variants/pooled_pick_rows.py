"""The rows of specs/glaze-pooled-pick.md: reserve, mean, line and integer coefficients of the envelope, with the printed prices that a run must meet.

Run: python3 pooled_pick_rows.py   (about five minutes)
For each row the script takes the mean that the specification prints, and holds it against the variance of pooled_pick_costs.py, raised where Lemma 5 of the proof asks for more. It fixes a_4 to an integer on the scale of the line, fits the other
coefficients, rounds them, and takes the first whole R above the whole part of the length of room() in _pooled_pick.py, in steps of max(1, R // 200), that its two spectra allow. No lower R is tried. Checks: the rounded envelope lies over 1.016 times the weight plus 4.1 units on a fine grid,
the premises of Lemma 5 hold, the mean lies at most 0.02% under the model's, and all integers are those of the specification's Tables 1 and 3. The means are fixed on a variant of the model,
which leaves rows 5 to 7 with up to 1.2% of room. The prices of rows from 11 on are those of the faster steps in pooled_pick_costs.py, with a first test of three rounds and a verdict. Rounds and kB after the message take each nonce as committed before it. Control: a_0 lowered by 0.004 fails the first check on each row.
"""
from pathlib import Path
text = (Path(__file__).resolve().parent / "pooled_pick_costs.py").read_text().split("ok = True")[0]
exec(text)
from scipy.optimize import linprog, brentq
from scipy.special import logsumexp, log_ndtr
P, He = 524243 * 2 ** 53 + 1, pp.He
ROWS = ((1, gr.F65, gr.WIDE, 5, 7, 1.66, 105, 110000, 24000, 16), (2, gr.F65, gr.WIDE, 7, 10, 1.856, 840, 115000, 25000, 16), (3, gr.F87, gr.NARROW, 5, 7, 1.66, 105, 90000, 21000, 8),
        (4, gr.F87, gr.NARROW, 7, 10, 1.856, 840, 95000, 21000, 8), (5, gr.F87, gr.NARROW, 17, 25, 2.4024, ALL, 105000, 24000, 32),
        (6, gr.F65, gr.WIDE, 13, 19, 2.246, 352716, 125000, 27000, 64), (7, gr.F65, gr.WIDE, 17, 25, 2.4024, ALL, 132500, 28500, 128))


def end(v, K, R):
    """The score up to which the envelope covers the weight."""
    w, s = v * (1 + pp.DELTA), np.sqrt(v)
    return brentq(lambda h: np.log(K / R) + logsumexp(pp.LMASS + log_ndtr(-(h - pp.ROOM * w) / np.sqrt(pp.ROOM * w)) + (pp.ROOM - 1) * w / 2 - np.log(1 + (h - w) / w)) + pp.LOSS, 1.5 * v, v + 17 * s)


def fitted(v, hi, eps, lam, a4, a3=None):
    x, g = np.linspace(-1.4 * hi, hi, 400), 1 + pp.SPREAD * np.linspace(-1, 1, 9)
    A = np.vstack([-np.array([He(n, x, y * v) for n in range(5)]).T for y in g]); b = np.concatenate([-(pp.FIT * pp.OVER * np.exp(x - y * v / 2) + eps) for y in g])
    c = np.array([1., 0, 0, 0, 0]) + lam * np.array([He(n, np.array([hi]), v)[0] + He(n, np.array([-hi]), v)[0] for n in range(5)])
    return linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * 3 + [(a3, a3), (a4, a4)]).x


def on_sphere(v, K, a, hi, d=200, n=600):
    s, w = np.sqrt(v), v * (1 + pp.DELTA); rho = np.linspace(0.8, 2.1, 9); lr = (d / 2 - 1) * np.log(rho) - d * rho / 2; lr -= logsumexp(lr)
    g0 = np.array([-2., 0, 2, 4, 6, 8, 10]); lg = -g0 * g0 / 2; lg -= logsumexp(lg)
    x = np.linspace(-12.5 * s, 12.5 * s, 801); Pk = np.array([sum(a[i] * He(i, x, y) for i in range(5)) for y in w])
    G = 1.6 * K * a[0] + 2.4 * np.exp(hi - v / 2); j = np.minimum(Pk / (G / n), n - 1.001); lo = np.floor(j).astype(int); f = j - lo; tot = np.zeros(n); over = 0
    for r, l, sh in [(r, p + q, pp.MU / 16 * s * g) for r, p in zip(rho, lr) for g, q in zip(g0, lg) if p + q > -62]:
        u2 = (x[None] - sh) ** 2 / (pp.ROOM * w[:, None] * r * 256); lw = np.where(u2 < 1, 126.5 * np.log1p(-np.minimum(u2, 1 - 1e-12)), -1e9)
        m = np.exp(lw - logsumexp(lw, axis=1)[:, None] + pp.LMASS[:, None])
        pm, o = pp.power(np.bincount(lo.ravel(), (m * (1 - f)).ravel(), n) + np.bincount(lo.ravel() + 1, (m * f).ravel(), n), m[Pk > G - G / n].sum(), K, n)
        tot += np.exp(l) * pm; over += np.exp(l) * o
    y = np.arange(n) * G / n; t1 = np.cumsum(tot[::-1])[::-1]; t2 = np.cumsum((tot * y)[::-1])[::-1]
    return float(y[np.flatnonzero((t2 - y * t1 + over * 2 * G) / np.maximum(y, 1e-9) < np.exp(-pp.LOSS) / 2)[0]])


def covers(v, hi, eps, a):
    x = np.linspace(-3 * hi, hi, 40001)
    return all((sum(a[i] * He(i, x, y * v) for i in range(5)) >= pp.OVER * np.exp(x - y * v / 2) + eps).all() for y in 1 + pp.SPREAD * np.linspace(-1, 1, 85))


def printed():
    """The last numbers of each row of the specification's tables, by row."""
    lines = (Path(__file__).resolve().parents[3] / "specs" / "glaze-pooled-pick.md").read_text().splitlines()
    cells = [[x.strip().replace(",", "") for x in line.split("|")[1:-1]] for line in lines if line.startswith("| ")]
    return {int(c[0]): [int(x) for x in c[-9:] if x.isdigit()] for c in cells if len(c) in (7, 14) and c[0].isdigit() and c[-1].isdigit() and int(c[0]) < 20}


ok, SPEC = True, printed()
print("number, format, T, N, dev1, dev2 | reserve, mean, the model's mean | K, R, n0, a0, a1, a2, alpha, a4 | v | kB sent; received, nonces, rounds, kB after the message")
RADICES = {8: [8], 16: [4, 4], 32: [6, 6], 64: [8, 8], 128: [5, 5, 6]}      # rows from 11 on: the coarse first test, whose gap of 538 units shortens the line, and these levels
for number, fmt, widths, t, n, var, rests, first, second, K in ROWS + tuple((r[0] + 10,) + r[1:] for r in ROWS):
    room = 1 - 538 / 32768 * (number > 10)
    plain = variance(fmt, widths, var, rests, first, second, t)
    w0 = float(Line(gr.Row(fmt, widths, t, 25, t, first, second, 0, 0, 0, 11), 45000).row.omega2)
    reserve = int(np.ceil(w0 * 1e4))
    while True:
        mean = int(np.ceil(max(plain * (1 - w0) / (1 - reserve / 1e4), t * 0.038 ** 2 / 0.58) / (t * fmt.tau) * 2 ** 27))
        least = np.sqrt(0.58 * fmt.tau * mean / 2 ** 27)      # the least deviation of one party's score under the caps
        if np.sqrt(reserve / 1e4) * least >= 0.0071:
            break
        reserve += 1
    model, mean = mean, SPEC[number % 10][1]
    least = np.sqrt(0.58 * fmt.tau * mean / 2 ** 27)
    v = t * fmt.tau * mean / 2 ** 27
    R0, _, _, a = pp.room(round(v, 4), K, 4)
    found, R = None, int(np.floor(R0))
    while found is None:
        R += max(1, R // 200); eps, hi, step = 4.1 * R / 32768, end(v, K, R), 4 * R * 2 ** 54 / (P - 1)
        for A4 in (int(np.floor(a[4] / step)), int(np.ceil(a[4] / step))):
            for lam in (3e-4, 2e-3):
                b = fitted(v, hi, eps, lam, A4 * step)
                if b is None:
                    continue
                alpha = int(round(b[3] / (2 * A4 * step) * 2 ** 15)); b = fitted(v, hi, eps, lam, A4 * step, 2 * A4 * step * alpha / 2 ** 15)
                ints = [int(np.ceil(b[0] * 2 ** 20)) + 64, int(round(b[1] * 2 ** 20)), int(round(b[2] * 2 ** 20))]
                b = [x / 2 ** 20 for x in ints] + [2 * A4 * step * alpha / 2 ** 15, A4 * step]
                if (found is None or b[0] < found[0][0]) and covers(v, hi, eps, b) and on_sphere(v, K, b, hi) <= R * room and pp.peak(v, K, b, 1.7 * R) <= R * room:
                    found = (b, ints, alpha, A4)
    b, ints, alpha, A4 = found
    n0 = 14 if v <= 0.3 else 15
    cost = price(fmt, R, b[0], passes(fmt, first, second), K, 4, None, True, t, 1, RADICES[K] if number > 10 else None, number > 10)
    print("%d, %s, %d, %d, %d, %d | %d, %d, %d | %d, %d, %d, %d, %d, %d, %d, %d | %.4f | %.0f; %.0f, %.2f, %.1f, %.1f" % (number, fmt.name, t, n, first, second, reserve, mean, model, K, R, n0, *ints, alpha, A4, v, *cost[:5]), flush=True)
    ok &= mean >= 0.9998 * model and np.sqrt(reserve / 1e4) * least >= 0.0071 and SPEC[number][-6:] == [R, *ints, alpha, A4] and SPEC[number % 10][:3] == [reserve, mean, K]
    ok &= least >= 0.038 and not covers(v, hi, eps, [b[0] - 0.004] + b[1:]) and 70 - np.log2(R) - 40 - n0 >= 5
print("ok" if ok else "FAIL")
assert ok
