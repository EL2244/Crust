"""Solved tables beside the third figure of Table 3 in proofs/lower-bounds/reject-term.md, which is the certificate on one score for shifts of one length, read from a smooth model.

Run:  python3 reject_term_solved.py
Each cell takes the stored point of its third figure (widths, shares, pair and loss L, from reject_term_bytes.py). There the net shift has the length nu, and a test on the score
along it is seen through a term of share rho. A table keeps a score on the set where a polynomial is positive, and far on the side of the shift it thins scores to the target.
Newton's method on the dual in chi squared finds the polynomial, with all integrals in closed form. The table's loss is then read from the moments of its damped ratio at orders from 60 to 700, as in reject_term.py, and the budget
of the dual is lowered until Q passes lose at most L bits. On the line each count takes its own cap. Shifts have one length, all is over the reals, and edges are free.
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from _capped_noise import Table
from _term_targets import herm, solve

here = Path(__file__).resolve().parent
text = (here / "reject_term_bytes.py").read_text()
exec(text[:text.index("CAPS, LEAST = ")])
Z, phi = np.arange(-30, 30, 0.01) + 0.005, lambda x: np.exp(-x * x / 2) / ROOT


class Solved:
    """A table for a score with mean nu beside a term of share rho. Under end it keeps the scores where c0 + sum b_j h_j is positive, and over end its ratio to the target is 1."""

    def __init__(t, nu, rho, end, n):
        t.nu, t.end, t.n, t.j, t.grid = nu, end, n, np.arange(1, n + 1), np.arange(-9, end + 1e-9, 0.004)
        t.up, t.h, t.tail = (1 + rho) ** t.j, herm(n, t.grid)[1:], herm(n, np.array([end]))[:-1, 0] * phi(end) / np.sqrt(t.j)

    def read(t, b, size):
        """The value of the dual at b, the means of h_0 to h_n on the kept set, the slope of c0, the roots and all jumps."""
        norm = math.sqrt(b * b @ t.up)
        c0 = (1 + b @ t.tail + size * norm) / ndtr(t.end)
        w = c0 + b @ t.h
        at = np.nonzero((w[1:] > 0) != (w[:-1] > 0))[0]
        x = t.grid[at] - w[at] * 0.004 / (w[at + 1] - w[at])
        for _ in range(4):
            h = herm(t.n, x)
            x = np.clip(x - (c0 + b @ h[1:]) / (b * np.sqrt(t.j) @ h[:-1]), t.grid[at], t.grid[at + 1])
        edge, jump = np.append(x, t.end), np.append(np.where(w[at + 1] > 0, 1.0, -1.0), -1.0 * (w[-1] > 0))
        h, means = herm(t.n, edge), [float(w[0] > 0) + jump @ ndtr(t.nu - edge)]
        for i in range(t.n):
            means.append((t.nu * means[i] + jump @ (h[i] * phi(edge - t.nu))) / math.sqrt(i + 1))
        means = np.array(means)
        return c0 * means[0] + b @ means[1:], means, (t.tail + size * t.up * b / norm) / ndtr(t.end), x, (edge, jump, float(w[0] > 0))

    def newton(t, b, size):
        damp = 1e-9
        for _ in range(150):
            old, means, g, x, t.kept = t.read(b, size)
            norm, h = math.sqrt(b * b @ t.up), herm(t.n, x)
            side = (h[1:] + g[:, None]) * np.sqrt(phi(x - t.nu) / np.abs(b * np.sqrt(t.j) @ h[:-1]))
            hess = side @ side.T + means[0] * size / ndtr(t.end) * (np.diag(t.up / norm) - np.outer(t.up * b, t.up * b) / norm**3)
            d, grad, t.p = np.sqrt(np.diag(hess)), means[1:] + means[0] * g, means[0] / ndtr(t.end)
            while damp < 1e4:
                step = -np.linalg.solve(hess / np.outer(d, d) + damp * np.eye(t.n), grad / d) / d
                if t.read(b + step, size)[0] <= old + 1e-15:
                    break
                damp *= 10
            if damp >= 1e4 or -grad @ step < 1e-17:
                break
            b, damp = b + step, max(damp / 100, 1e-14)
        return b

    def loss(t, rho, lq):
        """Bits that 2^lq passes lose at level 204 beside a term of share rho, at the best order."""
        (edge, jump, left), r, sd = t.kept, (1 + rho) ** -0.5, (rho / (1 + rho)) ** 0.5
        d = np.exp(t.nu * r * Z - (t.nu * r) ** 2 / 2) * (left + ndtr(((r * Z + t.nu * sd * sd)[:, None] - edge) / sd) @ jump) / t.p - ndtr((t.end - r * Z) / sd)
        d = np.maximum(d, -1 + 1e-15)
        psi = lambda a: phi(Z) * 0.01 @ np.where(np.abs(a * d) < 1e-4, a * (a - 1) / 2 * d * d, np.expm1(np.minimum(a * np.log1p(d), 700)) - a * d)
        return min(LEVEL / a + 2.0**lq * math.log1p(psi(a)) / (a * LN2) for a in np.geomspace(60, 700, 60))


def table(nu, rho, bits, lq, seen=None):
    """-ln of the share that the best of four solved tables keeps, and the bits that it loses beside the term seen."""
    ld, found = best_ld(("R", bits), lq), [(math.inf, math.inf)]
    n = int(min(30, -ld / math.log2(1 + rho) + 5))
    start = solve(nu, rho, ("chi", 2.0**ld), n)[1][:n] * (-1.0) ** np.arange(1, n + 1)
    for end in (3, 4, 5, 6):
        t, low, high, b = Solved(nu, rho, end, n), -0.5, 1.5, start
        for _ in range(8):
            b = t.newton(b, 2.0 ** ((ld - (low + high) / 2) / 2))
            if t.loss(rho, lq) <= bits:
                found.append((-math.log(t.p), t.loss(seen or rho, lq)))
                high = (low + high) / 2
            else:
                low = (low + high) / 2
    return min(found)


def cell(job):
    """Attempts of the third figure and of a solved table, the length, the share and the bits lost."""
    name, cen, cap = job
    lq, bits, s1, sa, sb, nb, theta, x2 = cheapest(name, cap, cen, "table", 1)
    make = partial(staged, name, bits=bits, s1=s1, sa=sa, sb=sb, nb=nb, cen=cen)

    @lru_cache(None)
    def best(lq):
        th, net, _, _, up = spread(make(lq), theta, x2)
        size = np.linalg.norm(net, axis=0)
        rho = 1 / ((net / size) ** 2 / (1 + th)[:, None]).sum(axis=0) - 1
        return min((*table(size[i], rho[i], bits, lq), size[i], rho[i]) for i in np.argsort(up)[:2])
    model = at(cap, lq, lambda lq: smooth(make(lq), theta, x2, "table"))[1]
    assert abs(model - math.log(least(name, cap, cen, "table")[1])) < 1e-9
    lq, ln = at(cap, lq, lambda lq: SETS[name][0] * best(lq)[0])
    return math.exp(model), math.exp(ln), *best(lq)[2:], best(lq)[1], bits, lq


if __name__ == "__main__":
    caps, rows = (24, 26, 28, 30, "line"), (("13", 0), ("17", 0), ("14 of 20", 0), ("13 of 25", 0), ("13 of 25", 1), ("17 of 25", 0), ("17 of 25", 1))
    jobs = [(*row, cap) for row in rows for cap in caps]
    with ProcessPoolExecutor() as pool:
        got = dict(zip(jobs, pool.map(cell, jobs)))
    print("attempts for a pass: the third figure; a solved table (per cent over it; length nu, share rho). Caps 2^k: %s" % (caps,))
    for row in rows:
        print("  %s, %s: " % (row[0], "centred" if row[1] else "plain") + " | ".join("%.3g; %.3g (%+.0f; %.3f, %.0f)" % (a, b, 100 * (b / a - 1), nu, rho) for cap in caps for a, b, nu, rho, *_ in [got[(*row, cap)]]))
    over = lambda names: [100 * (r[1] / r[0] - 1) for job, r in got.items() if job[0] in names]
    print("solved tables over the third figure: %+.0f to %+.0f%% at 17 of 25, %+.0f to %+.0f%% in the other rows" % (*(f(over(["17 of 25"])) for f in (min, max)), *(f(over(["13", "17", "14 of 20", "13 of 25"])) for f in (min, max))))
    check("each cell has a table that loses at most its bits", all(r[4] <= r[5] for r in got.values()))
    check("on the line Q times the count of a solved table is 2^44 within 0.05 bit", all(abs(r[6] + math.log2(r[1]) - 44) < 0.05 for job, r in got.items() if job[2] == "line"))
    between = []
    for head, words in json.loads((here / "_reject_term_tables.json").read_text()).items():
        nu, rho, lq = (float(x) for x in head.split(","))
        stored = Table(np.array([1.0 if set(y) == {"f"} else int(y, 16) / 16 ** len(y) for y in words.split()]), nu)
        between.append((-max(x[0] for x in certify(nu, rho, ("R", 2), lq, 60)), table(nu, rho, 2, lq)[0], -math.log(stored.p)) if lq < 40 else (0, 0, 0))
    print("-ln of the share kept at the points of the stored tables under 2^40: certificate, solved table, stored table: " + " | ".join("%.4f %.4f %.4f" % x for x in between if x[0]))
    check("there the solved table lies between the certificate and the stored table", all(a <= b <= c for a, b, c in between))
    half = table(0.107, 11, 2, 30, 5.5)[1]
    check("control: beside half its term the table for 0.107, 11 and 2^30 loses over 2 bits", half > 2)
    print("\n%d of %d checks hold" % (sum(a for a, _ in seen), len(seen)))
    sys.exit(0 if all(a for a, _ in seen) else 1)
