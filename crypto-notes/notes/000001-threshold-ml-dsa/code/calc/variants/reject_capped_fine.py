"""A finer search behind the bounds of proofs/lower-bounds/reject-capped.md: Tables 1 and 2, unequal pieces, and the bounds of sections 5 and 6.

Run: python3 reject_capped_fine.py   (about eleven minutes on four cores)
A bound is the theorem's count against the hard pair, the widths of the key, the order and (in the rows "level") the loss that serve
the proof best. reject_capped.py takes these from a grid, which can only miss the proof's best choice and so reads too high. Here they
are searched with no grid: from the best points of a wide scan, by boxes that shrink. The theorem's own free numbers may be any that
meet its conditions. This script picks them more closely (K in steps of 0.01, s_b with no margin, beta-bar with no floor on
Gaussian keys, and ten choices of rho' on each block), which raises a count. The model, widths and pairs are those of
reject_capped.py, with the broken line of reject-gauss.md from rho_2 = 0.5 to 16. The search is local, so a count is a minimum found and
not a proved one. Unequal pieces take the lower convex envelope over real shares of the parties.
"""
import itertools
import json
import math
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, linprog, minimize_scalar
from scipy.special import gammaln, ndtr

HERE = Path(__file__).resolve().parent
text = (HERE / "reject_capped.py").read_text()
B = {"__name__": "bounds", "__file__": str(HERE / "reject_capped.py")}
exec(text[:text.index("\nCAPS = (18")], B)
TAU, D, H, REF, ROOMY, lt, hazard = (B[x] for x in ("TAU", "D", "H", "REF", "ROOMY", "lt", "hazard"))
LINES = {"hard": [(0.5, 11.2 * (11.2 / 6.3)**(math.log(2) / math.log(1.41)))] + B["HARD"] + [(8, 0.83), (16, 0.455)], "level": B["GATES"]}
COARSE, FINE = B["KS"], np.arange(0.05, 10.6, 0.005)
discount = lambda s: np.exp((gammaln(H) - gammaln(H - s)) / s) / H


def table(kind, q, level):
    B["KS"] = FINE
    out = B["least_mass"](kind, q, level)
    B["KS"] = COARSE
    return out


def keeps(e0, hinted, used, q, tb, floor, ks):
    """-ln of what one party keeps by Theorem 1, and the best K. By block: e0 is E_b at the hard pair, hinted is 1 - (rho^0 / rho)^2 and used is (rho' / rho^0)^2 - 1."""
    lm, eta, _, more = tb
    e, beta = e0 * (1 + used), (1 + used) * hinted
    d, scale = np.sqrt(more * D * beta / q), np.sqrt(e / (1 + TAU * e / D))
    sig, mid, u = np.sqrt(1 + np.maximum(beta.max(axis=1, keepdims=True), floor) / q), ks.mean(), np.full_like(e, math.sqrt(0.5))
    for _ in range(2):  # the direction: along what is left of the shift
        net = np.maximum(scale * np.sqrt(discount(np.clip(u * scale * hazard(mid + (u * scale).sum(axis=1, keepdims=True)) / 2, 1e-6, 12))) - d, 0)
        u = net / np.maximum(np.sqrt((net**2).sum(axis=1, keepdims=True)), 1e-300)
    k = ks[None, :]
    half = hazard(k + (u * scale).sum(axis=1, keepdims=True)) / 2  # A_b is at most scale, so s_b = e_b scale_b h / 2 meets the condition
    x, fits = 0, True
    for b in (0, 1):
        s = u[:, [b]] * scale[:, [b]] * half
        fits, s = fits & (s <= 12), np.clip(s, 1e-6, 12)  # the theorem asks s_b < H_b
        x = x + u[:, [b]] * scale[:, [b]] * np.sqrt(np.exp((gammaln(H[b]) - gammaln(H[b] - s)) / s) / H[b])
    sim = sig * k + (sig * (u * d).sum(axis=1, keepdims=True) + sig - 1) / np.sqrt(ndtr(sig * k))
    gain = np.where(fits, np.interp(sim, FINE, lm, right=-700) - lt(k + x), -700)
    return np.maximum(gain.max(axis=1) - math.log((1 + eta) / (1 - eta)), 0), ks[gain.argmax(axis=1)]


class Cell:
    """One bound. kind is ("H", error times Q), ("R", bits lost) or ("level",); rest is "gauss" or "any" (log-concave, or bounded by 8 rho^0)."""

    def __init__(self, t, lq, kind, widths, rest="gauss", level=204, line=None):
        self.t, self.q, self.kind, self.rest, self.level = t, 2.0**lq, kind, rest, level
        self.unit = TAU * D * t / np.array(widths, float)**2
        self.x, self.y = np.log(line or LINES["level" if kind[0] == "level" else "hard"]).T
        self.ks = np.arange(0.1, 9.6, 0.04)

    def read(self, p, bits, order, ks=None):
        """p has the rows (ln rho^0_2, y_1, y_2), where block b is hinted by the share min(1, r_b e^y_b) for r_b = d_b / (Q E_b)."""
        tb = table(self.kind if self.kind[0] == "H" else ("R", bits, order * self.level / bits), self.q, self.level)
        wider = B["level"](bits) if self.kind[0] == "level" else 1.0
        e0, ks = self.unit * (wider * np.exp(np.c_[np.interp(p[:, 0], self.x, self.y), p[:, 0]]))**2, self.ks if ks is None else ks
        return self.at_keys(e0, np.minimum(1, D / (self.q * e0) * np.exp(p[:, 1:])), tb, ks)

    def at_keys(self, e0, hinted, tb, ks):
        if self.rest == "any":
            return (*keeps(e0, 1 + 0 * e0, 0 * e0, self.q, tb, 64, ks), tb[2])
        wide = hinted / np.maximum(1 - hinted, 1e-9)
        best, at = np.full(len(e0), -1.0), np.zeros(len(e0))
        for u in itertools.product(enumerate((300, 170, 100, 55, 30, 17, 10, 5, 3, 1)), repeat=2):
            new = np.all([(wide[:, b] > u[b][1]) | (u[b][0] == 0) for b in (0, 1)], axis=0)
            if new.any():
                v, k = keeps(e0[new], hinted[new], np.minimum(wide[new], [u[0][1], u[1][1]]), self.q, tb, 0, ks)
                at[new], best[new] = np.where(v > best[new], k, at[new]), np.maximum(v, best[new])
        return best, at, tb[2]

    def box(self, p, step, bits, order):
        pts = p + np.array(list(itertools.product(*[np.arange(-2, 3) * s if s else [0.0] for s in step])))
        pts[:, 0] = np.clip(pts[:, 0], self.x[0], self.x[-1])
        near = self.x[np.abs(self.x - p[0]).argmin()]  # a corner of the line is often best
        pts = np.vstack([pts, np.c_[np.full(len(pts) // 5, near), pts[:len(pts) // 5, 1:]]])
        v = self.read(pts, bits, order)[0]
        return pts[v.argmin()], v.min()

    def wide(self):
        ys = (-9, -1, -0.5, -0.25, 0, 0.25, 0.5, 1, 9) if self.rest == "gauss" else (0.0,)
        return np.array(list(itertools.product(np.union1d(np.arange(self.x[0], min(self.x[-1], 1.3), 0.04), self.x), ys, ys)))

    def least(self):
        """The least -ln of what a party keeps, with the pair, the shares hinted, the loss and the order over level / loss."""
        bits, order, scan = (1.5 if self.kind[0] == "level" else self.kind[1]), math.inf, self.wide()
        v, k, _ = self.read(scan, bits, order)
        if v.min() == 0:
            return 0.0, scan[v.argmin()], bits, order, 0.0
        self.ks = np.arange(max(0.1, k[v.argmin()] - 1.3), min(9.6, k[v.argmin()] + 1.1), 0.02)
        starts = [scan[v.argmin()]]  # other valleys: a block hinted whole, and another pair
        for part in (scan[:, 1] == 9, scan[:, 2] == 9, scan[:, 1:].max(axis=1) < 9, np.abs(scan[:, 0] - starts[0][0]) > 0.06):
            i = np.where(part, v, np.inf).argmin()
            if part.any() and v[i] < 1.15 * v.min() and all((scan[i] != z).any() for z in starts):
                starts.append(scan[i])
        found = []
        for p in starts:
            step = np.r_[0.03 * (len(self.x) > 1), 0.2 * (p[1:] < 9) * (self.rest == "gauss")]  # a block that is hinted whole stays so
            p, b, a = np.r_[p[0], np.maximum(p[1:], -2)], bits, order
            for turn in range(7):
                if turn in (0, 2, 4) and self.kind[0] != "H":
                    one = lambda b, a: self.read(p[None], b, a)[0][0]
                    if self.kind[0] == "level":
                        b = min((0.6, 3.0, minimize_scalar(lambda z: one(z, a), bounds=(0.6, 3), method="bounded", options=dict(xatol=0.01)).x), key=lambda z: one(z, a))
                    a = min((math.inf, math.exp(minimize_scalar(lambda z: one(b, math.exp(z)), bounds=(0.03, 6), method="bounded", options=dict(xatol=0.02)).x)), key=lambda z: one(b, z))
                for _ in range(6):  # move the box until its best point lies inside
                    new, val = self.box(p, step, b, a)
                    inside, p = np.all(np.abs(new - p) <= 1.5 * step), new
                    if inside:
                        break
                step = step / 2.2
            v, _, add = self.read(p[None], b, a, np.arange(0.1, 9.6, 0.01))
            found.append((v[0], p, b, a, add))
        return min(found, key=lambda z: z[0])

    def count(self):
        v, p, b, a, add = self.least()
        return 1 / min(1, math.exp(-self.t * v) + self.t * add), p, b, a

    def grid(self, widths):
        lq = math.log2(self.q)
        if self.kind[0] == "level":
            return min(B["bound"](self.t, lq, ("R", b), widths, B["level"](b), pairs=B["EVEN"]) for b in B["LOSSES"])
        return B["bound"](self.t, lq, self.kind, widths, rest=self.rest, level=self.level)


def both(job):
    cell = Cell(*job)
    return cell.count()[0], cell.grid(job[3])


def missed(job):
    """The count on the keys, orders and losses of the grid, with the theorem's numbers picked as here."""
    cell, level = Cell(*job), job[2][0] == "level"
    found = []
    for bits in B["LOSSES"] if level else (job[2][1],):
        e0, wide, _ = B["keys"](cell.t, cell.q, job[3], B["level"](bits) if level else 1.0, cell.rest, pairs=B["EVEN" if level else "PAIRS"])
        for a in (1.5, 2, 3, 5, 10, 30, math.inf) if job[2][0] != "H" else (0,):
            tb = table(job[2] if a == 0 else ("R", bits, a * cell.level / bits), cell.q, cell.level)
            near = np.argsort(cell.at_keys(e0, 1 - 1 / (1 + wide), tb, np.arange(1.5, 5.5, 0.08))[0])[:40]
            found.append(cell.at_keys(e0[near], 1 - 1 / (1 + wide[near]), tb, np.arange(0.1, 9.6, 0.01))[0].min())
    return math.exp(cell.t * min(found))


def first_width(job):
    """The larger of the bound and the verifier's refusals on z is least where both meet."""
    t, lq, kind, second = job
    refused = lambda w: (1 - 2 * ndtr(-524091 / w))**-1280
    w = brentq(lambda w: math.log(Cell(t, lq, kind, (w, second)).count()[0] / refused(w)), 124000, 200000, xtol=30)
    return min(refused(w), Cell(t, lq, kind, (w, second)).count()[0]), w


def kept(job):
    """-ln of what a party keeps at two bits lost, if r_b = d_b / (Q E_b) at its hard pair. It reads pair, widths and shares through r alone."""
    lq, r = job
    return Cell(1, lq, ("R", 2), np.sqrt(TAU * 2.0**lq * np.array(r)), line=[(1, 1)]).least()[0]


def envelope(t, lq, widths, rs, f, step=0.005):
    """The least mean of f over parties whose shares have the mean 1, and the points that carry it. A value of r and a hard pair fix both shares of a party."""
    a, b = np.log(LINES["hard"]).T
    x = np.union1d(np.arange(a[0], 1.4, step), a)
    need = TAU * t * 2.0**lq * np.exp(2 * np.c_[np.interp(x, a, b), x]) / np.array(widths, float)**2  # the shares at r = 1
    lp = linprog(np.repeat(f, len(x)), A_ub=(np.array(rs)[:, None] * need).reshape(-1, 2).T, b_ub=[1, 1], A_eq=np.ones((1, len(f) * len(x))), b_eq=[1])
    return lp.fun, [(lp.x[i], i // len(x), *(rs[i // len(x)] * need[i % len(x)]), f[i // len(x)]) for i in np.flatnonzero(lp.x > 1e-9)]


def saved(job):
    """The share of the attempts that unequal pieces save for the cut on a part of the shift."""
    rs = np.array(list(itertools.product(np.geomspace(0.25, 1, 50), repeat=2)))
    f = B["cut_one"](np.sqrt((D / 2.0**job[1] * (1 / rs - 1)).sum(axis=1)), 2.0**job[1], 2)
    x, (a, b) = np.arange(0, 1, 0.0005), np.log(LINES["hard"]).T
    return 1 - math.exp(job[0] * envelope(*job, rs, f, 0.02)[0]) / B["cut"](job[0], job[1], 2, job[2], pairs=np.exp(np.c_[np.interp(x, a, b), x]))


def uneven(t, lq, widths, low, pool):
    """The envelope of the theorem's counts. r runs over a grid, then over steps that halve beside the points that carry the envelope."""
    side = np.geomspace(low, 1.05, 20)
    new, rs, f, counts, step = list(itertools.product(side, side)), [], [], [], math.sqrt(side[1] / side[0])
    while step > 1.001:
        rs, f = rs + new, f + pool.map(kept, [(lq, r) for r in new], 1)
        least, carry = envelope(t, lq, widths, rs, f)
        if counts and least > counts[-1] - 5e-5 / t:
            step = math.sqrt(step)
        counts.append(least)
        new = [(rs[i][0] * step**u, rs[i][1] * step**v) for i in sorted({x[1] for x in carry}) for u in (-1, 0, 1) for v in (-1, 0, 1) if u or v]
    assert all(1.07 * low < min(rs[x[1]]) for x in carry)
    return math.exp(t * counts[0]), math.exp(t * counts[-1]), carry


if __name__ == "__main__":
    one, two, two_bits, level = (19, 20, 22, 24, 30, 44, 64), (20, 22, 24, 30, 40, 44), ("R", 2), ("level",)
    rows = [(f"Table 1, {name}", [(17, c, kind, REF, rest) for c in one]) for name, kind, rest in (
        ("error 1/Q, log-concave key", ("H", 1), "any"), ("error 1/Q, Gaussian key", ("H", 1), "gauss"), ("error 133/Q, Gaussian key", ("H", 133), "gauss"),
        ("8 bits lost, Gaussian key", ("R", 8), "gauss"), ("2 bits lost, log-concave key", two_bits, "any"), ("2 bits lost, Gaussian key", two_bits, "gauss"))]
    rows += [(f"Table 2, T = {t}, {name}", [(t, c, kind, ROOMY) for c in two]) for t in (9, 13, 17) for name, kind in (("2 bits lost", two_bits), ("level", level))]
    own = json.loads((HERE / "_rime_capped_rows.json").read_text())["rows"]
    widths = lambda sa, sb, nb, s1: (s1, (((1536 - nb) / sa**2 + nb / sb**2) / 1536)**-0.5)
    rows += [("level at the signer's own widths, T = 9, 13, 17 at 2^24 and 2^30, 17 at 2^20",
              [(t, c, level, widths(*own["rung 3|%d" % t][c - 18][4:])) for t, c in ((9, 24), (13, 24), (17, 24), (9, 30), (13, 30), (17, 30), (17, 20))])]
    rows += [(f"2 bits lost at the level {lv}, T = 17, 2^20, 2^24, 2^30, 2^64", [(17, c, two_bits, REF, "gauss", lv) for c in (20, 24, 30, 64)]) for lv in (100, 64)]
    rows += [("the same at the level 20 + log2 Q, 2^20, 2^24, 2^30", [(17, c, two_bits, REF, "gauss", 20 + c) for c in (20, 24, 30)])]
    rows += [(f"2 bits lost, widths 136,000 and {w:,}, T = 9, 13, 17 at 2^24 and 2^30", [(t, c, two_bits, (136000, w)) for c in (24, 30) for t in (9, 13, 17)]) for w in (63000, 70000)]
    rows += [("level, widths 136,000 and 31,476, 2^24, T = 9, 13, 17", [(t, 24, level, (136000, 31476)) for t in (9, 13, 17)])]
    with Pool(4) as pool:
        best = pool.map_async(first_width, [(17, c, two_bits, 24500) for c in (20, 24, 30)] + [(t, 24, level, 30000) for t in (9, 13, 17)], 1)
        R = dict(zip((j for _, jobs in rows for j in jobs), pool.map(both, [j for _, jobs in rows for j in jobs], 1)))
        best, shares = best.get(), [uneven(*z, pool) for z in ((17, 19, REF, 0.3), (13, 20, ROOMY, 0.3), (17, 20, REF, 0.2))]
        near = [(t, c / 32, w) for t, w, low in ((9, REF, 621), (13, REF, 605), (17, REF, 592), (13, ROOMY, 621), (17, ROOMY, 608)) for c in range(low, low + 16)]
        gains = pool.map(saved, near, 1)
        small = [j for name, jobs in rows if name.startswith("Table") for j in jobs if j[1] <= 20 and R[j][0] > 1]
        again = dict(zip(small, pool.map(missed, small, 1)))
    print("attempts for one pass by the finer search (and on the grid of reject_capped.py); Table 1 at 2^19, 20, 22, 24, 30, 44, 64, Table 2 at 2^20, 22, 24, 30, 40, 44")
    for name, jobs in rows:
        print(f"{name}: " + ", ".join("%.4g (%.4g)" % R[j] for j in jobs))
    moves = sorted((a / b - 1, j) for j, (a, b) in R.items())
    print(f"against the grid these {len(moves)} cells move by {100 * moves[0][0]:+.1f}% to {100 * moves[-1][0]:+.1f}%")
    print(f"on the {len(small)} cells of the tables up to 2^20, the grid alone reads up to {100 * max(again[j] / R[j][0] - 1 for j in small):.1f}% over the search, "
          f"and the closer numbers alone add up to {100 * max(again[j] / R[j][1] - 1 for j in small):.1f}%")
    print("at the best first width, 2 bits, T = 17, 2^20, 2^24, 2^30; level, second width 30,000, 2^24, T = 9, 13, 17: " + ", ".join("%.4g at %d" % (a, round(w, -3)) for a, w in best))
    # 34,527 and 40,539 are the geometric means of the noise on two and three levels, and 31,476 the harmonic mean on three, as reject_capped.py prints them.
    sent = lambda t, geo: 0.192 * math.log2(B["Q_MOD"] * math.sqrt(t / (2 * math.pi * math.e)) / geo)
    print("kB at 2^24 on the level rows, T = 9, 13, 17: two levels of noise " + ", ".join("%.4g" % (sent(t, 34527) * R[t, 24, level, ROOMY][0]) for t in (9, 13, 17))
          + "; three levels " + ", ".join("%.4g" % (sent(t, 40539) * R[t, 24, level, (136000, 31476)][0]) for t in (9, 13, 17)))
    for name, (first, last, carried), even in zip(("T = 17, 2^19", "T = 13, 2^20, widths of Table 2", "T = 17, 2^20"), shares,
                                                  (R[17, 19, two_bits, REF, "gauss"], R[13, 20, two_bits, ROOMY], R[17, 20, two_bits, REF, "gauss"])):
        print(f"unequal pieces, {name}: {last:.4g} ({first:.4g} on the first grid) against {even[0]:.4g}; "
              f"a part {sum(x[0] for x in carried if x[4] < 0.01):.1f} of the parties runs next to no test, on {max(x[2] * x[3] for x in carried)**0.5 / min(x[2] * x[3] for x in carried)**0.5:.1f} times the variances of the others")
    print("the cut on unequal pieces saves at most, over sixteen caps in steps of 2^(1/32): " + ", ".join("%.0f%% at T = %d, 2^%.1f" % (100 * g, *z[:2]) for g, z in (max(zip(gains[i:i + 16], near[i:i + 16])) for i in range(0, 80, 16))) + " (the last two at the widths of Table 2)")
    held = [0 < np.argmax(gains[i:i + 16]) < 15 for i in range(0, 80, 16)]
    for job, orders in (((17, 19, two_bits, REF), (8, 30, math.inf)), ((17, 19, ("R", 8), REF), (2.6, 2.9, 3.3)), ((13, 20, two_bits, ROOMY), (6, 10, math.inf))):
        cell = Cell(*job)
        scan = np.array(list(itertools.product(np.arange(0.3, 0.46, 0.004), (-0.2, -0.1, -0.05, 0, 0.03, 0.06, 0.09, 0.3), np.arange(-0.04, 0.14, 0.015))))
        dense, wide = min(cell.read(scan, job[2][1], a, np.arange(2, 5, 0.01))[0].min() for a in orders), cell.read(cell.wide(), job[2][1], math.inf, np.arange(2, 5, 0.01))[0].min()
        found = R.get(job) or R[job + ("gauss",)]
        held.append(math.exp(job[0] * dense) > 0.999 * found[0] and math.exp(job[0] * wide) > 1.005 * found[0])
        print(f"T = {job[0]}, 2^{job[1]}, {job[2][1]} bits: a dense scan of {len(scan):,} points reads {math.exp(job[0] * dense):.4g}, the search {found[0]:.4g}; control, the wide scan alone: {math.exp(job[0] * wide):.4g}")
    under = [R[j][0] / B["cut"](j[0], j[1], 2, j[3]) for name, jobs in rows if name.startswith("Table") and "2 bits" in name for j in jobs]
    short = [R[j][0] / math.exp(j[0] * float(B["cut_one"](np.array(0.95 * B["net_shift"](j[0], 2.0**j[1], j[3], 1.0, True)), 2.0**j[1], 2))) for j in rows[5][1]]
    print(f"at two bits the counts are at most {max(under):.3f} of the cut on a part of the shift; control, on a shift 5% shorter: up to {max(short):.2f}")
    sys.exit(0 if all(held) and max(under) <= 1 < max(short) else 1)
