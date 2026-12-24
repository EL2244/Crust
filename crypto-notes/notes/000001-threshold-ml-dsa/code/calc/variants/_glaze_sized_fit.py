"""The search that found the rows of _glaze_sized.py. Run: python3 _glaze_sized_fit.py ROW[:LOG2 COUNT[:BUDGET]] ...   (about two minutes for each row)
A model of B and a table of levels pick widths, comb, block and batch, and the programs of the row then settle the three best picks."""
import sys

from _glaze_sized import *

SIZES = ((7, 10, 7), (13, 19, 13), (17, 17, 17), (17, 25, 17), (17, 25, 25))
CLASSES = {**{b + i: (F65, w, *x, 0, y) for b, w in ((41, TILT), (71, WIDE)) for i, (x, y) in enumerate(zip(SIZES, (5.4, 6.0, 5.6, 7.0, 5.6)))},
           **{b + i: (F87, w, *x, 0, 5.4) for b, w in ((51, NARROW), (61, LESS)) for i, x in enumerate(SIZES)},
           46: (F65, TILT, 13, 19, 13, 3, 6.0), 47: (F65, TILT, 13, 19, 13, 4, 6.0), 48: (F65, TILT, 17, 25, 17, 4, 7.0), 49: (F65, TILT, 17, 25, 17, 5, 7.0), 50: (F65, TILT, 17, 25, 25, 5, 5.6),
           57: (F65, TILT, 17, 25, 18, 0, 6.0), 58: (F65, TILT, 17, 25, 21, 0, 5.6),
           56: (F87, NARROW, 17, 25, 17, 4, 5.6), 66: (F87, LESS, 13, 19, 13, 3, 5.4), 67: (F87, LESS, 17, 25, 17, 3, 5.4), 68: (F87, LESS, 17, 25, 17, 4, 5.4), 69: (F87, LESS, 17, 25, 17, 5, 5.4)}
mean_gamma = lambda r: sum(a * w for a, w in gamma_weights(r))


def search(no, lq=44.0, most=MOST, keep=3):
    fmt, rho, t, n, s, h, rounds = CLASSES[no]
    base = Sized(no, fmt, t, n, s, *((125000, 28500) if fmt == F65 else (100000, 25000)), 55000, 0, 100, 0, 128, 0, 0, 0, 8, 0, 0, rho, h, lq, 1)
    base = base._replace(b5=round(1e5 * sqrt(1.45 * fmt.tau * mean_gamma(base))))
    a = keyed(base, 20000)
    c1 = a.big_b ** 2 * (1 - float(a.omega2)) / (1 + a.wide) / mean_gamma(a)
    b = keyed(base._replace(d0=round(a.b5 / 25)), 20000)
    c2 = (b.big_b ** 2 - (b.d0 / 1e4) ** 2) / (1 + b.wide) / mean_gamma(b)
    need = {c: padded(a._replace(comb=c, b5=2500, m1=40)).d0 / 1e4 for c in (64, 128)}
    z, table = sqrt(2 * log(base.most / most)), {64: [], 128: []}
    grid = a.big_b * np.array([0.86, 0.93, 1.0, 1.07, 1.15, 1.24])
    for c in table:
        for x in grid:
            tried = [levelled(slacked(a._replace(b5=round(1e5 * x), comb=c, m1=max(4, round(f * x * z ** 1.6 / sqrt(s) * 215)))), most) for f in ((0.7, 1.0, 1.3) if c == 64 else (1.0,))]
            table[c].append(min(tried, key=lambda y: y.level + 12 * y.chain))
    found = []
    for d1 in range(*((105000, 145001) if fmt == F65 else (85000, 117501)), 2500):
        for d2 in range(*((24000, 33501) if fmt == F65 else (21000, 29501)), 500):
            for d0 in range(40000, 70001, 5000):
                r = base._replace(dev1=d1, dev2=d2, dev0=d0)
                v, g, om = r.variances, mean_gamma(r), float(r.omega2)
                if not (v[1] <= v[2] <= v[0] <= 38 * v[1] and v[0] < 51430 ** 2 and om < 0.096):
                    continue
                for c in table:
                    first = c1 * g / (1 - om)
                    big = sqrt(first if om * first >= need[c] ** 2 * 1.04 else max(first, c2 * g + need[c] ** 2))
                    if grid[0] <= big <= grid[-1]:
                        at = lambda f: float(np.interp(big, grid, [f(y) for y in table[c]]))
                        y = r._replace(b5=round(1e5 * big), comb=c, level=at(lambda y: y.level), chain=round(at(lambda y: y.chain)), m1=round(float(np.interp(big, grid, [y.m1 for y in table[64]]))))
                        p = hints(fmt, RULE, d2, d0) * math.prod(boxes(fmt, d1))
                        found.append((1.55 * exp(y.level / 1000) * (0.352 * fmt.k + 1 + 0.085 * y.chain + (c == 128) * 0.4) / p ** 0.8 + 26 * t / p ** 0.9, y))
    best = []
    for _, y in sorted(found, key=lambda x: x[0])[:90]:
        mean = exp(y.level / 1000) / (1 - exp(-W))
        ways = [(k, j) for j in (1, 2, 3, 4) for k in {max(2, round(mean * f / j)) for f in (0.6, 0.7, 0.8, 0.9, 1.0, 1.15, 1.3)} if j == 1 or k >= 8]
        priced = [(x["sent"] + x["got"], y._replace(k=k, side=j)) for k, j in ways for x in [price(y, k, j)] if x["rounds"] <= rounds]
        best += [min(priced, key=lambda x: x[0])] if priced else []
    settled = [settle(y, most) for _, y in sorted(best, key=lambda x: x[0])[:keep]]
    return min(settled, key=lambda y: (lambda x: x["sent"] + x["got"] + 200 * max(0, x["rounds"] - rounds - 0.05))(price(y)))


if __name__ == "__main__":
    for word in sys.argv[1:]:
        no, *more = word.split(":")
        r = search(int(no), *map(float, more))
        x = price(r)
        print("    Sized(%d, F%s, %s, %s, %d, %g, %d),  # %s, %.1f attempts" % (r.no, r.fmt.name, ", ".join(str(y) for y in r[2:18]), {TILT: "TILT", WIDE: "WIDE", NARROW: "NARROW", LESS: "LESS"}[r.rho], r.h, r.lq, r.side, show(x), x["attempts"]), flush=True)
