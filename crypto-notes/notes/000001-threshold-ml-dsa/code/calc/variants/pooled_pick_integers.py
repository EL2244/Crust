"""Integer coefficients of the envelope (proofs/glaze-pooled-pick.md, Table 2a), fitted and certified.

Run: python3 pooled_pick_integers.py   (under a minute)
With X = xi 2^12, V = v 2^27 and L = 8 X^2 - 3 V + A X, the envelope on the scale is n0 + n1 X + n2 (8 X^2 - V) + A4 (L^2 - 6 V^2 - A^2 X^2). A weight of 1 is s = 524,243 * 2^51 / R, so
a0 = n0 / s, a1 = n1 2^12 / s, a2 = n2 2^27 / s, a4 = A4 2^54 / s and a3 = 2 a4 A / 2^15. fit(v, R, top, A4) fits the other four by a linear program and rounds them, n0, n1 and n2 to multiples of 2^46, 2^32 and 2^15. certify shows by interval
arithmetic on boxes that P >= 1.016 exp(xi - v'/2) + eps for all real xi <= top and all v' in v (1 +- 0.42), and in exact fractions that P is convex in xi, which carries P >= eps to all xi.
search finds the least integer R from a start at which the second model of _pooled_pick.py holds. Controls: A4 lowered by one, and n0 lowered by 0.002 of a weight, must fail at a named point."""
from fractions import Fraction as Fr
from math import ceil, floor
import numpy as np
from mpmath import iv, mp
from scipy.optimize import linprog
import _pooled_pick as pp

iv.prec = mp.prec = 100
OVER, SPREAD, M = Fr(1016, 1000), Fr(42, 100), 524243
scale = lambda R: Fr(M * 2 ** 51, R)
eps = lambda R: Fr(41, 10) * R / 2 ** 15


def reals(n, R):
    n0, n1, n2, A, A4 = n
    s = scale(R)
    return [n0 / s, n1 * 2 ** 12 / s, n2 * 2 ** 27 / s, 2 * A4 * 2 ** 54 * A / (s * 2 ** 15), A4 * 2 ** 54 / s]


def fit(v, R, top, A4, slack=1.0004):
    s, v, top = scale(R), float(v), float(top)
    a4 = float(A4 * 2 ** 54 / s)
    x, g = np.linspace(-1.4 * top, top, 900), 1 + float(SPREAD) * np.linspace(-1, 1, 13)
    need = lambda y: slack * 1.016 * np.exp(x - y / 2) + float(eps(R)) + 2e-4 - a4 * pp.He(4, x, y)
    def run(a3):
        k = 4 if a3 is None else 3
        A = np.vstack([-np.array([pp.He(n, x, y * v) for n in range(k)]).T for y in g])
        b = np.concatenate([-(need(y * v) - (0 if a3 is None else a3 * pp.He(3, x, y * v))) for y in g])
        c = np.array([1., 0, 0, 0][:k]) + 3e-4 * np.array([pp.He(n, np.array([top]), v)[0] + pp.He(n, np.array([-top]), v)[0] for n in range(k)])
        return linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * k).x
    A = round(run(None)[3] / (2 * a4) * 2 ** 15)
    a = run(2 * a4 * A / 2 ** 15)
    return [ceil(Fr(a[0]) * s / 2 ** 46) << 46, round(Fr(a[1]) * s / 2 ** 44) << 32, round(Fr(a[2]) * s / 2 ** 42) << 15, A, A4]


I = lambda q: iv.mpf(q.numerator) / q.denominator
def value(a, x, v):
    return a[0] + a[1] * x + a[2] * (x * x - v) + a[3] * (x ** 3 - 3 * v * x) + a[4] * (x ** 4 - 6 * v * x * x + 3 * v * v)
def slope(a, x, v):
    return a[1] + 2 * a[2] * x + 3 * a[3] * (x * x - v) + 4 * a[4] * (x ** 3 - 3 * v * x)


def certify(n, v, R, top):
    """The number of boxes, or a point at which the bound fails."""
    a, lo, hi = reals(n, R), v * (1 - SPREAD), v * (1 + SPREAD)
    left = -Fr(3, 2) * top - 1
    if not (a[4] > 0 and 36 * a[3] ** 2 < 48 * a[4] * (2 * a[2] - 12 * a[4] * hi) and all(slope(a, left, w) <= 0 <= slope(a, top, w) for w in (lo, hi))):
        return ("shape",)
    b, over, e = [I(q) for q in a], I(OVER), I(eps(R))
    todo, boxes = [(left + (top - left) * i / 64, left + (top - left) * (i + 1) / 64, lo, hi) for i in range(64)], 0
    while todo:
        x0, x1, v0, v1 = todo.pop(0)      # widest boxes first, so that a failing point is met before a zero is chased
        x, w, r, s = I((x0 + x1) / 2), I((v0 + v1) / 2), I((x1 - x0) / 2), I((v1 - v0) / 2)
        E = over * iv.exp(x - w / 2)
        f = value(b, x, w) - E - e
        if f.b < 0:
            return (float((x0 + x1) / 2), float((v0 + v1) / 2), float(f.b))
        X, W = iv.mpf([I(x0).a, I(x1).b]), iv.mpf([I(v0).a, I(v1).b])
        F = over * iv.exp(X - W / 2)
        fx, fv = slope(b, x, w) - E, -b[2] - 3 * b[3] * x - 6 * b[4] * (x * x - w) + E / 2
        xx, xv, vv = 2 * b[2] + 6 * b[3] * X + 12 * b[4] * (X ** 2 - W) - F, -3 * b[3] - 12 * b[4] * X + F / 2, 6 * b[4] - F / 4
        low = f - abs(fx) * r - abs(fv) * s + min(xx.a, 0) * r * r / 2 - abs(xv) * r * s + min(vv.a, 0) * s * s / 2
        if low.a >= 0:
            boxes += 1
        elif x1 - x0 < Fr(1, 2 ** 30):
            return ("depth",)
        elif (x1 - x0) > (v1 - v0):
            todo += [(x0, (x0 + x1) / 2, v0, v1), ((x0 + x1) / 2, x1, v0, v1)]
        else:
            todo += [(x0, x1, v0, (v0 + v1) / 2), (x0, x1, (v0 + v1) / 2, v1)]
    return boxes


def needed(v, K, n, R):
    return pp.peak(float(v), K, [float(q) for q in reals(n, R)], 1.6 * R)


def search(v, K, R, top, a4):
    while True:
        best = min((needed(v, K, n, R), n) for n in (fit(v, R, top, f(a4 * M / 8 / R)) for f in (floor, ceil)))
        if best[0] <= R:
            return R, best[1]
        R = max(R + 1, floor(best[0]))


ROWS = (("65; 7 of 10", 51, 16, 33, 9158, 137), ("65; 13 of 19", 190, 64, 183, 18168, 47), ("65; 17 of 17", 144, 32, 91, 15687, 77), ("65; 17 of 25", 319, 128, 560, 23827, 26),
        ("87; 17 of 25", 87, 32, 68, 12090, 80), ("87; two blocks", 168, 64, 165, 17048, 48), ("87; fours", 105, 32, 74, 13326, 80), ("87; triples", 119, 32, 80, 14218, 79))      # v in thousandths; R and A4 from search

if __name__ == "__main__":
    ok = True
    print("row | v, K, R, top of xi times 2^12 | n0 / 2^46, n1 / 2^32, n2 / 2^15, A, A4 | a0 to a4 | boxes | R that the second model asks | controls")
    for name, v, K, R, top, A4 in ROWS:
        v, top = Fr(v, 1000), Fr(top, 2 ** 12)
        n = fit(v, R, top, A4)
        boxes, ask = certify(n, v, R, top), needed(v, K, n, R)
        less = certify(n[:4] + [A4 - 1], v, R, top), certify([n[0] - ceil(scale(R) / 500)] + n[1:], v, R, top)
        whole = lambda X, V: n[0] + n[1] * X + n[2] * (8 * X * X - V) + A4 * ((8 * X * X - 3 * V + n[3] * X) ** 2 - 6 * V * V - n[3] ** 2 * X * X)
        ok = ok and all(whole(X, V) == scale(R) * value(reals(n, R), Fr(X, 2 ** 12), Fr(V, 2 ** 27)) for X in (-9001, -1, 0, 7, 20011) for V in (1, 12345678, 60000001))      # the integer form is the Hermite form
        ok = ok and isinstance(boxes, int) and ask <= R and all(len(c) == 3 for c in less if not isinstance(c, int)) and not any(isinstance(c, int) for c in less)
        print("%s | %.3f, %d, %d, %d | %s | %s | %s | %.1f | %s" % (name, v, K, R, top * 2 ** 12, ", ".join(map(str, [n[0] >> 46, n[1] >> 32, n[2] >> 15] + n[3:])), ", ".join("%.4f" % q for q in reals(n, R)), boxes, ask,
                                                                   "; ".join("fails at xi %.2f" % c[0] if len(c) == 3 else str(c) for c in less)))
    print("ok" if ok else "FAIL")
    raise SystemExit(0 if ok else 1)
