"""Constants, the joint coin and the loss of Frazil with moved nonces.

Run:  python3 moved_nonce_constants.py   (about three minutes)

Section 1 bounds the ripple of the tables under summed shifts, section 2 builds the joint table of the two coins on integers, section 3 bounds
the lack of one stage under the tilt of a later one, and section 4 sums the loss of a chain. K is the cap on moves. Stages 0 to K - 1 take
double kits and stage K a plain one. A mixed profile lets each stage take either kind.
The design admits K <= 3 and kinds of kit by stage. Other lines are for comparison.
"""
import sys
from functools import lru_cache
from math import comb, exp, floor, log, log2, prod, sqrt

import numpy as np

import _frazil_levers as FL

C, mp, mpf, mexp, LD, q, ld = FL.C, FL.mp, FL.mpf, FL.mexp, FL.LD, FL.q, FL.ld
C.update(ld=ld, sqrt=sqrt, exp=exp, log=log, prod=prod)
exec("def coin" + FL._text.split("def coin")[1].split("def lost")[0], C)
ROW, P, DIGITS, coin, geometry = (C[x] for x in ("ROW", "P", "DIGITS", "coin", "geometry"))
NU, CAP, KMAX, EDGE, SIZES, bad = 3140, 138100, 4, 2.0 ** -14, (715, 24310, 1081575, 5200300), []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def psi(tab, s, shifts, reach=80):
    """As in _frazil_levers.py, at all orders at once: |E l - 1|, psi, and the terms at the two ends of the sum."""
    m, half, var = tab["m"], tab["half"], mpf(tab["var"])
    pts = [(sg * (mpf(j) + mpf(half) / 2), mpf(x) / (2 if half or j else 1)) for j, x in enumerate(m) if x for sg in ((1, -1) if half or j else (1,))]
    xs, pm = [a for a, _ in pts], [b / 2 ** tab["bits"] for _, b in pts]
    p, z, S = np.array([ld(v) for v in pm]), np.arange(-reach * 8, reach * 8 + 1).astype(LD) / 8, ld(mpf(s))
    d = z[:, None] - np.array([ld(x) for x in xs])
    base = np.exp(-d * d / (2 * S))
    den = base @ p
    mass, out = den / (8 * np.sqrt(2 * ld(mp.pi) * S)), []
    for nu in shifts:
        th, N = [-(2 * x * nu + nu * nu) / (2 * var) for x in xs], ld(nu)
        y = (base * np.expm1(np.array([ld(v) for v in th]) + d * N / S - N * N / (2 * S))) @ p / den
        terms = [mass * np.where(abs(o * y) < 1e-3, o * (o - 1) / 2 * y * y * (1 + (o - 2) * y / 3 + (o * y) ** 2 / 10), np.expm1(o * np.log1p(y)) - o * y) for o in ORDERS]
        out.append([abs(float(sum(v * mexp(w) for v, w in zip(pm, th)) - 1))] + [float(x.sum()) + 2.0 ** 60 * float(x[[0, -1]].max()) for x in terms])
    return np.maximum.accumulate(np.array(out) / np.arange(1, len(out) + 1)[:, None] ** 2)


@lru_cache(None)
def moments(n):
    """ln of a bound on the generating function of an entry of a signed sum of n challenges times a stock polynomial. A challenge is a draw of
    independent places at a rate p, given that 49 are hit, so its mean is at most the free mean over the chance of 49 hits, for each p."""
    t = np.linspace(0.005, 1.5, 300)
    mgf = [sum(comb(m, j) * np.cosh(t[:, None] * (m - 2 * j) * np.arange(-4, 5)).mean(1) for j in range(m + 1)) / 2 ** m for m in range(n + 1)]
    best = np.full(len(t), np.inf)
    for p in np.geomspace(0.002, 49 / 256, 120):
        one = sum(comb(n, m) * p ** m * (1 - p) ** (n - m) * mgf[m] for m in range(n + 1))
        best = np.minimum(best, 256 * np.log(one) - n * (log(comb(256, 49)) + 49 * log(p) + 207 * log(1 - p)))
    return t, best


def large(n, x):
    """log2 of a bound on the chance, over a stock key and n admitted challenges, that an entry of a signed sum of them times s_2 passes x."""
    t, m = moments(n)
    return float((m - t * x).min()) / log(2) + log2(2 * 1536 / 0.69 ** n / 0.98)


print("1. The tables under a shift of k + 1 challenges (norm up to (k + 1) nu_0, mean square k + 1 times the parent's)")
ORDERS = (48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 176, 192, 208, 224, 256)
EVERY = [196 * (k + 1) for k in range(KMAX + 1)]
union = lambda K, x: log2(sum(2 * 2.0 ** large(k + 1, x) for k in range(1, K + 1) if x < EVERY[k]) or 2.0 ** -999)
MOST = [196] + [next(x for x in range(196, EVERY[K] + 1) if union(K, x) < -161) for K in range(1, KMAX + 1)]
USUAL = {K: [min(x, MOST[K]) for x in EVERY] for K in range(KMAX + 1)}
print("   entries of the narrow part: at most", EVERY, "at stages 0 to 4; the caps nu_max for K = 1 to 4 are", MOST[1:], "(passed with chance under 2^-161 over key and challenges, both shifts, all stages)")
t, m = moments(2)
M = lambda x: np.log(np.cosh(x[:, None] * np.arange(-4, 5)).mean(1))
exact = np.log(sum(comb(49, h) * comb(207, 49 - h) / comb(256, 49) * np.exp((98 - 2 * h) * M(t) + h * np.log((np.exp(M(2 * t)) + 1) / 2) - 98 * M(t)) for h in range(50))) + 98 * M(t)
check("control: for two challenges the bound lies over the exact generating function, by %.1f to %.1f bits, and a count with no overlap of supports lies under it, by up to %.1f bits"
      % (((m - exact) / log(2)).min(), ((m - exact) / log(2)).max(), ((exact - 98 * M(t)) / log(2)).max()), (m > exact).all() and (m - exact).max() < 10 * log(2) and (exact - 98 * M(t)).max() > log(2))
step2, PART, WIDE = mpf(43) * q / 2 ** 16, {}, {}
print("   tables, last magnitudes | order: log2 of psi / nu^2 on the wide part up to 980; the largest entry up to which the narrow part stays under twice its value at 98")
for name, half, t1, t2 in (("parent's", 0, 48, 59), ("deeper", 0, 52, 64), ("deeper, half integers", 1, 52, 64), ("half integers at 49 and 62", 1, 49, 62), ("narrow table at t = 85", 0, 52, 85)):
    one, two = FL.table(t1, mpf(8) / 3, 3, half), FL.table(t2, mpf(8), 4, half)
    WIDE[half, t1] = w = WIDE[half, t1] if (half, t1) in WIDE else psi(one, "2.6", [mpf(x) / (6 * step2) for x in range(1, EVERY[-1] + 1)])
    PART[name] = w, n = w, psi(two, "1.7", [mpf(x) / step2 for x in range(1, EVERY[-1] + 1)])
    print(f"   {name}, {one['last']}, {two['last']} | " + "; ".join(f"{o}: {log2(w[-1, i + 1]):.1f}, {int((n[:, i + 1] < 2 * n[97, i + 1]).sum())}" for i, o in enumerate(ORDERS) if o in (48, 64, 96, 128, 160, 256)), flush=True)


def ripple(name, o, caps):
    """For k = 0 to 4: bounds on |N - 1|, on Xi for each shift and on Xi in the mean, if the entries of the narrow part stay under the caps."""
    (w, n), i, out = PART[name], ORDERS.index(o) + 1, []
    for k in range(KMAX + 1):
        a1, b1, a2, b2, n2 = w[EVERY[k] - 1, 0], w[EVERY[k] - 1, i], n[caps[k] - 1, 0], n[caps[k] - 1, i], ((k + 1) * NU) ** 2
        off, most = 1.01 * n2 * max(a1, a2 / 12), n2 * max(b1, b2 / 12)
        rest = (o * off + most) ** 2 + 1.03 * o * off * off if most < 2.0 ** -10 else float("inf")
        out.append(dict(b=(b1, b2), off=off, each=most + rest, avg=(k + 1) * 49 * max(b1 * X + b2 * (CAP - X) / 12 for X in (0, 20480)) + rest))
    return out


o = ripple("parent's", 256, EVERY)
check("control: at k = 0 and the order 256 the program gives the parent's -82.8, -81.1; -53.0; -59.6; -61.5", all(abs(log2(x) - y) < 0.06 for x, y in zip((*o[0]["b"], o[0]["off"], o[0]["each"], o[0]["avg"]), (-82.8, -81.1, -53.0, -59.6, -61.5))))
check("control: the order 256 does not serve a moved nonce, since psi / nu^2 on the narrow part is 2^%.0f at entries of 392 and 2^%.0f at %d" % (log2(o[1]["b"][1]), log2(ripple("parent's", 256, USUAL[1])[1]["b"][1]), MOST[1]), o[1]["b"][1] > 2.0 ** -40)
check("|N - 1| <= (k + 1)^2 2^-52 on all tables, for all entries: on the parent's 2^" + ", 2^".join(f"{log2(x['off']):.1f}" for x in o), all(x["off"] <= (k + 1) ** 2 * 2.0 ** -52 for name in PART for k, x in enumerate(ripple(name, 64, EVERY))))
print("   the error of g_0 / P in T at K = 4, as a share of the circle: 2^%.1f" % log2(9 * NU ** 2 / (2 * 516 * q) / P))


def joint(L, G, k0, rr, rm, bits=52):
    """Thresholds of both tails, the atoms of the pair with their integer masses (-1 is never), and an alias table on 256 cells."""
    lam, cap, top = mpf(L) / G, G - 1 - k0, 2 ** bits
    t, u = ([int(top * mpf(r) * mexp(-i * lam) + mpf(1) / 2) for i in range(cap + 1)] for r in (rr, rm))
    cuts = sorted({0, top, *t, *(top - x for x in u)})
    atoms = [((sum(a < x for x in t) - 1, sum(a >= top - x for x in u) - 1), b - a) for a, b in zip(cuts, cuts[1:])]
    unit, left, cells = top // 256, [[m, h] for h, m in atoms] + [[0, None]] * (256 - len(atoms)), []
    left = [list(x) for x in left]
    while left:
        left.sort(key=lambda x: x[0])
        m, h = left.pop(0)
        if m < unit:
            left[-1][0] -= unit - m
            cells.append((m, h, left[-1][1]))
        else:
            assert m == unit
            cells.append((m, h, h))
    return t, u, atoms, cells


def low_tail(L, G):
    u, at = mpf(L) / 2 ** 22, 22 - G.bit_length() + 1 - sum(w for w, _ in DIGITS[G])
    t = (LD(2 ** at) - np.arange(2 ** at, dtype=LD)) / LD(2 ** at)
    for w, b in DIGITS[G]:
        x = [mexp(-u * 2 ** at * j) for j in range(2 ** w)]
        m = [int(v / sum(x) * 2 ** (b + w) + mpf(1) / 2) for v in x]
        m = [2 ** (b + w) - sum(m[1:])] + m[1:]
        t, at = np.concatenate([(LD(sum(m[j + 1:])) + LD(m[j]) * t) / LD(sum(m)) for j in range(2 ** w)]), at + w
    return t, np.exp(np.arange(len(t), dtype=LD) * ld(u))


def tail_error(L, G, t, rho, bits=52):
    """The largest relative error of Pr[H >= 0 and E >= y] beside rho exp(-y L / 2^22), over all integers y from 0 to the cap."""
    lo, rise = low_tail(L, G)
    aim = [ld(mpf(rho) * 2 ** bits * mexp(-i * mpf(L) / G)) for i in range(len(t))]
    return max([float(abs((LD(t[j + 1]) + LD(t[j] - t[j + 1]) * lo) * rise / aim[j] - 1).max()) for j in range(len(t) - 1)] + [float(abs(LD(t[-1]) / aim[-1] - 1))])


def both_fire(atoms, G, k0, least, slack):
    """The mass of the atoms on which both verdicts can be 1, over thresholds tau and tau' in steps of the circle, with a sum from 'least' to 'least + slack',
    each up to the far end and down to half a circle below 0, for the largest and the least low parts."""
    cell, cap, worst = 2 ** 22 // G, G - 1 - k0, 0
    lift = lambda x: (x - k0 - 1) % G + k0 + 1 - G
    h, m = np.array([a for a, _ in atoms]), np.array([float(b) for _, b in atoms])
    for extra in (0, 1, cell // 2, cell, slack):
        for tau in list(range(least + extra - cap * cell, cap * cell + 1, cell // 8)) + [cap * cell]:
            for e in (0, cell - 1):
                need = [max(0, -lift((e - x) // cell)) for x in (tau, least + extra - tau)]
                worst = max(worst, float(m[(h[:, 0] >= need[0]) & (h[:, 1] >= need[1])].sum() / m.sum()))
    return worst


def pairs(g, G):
    lam = g["L"] / G
    S = floor((2 * g["top"] - EDGE) / lam)
    r, down = exp(-(S - 1) * lam), lambda x: floor(x * 1000) / 1000
    sym, rm = down((1 - 2.0 ** -40) / (1 + r)), down(exp(g["top"]) - 1)
    rm = min(rm, sym)
    return S, r, {"even": (sym, sym), "mixed": (down(1 - 2.0 ** -40 - rm * r), rm), "0.85": (0.85, down((0.15 - 2.0 ** -40) / r))}


print("\n2. The joint table. row | S, exp(-(S - 1) L / G) | pair: rho_R, rho_M; atoms; log2 of the tail errors; log2 eps_t; a_0, b_0; means of a and b for 715 to 5,200,300 seeds")
EPS, PAIR = {}, {}
for name in ("3", "2f"):
    row = ROW[name]
    G, k0, gs = row[9], row[10], [geometry(row, n0) for n0 in SIZES]
    g = gs[0]
    S, r, ps = pairs(g, G)
    PAIR[name] = ps
    least, slack = -int(-(2 * g["top"] - EDGE) * 2 ** 22 // g["L"]), int((2 * g["L"] / G + 4 * gs[-1]["eta"] + g["B"] ** 2) * 2 ** 22 / g["L"])
    for label, (rr, rm) in ps.items():
        t, u, atoms, cells = joint(g["L"], G, k0, rr, rm)
        mass = {}
        for m, h, alias in cells:
            mass[h] = mass.get(h, 0) + m
            mass[alias] = mass.get(alias, 0) + 2 ** 44 - m
        mass = {h: m for h, m in mass.items() if m}
        exact = len(cells) == 256 and mass == dict(atoms) and all(sum(m for h, m in atoms if h[0] >= i) == t[i] and sum(m for h, m in atoms if h[1] >= i) == u[i] for i in range(len(t)))
        apart = all(min(h) < 0 or h[0] + h[1] + 2 <= S for h, _ in atoms) and both_fire(atoms, G, k0, least, slack) == 0
        err = tail_error(g["L"], G, t, rr), tail_error(g["L"], G, u, rm)
        EPS[name] = max(EPS.get(name, 0), max(err) + max(x["hid"] for x in gs), coin(g["L"], G, k0) + max(x["hid"] for x in gs))
        check(f"{name} | {S}, {r:.4f} | {label}: {rr}, {rm}; {len(atoms)}; {log2(err[0]):.1f}, {log2(err[1]):.1f}; {log2(max(err) + max(x['hid'] for x in gs)):.2f}; {rr * g['p0']:.4f}, {rm * g['p0']:.4f}; "
              + ", ".join(f"{rr * x['mean']:.3f} and {rm * x['mean']:.3f}" for x in gs), exact and apart and len(atoms) <= 249 and (rr + rm) * g["p0"] < 1 and (label == "even" or 1 + rm <= exp(g["top"])))
    if name == "3":
        rr = ps["even"][0]
        t, u, atoms, _ = joint(g["L"], G, k0, rr, rr)
        free = [((i, j), a * b) for i, a in enumerate([2 ** 52 - t[0]] + [x - y for x, y in zip(t, t[1:] + [0])], -1) for j, b in enumerate([2 ** 52 - u[0]] + [x - y for x, y in zip(u, u[1:] + [0])], -1)]
        x, y, z = both_fire(joint(g["L"], G, k0, rr + 0.004, rr + 0.004)[2], G, k0, least, slack), both_fire(free, G, k0, least, 0), both_fire(atoms, G, k0, least - 2 ** 22 // G, 0)
        check(f"controls: both verdicts can be 1 with rho larger by 0.004 ({x:.4f}), on independent coins ({y:.2f}), and with thresholds one cell nearer ({z:.4f})", min(x, y, z) > 0)
        short = joint(g["L"], G, k0, rr, rr, 43)
        check("control: nine compared bits fewer leave a tail error of 2^%.1f" % log2(tail_error(g["L"], G, short[0], rr, 43)), tail_error(g["L"], G, short[0], rr, 43) > 2.0 ** -42.4)


def lack(g, G, k0, d, mean=True):
    """The lack of a stage under the tilt of a stage d steps later: Chernoff's bounds at fixed exponents, where each later challenge moves the mean
    of the score by at most B^2, with a fair sign (mean) or the worst one."""
    B2, top, move = g["B"] ** 2, g["top"], (lambda x: d * np.log(np.cosh(x))) if mean else (lambda x: d * x)
    s = np.geomspace(2, 40 / g["B"], 4000)
    over = ((s - 1) * np.log(s - 1) - s * np.log(s) + s * (s - 1) * B2 / 2 - (s - 1) * (top - EDGE) + move((s - 1) * B2)).min()
    tail = lambda x: exp((s * s * B2 / 2 - s * x + move(s * B2)).min())
    return exp(over) + tail(top + k0 * g["L"] / G - EDGE - B2 / 2) + tail(g["far"] + B2 / 2)


print("\n3. log2 of the lack of a stage under the tilt of a stage d = 0 to 4 steps later, on row 3 among 5,200,300 seeds")
g3 = geometry(ROW["3"], SIZES[-1])
mean, worst = ([lack(g3, 128, 4, d, m) for d in range(KMAX + 1)] for m in (True, False))
check("in the mean over signs " + ", ".join(f"{log2(x):.2f}" for x in mean) + "; for the worst signs " + ", ".join(f"{log2(x):.2f}" for x in worst), mean[0] < 2.0 ** -68.1 and all(b < 1.16 * a for a, b in zip(mean, mean[1:])) and all(b < 1.73 * a for a, b in zip(worst, worst[1:])))
check("control: at d = 0 it is the parent's 2^%.2f" % log2(g3["lack"]), abs(log2(mean[0] / g3["lack"])) < 0.02)


def chain(g, G, k0, K, rr, rm, eps_t, xi, o, mixed=False, signs=True, lam=None):
    """Lambda_alpha of one attempt, in parts (ripple, lack, second order), and the chance of a far end over that of one tail."""
    p0 = g["p0"]
    lm, lw = ([lam * f ** d if lam else lack(g, G, k0, d, m) for d in range(K + 1)] for m, f in ((signs, 1.16 if signs else 1.73), (False, 1.73)))
    e = [2.0 ** -100] + [n * eps_t + xi[n - 1]["off"] + 2 * sum(lw[:n]) + 2.0 ** -100 for n in range(1, K + 2)]      # e[n]: after n tests
    ripples = lacks = second = ends = 0
    for k in range(K + 1):
        kinds = [(1, 0)] if k == K else [(rr, rm)] + [(1, 0)] * mixed
        w, a = (rm * p0) ** k, max(x for x, _ in kinds) * p0
        ripples, lacks = ripples + w * a * 2 * xi[k]["avg" if signs else "each"] / o, lacks + w * a * sum(lm[:k + 1])
        drop = max((e[k] + (x + y) * p0 * e[k + 1]) ** 2 / (1 - (x + y) * p0) for x, y in kinds)
        second += w * o * (a * e[k + 1] ** 2 + 0.5 * drop + 0.5 * e[k] ** 2)
        ends += w * (1 + (k < K))
    return 1.01 * ripples, 1.01 * lacks, 1.01 * second, ends


def yields(a, b, plain, K):
    """The chance that a nonce ends in a release, and its mean number of tests."""
    win, tests = plain, 1
    for _ in range(K):
        win, tests = a + b * win, 1 + b * tests
    return win, tests


bits = lambda parts, Q, level, o: Q * sum(parts[:3]) / log(2) + level / o
print("\n4. The loss. Controls at K = 0 first")
x = [bits(chain(g3, 128, 4, 0, 1, 0, coin(g3["L"], 128, 4) + g3["hid"], ripple("parent's", 256, EVERY), 256), 2.0 ** 65, lv, 256) for lv in (128, 192)]
check("on row 3 the program gives the parent's 0.669 and 0.919: %.3f, %.3f" % tuple(x), abs(x[0] - 0.669) < 0.002 and abs(x[1] - 0.919) < 0.002)
x = [bits(chain(dict(g3, p0=0.588), 128, 4, 0, 1, 0, 2.0 ** -39.4, [dict(off=2.0 ** -52, avg=2.0 ** -61.4)], 256, lam=2.0 ** -68.1), 2.0 ** 65, lv, 256) for lv in (128, 192)]
check("the printed bounds give the printed 0.71 and 0.96: %.3f, %.3f" % tuple(x), abs(x[0] - 0.71) < 0.005 and abs(x[1] - 0.96) < 0.005)


def stated(p0, K, rr, rm, mixed, unit, o, eps_t=2.0 ** -42.4, lam=2.0 ** -68.1, chi=1.18):
    """Lambda_alpha by the closed formula."""
    total, beta = 0, 1
    for k in range(K + 1):
        a, b, g = (p0, 0, p0) if k == K else (p0 * (1 if mixed else rr), p0 * rm, p0 * max(rr + rm, mixed))
        e = 1.001 * (k + 1) * eps_t + (k + 1) ** 2 * 2.0 ** -52 + 2.0 ** -60
        total += beta * (a * (2 * (k + 1) * unit / o + lam * sum(chi ** d for d in range(k + 1))) + o * e * e * (a + 0.5 + (1 + g) ** 2 / (2 - 2 * g)))
        beta *= b
    return 1.01 * total


up = lambda x: 2.0 ** (-floor(-10 * log2(x)) / 10) if x < 1 else 1.0
w = g3["L"] / 128
steep = max(g3["top"] + 4 * w - EDGE - g3["B"] ** 2 / 2, g3["top"])
check(f"the exponents of the two leading terms of the lack have t B^2 <= {steep:.3f} <= 0.58, so chi = 1.18 and 1.8 serve; the third term stays under 2^{g3['wrap'] + 4 * (g3['far'] + g3['B'] ** 2) / log(2):.0f}; the worst lacks sum to under 2^-60",
      steep <= 0.58 and np.cosh(0.58) < 1.18 and exp(0.58) < 1.8 and all(x <= 2.0 ** -68.1 * 1.18 ** d for d, x in enumerate(mean)) and 2.002 * sum(1.8 ** d for d in range(5)) * 2.0 ** -68.1 < 2.0 ** -60)
mid, p0, r = geometry(ROW["3"], SIZES[2]), g3["p0"], pairs(g3, 128)[1]
ALL = [(x, min((1 - x) / r, 1 - x * r), 0) for x in np.linspace(0, 1, 201)] + [(x, min((1 - x) / r, 1 - x * r, 1 / p0 - 1), 1) for x in np.linspace(0, 1, 201)]
print("   pair, K | nonces and tests per release among 1,081,575 seeds (plain kits alone: %.3f) | log2 Q for 2^64 signatures at a format pass of 0.96 | log2 of the far end per attempt" % (1 / mid["mean"]))
QS = {}
for label, (rr, rm) in PAIR["3"].items():
    for K in range(1, KMAX + 1):
        win, tests = yields(rr * mid["mean"], rm * mid["mean"], mid["mean"], K)
        QS[label, K], ends = 2.0 ** 64 / win / 0.96, g3["wrap"] + log2(sum((rm * p0) ** k * (1 + (k < K)) for k in range(K + 1)))
        check(f"{label} ({rr}, {rm}), {K} | {1 / win:.3f}, {tests / win:.3f} | {log2(QS[label, K]):.2f} | {ends:.1f}", ends < -158)
print("   By the closed formula. tables, entries | K; cap; order | log2 of Xi / (k + 1)^2 for each shift and of Xi / (k + 1) in the mean | for the even pair, the mixed pair and the worst profile: log2 Lambda_alpha; "
      "bits lost at 2^-128 and 2^-192 for Q = 2^65 | the even pair for 2^64 signatures | the sharper sum of this program for the even pair, Q = 2^65")
for tabs, kind in [(x, "capped") for x in PART] + [("parent's", "all")]:
    for K in range(1, KMAX + 1):
        most = USUAL[K] if kind == "capped" else EVERY
        unit = lambda o, key, pw: up(max(x[key] / (k + 1) ** pw for k, x in enumerate(ripple(tabs, o, most)[:K + 1])))
        o = min(ORDERS, key=lambda o: bits((stated(p0, K, *PAIR["3"]["mixed"], 1, unit(o, "avg", 1), o),), 2.0 ** 65, 160, o))
        lams = [stated(p0, K, *PAIR["3"]["even"], 0, unit(o, "avg", 1), o), stated(p0, K, *PAIR["3"]["mixed"], 1, unit(o, "avg", 1), o), max(stated(p0, K, *x, unit(o, "avg", 1), o) for x in ALL)]
        both = lambda lam, Q: "%.2f, %.2f" % tuple(bits((lam,), Q, lv, o) for lv in (128, 192))
        sharp = sum(chain(g3, 128, 4, K, *PAIR["3"]["even"], EPS["3"], ripple(tabs, o, most), o)[:3])
        check(f"{tabs}, {kind} | {K}; {most[K]}; {o} | {log2(unit(o, 'each', 2)):.1f}, {log2(unit(o, 'avg', 1)):.1f} | " + " | ".join(f"{log2(x):.2f}; {both(x, 2.0 ** 65)}" for x in lams)
              + f" | {both(lams[0], QS['even', K])} | {both(sharp, 2.0 ** 65)}", sharp <= lams[0] <= lams[2] < 2.0 ** -66)
g, (rr, rm) = geometry(ROW["2f"], SIZES[-1]), PAIR["2f"]["even"]
for K, o in ((1, 144), (3, 96)):
    u, m2 = up(max(x["avg"] / (k + 1) for k, x in enumerate(ripple("parent's", o, USUAL[K])[:K + 1]))), geometry(ROW["2f"], SIZES[2])
    win, tests = yields(rr * m2["mean"], rm * m2["mean"], m2["mean"], K)
    print(f"   row 2f with eps_t = 2^-39.4, K = {K}, order {o}: " + "%.2f, %.2f bits by the formula" % tuple(bits((stated(g["p0"], K, rr, rm, 0, u, o, 2.0 ** -39.4),), 2.0 ** 65, lv, o) for lv in (128, 192))
          + f"; {1 / win:.3f} nonces and {tests / win:.3f} tests per release, for {1 / m2['mean']:.3f}")
check("on row 3 eps_t is 2^%.2f, under 2^-42.4" % log2(EPS["3"]), EPS["3"] < 2.0 ** -42.4)

print("\n5. The closed formula, with no cap on entries. K; order; stated log2 bounds on Xi / (k + 1)^2 and on the mean of Xi / (k + 1) | the values on four forms of tables | bits lost at 2^-128 and 2^-192 for Q = 2^65: the even pair; the worst profile | the even pair for 2^64 signatures")
for K, o, each, avg in ((1, 144, -61.0, -62.0), (2, 96, -62.0, -63.0), (3, 72, -63.0, -64.0)):
    got = [tuple(log2(max(x[key] / (k + 1) ** pw for k, x in enumerate(ripple(tabs, o, EVERY)[:K + 1]))) for key, pw in (("each", 2), ("avg", 1))) for tabs in list(PART)[:4]]
    even, worst = stated(0.588, K, 0.74, 0.74, 0, 2.0 ** avg, o), max(stated(0.588, K, *x, 2.0 ** avg, o) for x in ALL[:201] if min(x[:2]) >= 1 / 16)
    both = lambda lam, Q: "%.2f, %.2f" % tuple(bits((lam,), Q, lv, o) for lv in (128, 192))
    check(f"{K}; {o}; {each}, {avg} | " + "; ".join("%.1f, %.1f" % x for x in got) + f" | {both(even, 2.0 ** 65)}; {both(worst, 2.0 ** 65)} | {both(even, QS['even', K])}", all(x <= each and y <= avg for x, y in got))
zero = sum(chain(dict(g3, p0=0.588), 128, 4, 0, 1, 0, 2.0 ** -42.4, [dict(off=2.0 ** -52, avg=2.0 ** -61.4)], 256, lam=2.0 ** -68.1)[:3])
print("   the parent on row 3 with the printed bounds: %.2f, %.2f | %.2f, %.2f" % tuple(bits((zero,), Q, lv, 256) for Q in (2.0 ** 65, 2.0 ** 64 / mid["mean"] / 0.96) for lv in (128, 192)))
small = lambda r: tail_error(g3["L"], 128, joint(g3["L"], 128, 4, r, r)[0], r) + g3["hid"]
check("eps_t is 2^%.2f at rho = 1/16; control: 2^%.1f at rho = 2^-20" % (log2(small(1 / 16)), log2(small(2.0 ** -20))), small(1 / 16) < 2.0 ** -42.4 < small(2.0 ** -20))
sys.exit(1 if bad else 0)
