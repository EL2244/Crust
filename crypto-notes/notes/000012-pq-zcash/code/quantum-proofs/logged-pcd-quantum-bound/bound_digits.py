# Errors, times and digest lengths of Section 10, with the constants of the proofs.
# Times are in units of T, one run of the experiment, unless said otherwise.
from math import asinh, ceil, log, log2, pi, sin, sqrt
import ligero_sizes
from ligero_sizes import best

# two slots, grinding 10 bits (16 in the round of the symbol), 2^-b eps = 2^-128
SHORT = dict(r=6, l=2**15, pos=32, s=2, sites=6, b=10, bo=16)
W = 576
F = best(W)
LIGERO = dict(r=3, l=8 * F["k0"], pos=F["k2"], s=2, sites=4, b=10, bo=16)


def fill(N, Np, nu, z):
    """Calls of one Fill, and of the Test in one of its games, in units of T1."""
    J = ceil(log(2 * Np / z) / log(1.25))
    n = 2 ** ceil(log2(28 * pi * (nu + 2) * J * N / z))
    C = ceil(log(6 * J / z) / log(4 / 3))
    return J * (n + 2 * C), 4 * (1 + 84 * (nu + 3) * J * N / z)


def times(p, nu, T1, zl, zn):
    """Extractor at accuracy zl; the two stages of the games at accuracy zn; the J of Hash."""
    r, l, t = p["r"], p["l"], p["pos"]
    f = lambda z: fill(l + 1, t + 1, nu, z / 2)[0] + (r - 1) * fill(1, 1, nu, z / 2 / r)[0]
    J = ceil(log(4 * r * (t + 1) / zn) / log(1.25))
    return dict(
        T1=T1, nu=nu, J=J, ext=T1 * f(zl), first=T1 * (f(zn) + 1), second=T1 * fill(l + 1, t + 1, nu, zn / 2)[1]
    )


def plain(p, lq, d, delta, le=128, qc=0):
    """Theorem 1 with tau0 = delta/7 Lam^2, zeta = d zeta' = delta/3."""
    Lam = 2 * 2.0**lq + sqrt(qc + p["r"] * (d + 1))
    eh, t0, D = p["s"] * 2.0**-le, delta / 7 / Lam**2, max(d, 1)
    nu = 3 + p["r"] * (1 + eh / t0)
    C = ceil(log(30 * D / delta) / log(4 / 3))
    tr = 2.0 ** p["bo"] * t0 / p["sites"]
    test = 1 + 3 / sqrt(min(2.0 ** p["b"] * t0 / p["s"], tr))
    search = sqrt(2 * C / tr) + 2 * C + 1
    # four runs a call, done and undone; one circuit for Tests, the parent's read twice and the own read
    return dict(
        times(p, nu, 8 * (test + 3 * search), delta / 3, delta / 3 / D),
        main=1.03 * Lam**2 * eh,
        read=4 * search,
        C=C,
        shape=Lam * p["r"] * p["l"] * delta**-2.5,
    )


def clock(p, lq, d, delta, T0=None, le=128):
    """Lemma 10: varpi = 1/32 at test sites and 1 at read sites, tau0 = delta/10 Lam^2, zeta = d zeta' = delta/4,
    eta' = delta/36d. A call costs 8(T/n + T0); T0 is in steps at T = q, and is T/n if not given."""
    q, rb = 2.0**lq, p["r"] * (d + 1)
    L, n, Q = 2 * q + sqrt(rb), ceil(2 * sqrt(q) + sqrt(rb)), q + 2 ** (3 + p["bo"] / 2) * rb
    t0, eh, et = delta / 10 / L**2, p["s"] * 2.0**-le, delta / 36 / d
    nu = 3 + p["r"] * (1 + eh / t0)
    tau = lambda b, s, g: g * 2 ** (b / 2) * t0 * L * L / (20 * s * (n + 1) ** 2 * Q)
    tr = tau(p["bo"], p["sites"], 1)
    test = 1 + 3 / sqrt(tau(p["b"], p["s"], 1 / 32)) + n
    C = 1
    while 1 / sin(pi / 2 / C) ** 2 < log(p["sites"] / (2 ** p["bo"] * t0 * et)):
        C += 2
    read = C * (log(7 * sqrt(1 + 4 * et) / sin(pi / 2 / C) / et) / 2 / asinh(sqrt(tr)) + n)
    call = 8 * (1 / n + (1 / n if T0 is None else T0 / q))
    return dict(
        times(p, nu, 2 * call * (test + 3 * read), delta / 4, delta / 4 / d),
        main=1.03 * 33 / 32 * L * L * eh,
        read=call * read,
        C=C,
        n=n,
        eta=5 * (n + 1) * sqrt(tr),
    )


def chain(p, lq, d, delta):
    """Theorem 2: zeta = delta/(d+2)^2 and (3/4)^C <= 0.4 delta/(d+2)^2; the budget is 2.06/7 + 1/2 + 1/5 < 1."""
    L = 2 * 2.0**lq + sqrt(p["r"] * (d + 1))
    t0, z = delta / 7 / L**2, delta / (d + 2) ** 2
    nu = 2 + (d + 1) * (p["r"] * (1 + p["s"] * 2.0**-128 / t0) + 1)
    C = ceil(log((d + 2) ** 2 / 0.4 / delta) / log(4 / 3))
    tr = 2.0 ** p["bo"] * t0 / p["sites"]
    T1 = 8 * (1 + 3 / sqrt(min(2.0 ** p["b"] * t0 / p["s"], tr)) + 3 * (sqrt(2 * C / tr) + 2 * C + 1))
    x = times(p, nu, T1, z, z)
    return dict(x, ext=(d + 2) * x["ext"], first=(d + 2) * x["first"])


# Advantages times 2^w against an ideal hash with w-bit digests, for stages of t1 and t2 calls.
two_stage = lambda t1, t2: 2 * (t1 + 2) ** 3 + 68 * (t2 + 1) ** 2  # Lemma Y(b), page on segments
collision = lambda t: 4 / 3 * (t + 4) ** 3  # Lemma Y(a)
unruh = lambda t1, t2: 1251 * (t1 + t2) ** 3  # Unruh, Lemma 33


# Theorem M(b), capacity = digest
def sponge(t1, t2):
    a = sqrt(1.34 * 2 * (t1 + 1) ** 3)
    u = 1.74 * (t2 + 1) * sqrt(t1 + t2 + 2)
    return a * a + 6 * a * u + 3 * u * u


def digests(name, p, x, lq, d, delta):
    T = 2.0**lq
    t1, t2, T1 = x["first"] * T, x["second"] * T, x["T1"] * T
    dg, tr, nm = (d + 1) * x["J"] * p["r"] / 2, (d + 1) * x["J"] * (log2(p["l"]) + 1) / 2, (d + 1) * x["nu"]
    one = lambda clp, col: log2((dg + tr) * clp(t1, t2) + 2 * (d + 1) * col(t1))
    y = one(two_stage, collision)
    print(
        "%s: stages 2^%.2f, 2^%.2f; coefficients dg tr nm 2^%.1f 2^%.1f 2^%.1f, dg+tr 2^%.2f; 3 lg t1 = %.1f; "
        "dg and tr terms 1 at %.1f bits, delta at %.1f; Unruh's bound 1 at %.1f; sponge delta at %.1f; "
        "names: stages 2^%.1f, 2^%.2f, 1 at %.1f, delta at %.1f, Unruh's bound 1 at %.1f"
        % (
            name,
            log2(t1),
            log2(t2),
            log2(dg),
            log2(tr),
            log2(nm),
            log2(dg + tr),
            3 * log2(t1),
            y,
            y - log2(delta),
            one(unruh, collision),
            one(sponge, lambda t: 2.68 * (t + 1) ** 3) - log2(delta),
            log2(4 * T),
            log2(T1),
            log2(nm * two_stage(4 * T, T1)),
            log2(nm * two_stage(4 * T, T1) / delta),
            log2(nm * unruh(4 * T, T1)),
        )
    )
    print(
        "   error without hash terms %.3f; all hash terms sum to delta if each advantage is 2^%.1f"
        % (x["main"] + delta, log2(delta / (dg + tr + nm + 2 * (d + 1))))
    )


def chain_digests(name, p, lq, d, delta):
    """The hash terms of Theorem 2: (d+2)^2/2 times Hash without names, and (d+1) nu times the game for names."""
    x, T = chain(p, lq, d, delta), 2.0**lq
    t1, t2, half = x["first"] * T, x["second"] * T, (d + 2) ** 2 / 2
    co = half * x["J"] * (p["r"] + log2(p["l"]) + 1) / 2
    y = log2(co * two_stage(t1, t2) + 2 * half * collision(t1))
    nm = log2((d + 1) * x["nu"] * two_stage(4 * T, x["T1"] * T))
    print(
        "%s: first stage 2^%.1f, J %d, dg+tr 2^%.1f; dg and tr terms 1 at %.1f bits, delta at %.1f; "
        "names 1 at %.1f, delta at %.1f" % (name, log2(t1), x["J"], log2(co), y, y - log2(delta), nm, nm - log2(delta))
    )


def whole(lq, delta, le, w, wn, d=64):
    """The instance resized for round errors 2^-le and w-bit digests, and its whole error with names of wn bits."""
    old, ligero_sizes.LOG_EPS = ligero_sizes.LOG_EPS, le
    f = best(w)
    ligero_sizes.LOG_EPS = old
    p = dict(LIGERO, l=8 * f["k0"], pos=f["k2"])
    x, T = plain(p, lq, d, delta, le), 2.0**lq
    t1, t2 = x["first"] * T, x["second"] * T
    co = x["J"] * (p["r"] + log2(p["l"]) + 1) / 2
    hashes = (d + 1) * (co * sponge(t1, t2) + 2 * 2.68 * (t1 + 1) ** 3) / 2.0**w
    names = (d + 1) * x["nu"] * two_stage(4 * T, x["T1"] * T) / 2.0**wn
    y = log2((d + 1) * (co * two_stage(t1, t2) + 2 * collision(t1)) / delta)
    print(
        " q 2^%d delta 2^%d eps hat 2^-%d: body %.1f GB; dg and tr terms delta at %.1f bits; sponge of %d bits and "
        "names of %d: main %.3g, dg and tr %.3g, names %.3g, sum %.3g"
        % (
            lq,
            log2(delta),
            le - 1,
            f["bits"] / 8e9,
            y,
            w,
            wn,
            x["main"],
            hashes,
            names,
            x["main"] + delta + hashes + names,
        )
    )


def show(name, x):
    extra = (
        "Lam r l delta^-2.5 2^%.1f" % log2(x["shape"])
        if "shape" in x
        else "segments 2^%.1f, extra eta 2^%.0f" % (log2(x["n"]), log2(x["eta"]))
    )
    # fmt: off
    print(
        "%s: main %.4f nu %.1f C %d J %d; read 2^%.2f, T1 2^%.2f, extractor 2^%.2f, reductions 2^%.2f; %s"
        % (
            name, x["main"], x["nu"], x["C"], x["J"], log2(x["read"]), log2(x["T1"]), log2(x["ext"]),
            log2(x["first"] + x["second"]), extra,
        )
    )
    # fmt: on


if __name__ == "__main__":
    for name, p in (("Ligero", LIGERO), ("short", SHORT)):
        print("%s: r %d, l 2^%d, %d positions, %d read sites" % (name, p["r"], log2(p["l"]), p["pos"], p["sites"]))
        for d in (0, 1, 8, 64, 1024):
            show(" q 2^60 d %d delta 2^-3" % d, plain(p, 60, d, 1 / 8))
        print(" whole chain, d 64: 2^%.2f" % log2(chain(p, 60, 64, 1 / 8)["ext"]))
    print("short, other parameters, d 64:")
    show(" q 2^60, 2^100 classical queries", plain(SHORT, 60, 64, 1 / 8, qc=2.0**100))
    show(" q 2^60 delta 2^-10 eps 2^-135", plain(SHORT, 60, 64, 2.0**-10, le=135))
    show(" q 2^50 eps 2^-108", plain(SHORT, 50, 64, 1 / 8, le=108))
    show(" q 2^40 eps 2^-88", plain(SHORT, 40, 64, 1 / 8, le=88))
    print("short, with the clock and T0 = T/n:")
    for d in (1, 8, 64, 1024):
        show(" q 2^60 d %d" % d, clock(SHORT, 60, d, 1 / 8))
    print("Ligero, with the clock, T = q = 2^60, d 64:")
    for what, T0 in (("reading the coefficients", 65 * F["constraints"]), ("native products", 65 * F["native"])):
        show(" T0 2^%.1f (%s)" % (log2(T0), what), clock(LIGERO, 60, 64, 1 / 8, T0=T0))
    print("digests at T = q = 2^60, d 64, delta 2^-3:")
    digests("Ligero", LIGERO, plain(LIGERO, 60, 64, 1 / 8), 60, 64, 1 / 8)
    digests("short", SHORT, plain(SHORT, 60, 64, 1 / 8), 60, 64, 1 / 8)
    digests("short, clock", SHORT, clock(SHORT, 60, 64, 1 / 8), 60, 64, 1 / 8)
    print("digests with classical queries only (Lemma 9), T = q_c = 2^122, d 64, delta 2^-3:")
    digests("short", SHORT, plain(SHORT, float("-inf"), 64, 1 / 8, qc=2.0**122), 122, 64, 1 / 8)
    x, T = plain(LIGERO, 60, 64, 1 / 8), 2.0**60
    t1, t2 = x["first"] * T, x["second"] * T
    hashes = 65 * (x["J"] * (3 + 26) / 2 * sponge(t1, t2) + 2 * 2.68 * (t1 + 1) ** 3) / 2.0**W
    names = 65 * x["nu"] * two_stage(4 * T, x["T1"] * T) / 2.0**272
    field = 128 / (2.0 ** F["kappa"] - 2)
    print(
        "Ligero, sponge of %d bits and names of 272: main %.3f, slack 0.125, field 2^%.0f, dg and tr %.3f, names %.3f, sum %.3f"
        % (W, x["main"], log2(field), hashes, names, x["main"] + 0.125 + field + hashes + names)
    )
    print("the attacker's own 2^60 steps: collision bound 1 at %.1f bits" % log2(collision(2.0**60)))
    ext = [plain(LIGERO, 60, 64, 1 / 8), plain(SHORT, 60, 64, 1 / 8), clock(SHORT, 60, 64, 1 / 8)]
    print("the extractor at T = q = 2^60: 2^%.2f, 2^%.2f, 2^%.2f steps" % tuple(60 + log2(e["ext"]) for e in ext))
    gates = F["kappa"] ** 2
    print(
        "a product in GF(2^%d): 2^%.1f AND gates; Acc on 65 proofs: 2^%.1f gates"
        % (F["kappa"], log2(gates), log2(65 * F["native"] * gates))
    )
    print("digests for a whole chain at T = q = 2^60, d 64, delta 2^-3:")
    chain_digests(" Ligero", LIGERO, 60, 64, 1 / 8)
    chain_digests(" short", SHORT, 60, 64, 1 / 8)
    print("main term 1 at q = 2^%.1f, and %.1f at q = 2^64" % (60 - log2(x["main"]) / 2, 256 * x["main"]))
    print("Ligero, resized, at T = q and d 64:")
    whole(64, 1 / 8, 136, 600, 288)
    whole(60, 2.0**-10, 135, 624, 296)
    whole(60, 2.0**-20, 145, 680, 328)
