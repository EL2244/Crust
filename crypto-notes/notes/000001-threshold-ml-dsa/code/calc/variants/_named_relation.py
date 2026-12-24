"""The relation of the review and the dispute of Glaze with named cheaters, in exact integers modulo 2^64 - 2^32 + 1, with an honest witness."""
from math import ceil, isqrt, log, sqrt

import numpy as np
from scipy.special import erfi
from scipy.stats import chi, chi2

from named_pledge import BIG, CELL, G, M, P, Q, WIDTH, random_norm, table

PP, U0 = 240 * Q * 2 ** 13 + 1, log(2) / (3 * 2 ** 37)
# format, signers, total deviations (first, second, centred row or 0), B, scale D of a rest, its variance over rho^2, cells, and the widths of the key if not the format's
ROWS = {"65, 5 of 7": (65, 5, 115000, 20250, 0, .091, 6, 1.66, 1024), "65, 7 of 10": (65, 7, 120000, 21250, 0, .110, 12, 1.86, 1024),
        "65, 11 of 15": (65, 11, 127500, 23500, 0, .136, 60, 2.03, 1024), "65, 14 of 20": (65, 14, 132500, 24750, 0, .157, 420, 2.26, 1024),
        "65, 8 of 8": (65, 8, 115000, 20500, 0, .089, 1, 1, 1024), "65, 12 of 12": (65, 12, 122500, 22000, 0, .104, 1, 1, 1024),
        "65, 16 of 16": (65, 16, 127500, 23250, 0, .116, 1, 1, 1024),
        "87, 13 of 19": (87, 13, 112500, 21250, 0, .0808, 420, 2.25, 2048), "87, 17 of 25": (87, 17, 120000, 22750, 0, .0908, 2520, 2.40, 2048),
        "87, all 25": (87, 25, 107500, 20250, 0, .0496, 2520, .35, 2048), "65, 7 of 10, centred": (65, 7, 115000, 25000, 50000, .0969, 12, 1.86, 2048),
        "65, 17 of 25, centred": (65, 17, 135000, 29000, 60000, .1533, 2520, 2.40, 2048), "87, 17 of 25, centred": (87, 17, 110000, 24500, 45000, .0806, 2520, 2.40, 2048)}
WIDENED = {}  # name: m_1, for rows on the scale of proofs/glaze-joined.md, or 0 for that of proofs/glaze-lean.md
SHAPE = {65: (6, 5, 49, 44.76, 1183, (7.2, 1.475)), 87: (8, 7, 60, 54.9, 941, (1.0, 0.663))}
L, L0, US = 53, 49, 28  # scales: nonce, latent, slack
FINE = {d: table(d, 20, 12, 3) for d in (256, 257)}
FAIL, SCORES, DISPUTES, SHORT = 150 * log(2), 32, 2, 48  # a test covers at most 32 scores and 2 disputes, and inequalities read groups of 16 scores
top = lambda n: sqrt(chi2.isf(2.0 ** -150, n))
uneven = lambda p: 77 + np.clip(top(256 * p) ** 2 - 77 * p - 523 * np.arange(p), 0, 523)  # the worst split of p squared radii in [77, 600] under the bound on their sum: one is filled after the other
weighted = lambda mean, most: sqrt(256 * mean + 2 * sqrt(FAIL * 256 * mean * most) + 2 * FAIL * most)
HIGH, LOW = 79462, 35635  # a wide class starts at 19.4 or 8.7, and its free part has 15 bits
TW = np.exp(1j * np.pi * np.arange(256) / 256)
ev, un = lambda v: np.fft.fft(np.asarray(v, float) * TW), lambda f: (np.fft.ifft(f) / TW).real
obj = lambda v: np.array([int(x) for x in np.ravel(v)], object).reshape(np.shape(v))
cen = lambda v, m=P: (v + m // 2) % m - m // 2
rnd = lambda v, d: (2 * v + d) // (2 * d)
star = lambda v: np.r_[v[:1], -v[:0:-1]]
adjoint = lambda v: np.r_[v[:128], 0 * v[:1], -v[127:0:-1]]  # the self-adjoint element with these 128 free coefficients
sq = lambda v: int(cen((np.ravel(v) ** 2).sum()))


def limbs(v):
    v, out = cen(v), []
    for _ in range(3):
        low = cen(v, 2 ** 22)
        out.append(low.astype(np.int64))
        v = (v - low) // 2 ** 22
    return out


def mul(a, b, m=P):
    full = sum(np.convolve(x, y).astype(object) * 2 ** (22 * (i + j)) for i, x in enumerate(limbs(a)) for j, y in enumerate(limbs(b)))
    return cen(full[:256] - np.r_[full[256:], 0], m)


mat = lambda o, v: cen(sum((o @ x).astype(object) * 2 ** (22 * i) for i, x in enumerate(limbs(v))))
image = lambda a, v: np.array([cen(sum(mul(a[r][c], v[c]) for c in range(len(a[0]))) + v[len(a[0]) + r]) for r in range(len(a))])


def haar(rng, n):
    q, r = np.linalg.qr(rng.standard_normal((n, n)))
    return q * np.sign(np.diag(r))


def radius(bits, free, fit, most, count):
    """The value of the table at the scale 2^48 for forced bits, through the products that the relation checks."""
    up, down, value = [1], [1], 0
    for b in bits[:most]:
        up.append(up[-1] * b), down.append(down[-1] * (1 - b))
    j = sum((c[r] - c[r + 1]) * (sum(b * 2 ** (count - 1 - i) for i, b in enumerate(bits[r + 1:r + 1 + count])) - 2 ** (count - 1)) for c in (up, down) for r in range(1, most))
    for side, c in ((1, up), (0, down)):
        value += sum((c[r] - c[r + 1]) * sum(x * j ** d for d, x in enumerate(fit[side, r][0][int(j >= 0)])) for r in range(1, most))
    return int(cen(value + (up[most] * (free + HIGH) + down[most] * (free + LOW)) * 2 ** 36))


class Row:
    def __init__(s, name):
        s.fmt, s.t, d1, d2, d0, s.B, s.D, s.var, cells, *widths = ROWS[name]
        s.k, s.l, s.tau, s.fit, smooth, s.rho = SHAPE[s.fmt]
        s.rho = widths[0] if widths else s.rho
        one = lambda d: sqrt(d * d / s.t - ((Q - 1) / cells) ** 2 / 12)
        s.sig = np.r_[[d1 / sqrt(s.t)] * s.l, [one(d0 or d2)], [one(d2)] * (s.k - 1)]
        s.p, s.om2 = s.k + s.l, max(1200 ** 2 / one(d2) ** 2, 32 * smooth ** 2 * s.t / d1 ** 2)
        s.m1 = WIDENED.get(name, 0)
        s.m0, s.cut, s.e = (ceil((401.7 if s.m1 else 398.1) * s.B), 2 ** 25, 10) if name in WIDENED else (ceil(70.2 * s.B), 9 ** 6 * 2 ** 6, 8)
        s.S = 3 * 2.0 ** -5 * s.cut * 2 ** (s.e - 8) / (s.m0 * log(2))
        s.b, s.wide = int(s.S * s.B), 2 ** 21 * U0 * s.m1
        s.grow = sqrt(1 + s.wide)
        s.Sk = s.S * s.grow  # the scale on which kappa meets nu and psi
        s.const = 128.5 * log(1 + s.wide) - (s.b / s.S) ** 2 / 2 / (1 + s.wide)
        s.C1, s.C2 = round(2.0 ** 59 / s.Sk), round(2.0 ** 60 / s.Sk ** 2)
        s.dev = np.r_[[s.rho[0]] * s.l, [s.rho[1]] * s.k] * sqrt(s.var)
        s.mean = float((256 * s.dev ** 2 / s.sig ** 2).sum())
        s.AG, s.AE = int(54.4 - log(s.mean, 2)), int(50.4 - log(s.mean, 2) / 2)
        s.WG = [int(2.0 ** s.AG / (x * s.D) ** 2) for x in s.sig]
        s.moved, s.sig = max(abs(2.0 ** s.AG / (x * s.D) ** 2 / w - 1) for x, w in zip(s.sig, s.WG)), np.array([2.0 ** (s.AG / 2) / s.D / sqrt(w) for w in s.WG])
        times = s.D * 2.0 ** (s.AE - s.AG)  # the variances are those that the integers WG give
        s.WE, s.CE = ([w * int(times) for w in s.WG], round(2.0 ** (s.AG - 32) * int(times) / s.D)) if times >= 1 else ([round(w * times) for w in s.WG], 2 ** (s.AE - 32))
        s.err = 1 / s.CE if times >= 1 else 1 / min(s.WE)
        s.fg = int(23 - log(weighted(1.5, 16) * sqrt(2 / s.mean), 2))
        s.K, s.K2 = [round(2.0 ** L / x) for x in s.sig], [round(2.0 ** (L - s.fg) / x / s.D) for x in s.sig]


def key(r, rng, bars=True):
    while True:
        x = np.rint(rng.standard_normal((r.p, 256)) * r.dev[:, None] * r.D)
        gam = (abs(np.array([ev(v) for v in x])) ** 2 / (r.sig[:, None] * r.D) ** 2).sum(0)
        want = np.sqrt(gam / (1 - r.om2)) * r.Sk
        kap = np.rint(un(want))
        kap[128], kap[129:] = 0, -kap[127:0:-1]
        kap[0] += ceil((want - ev(kap).real).max())
        k2 = ev(kap).real ** 2 / r.Sk ** 2
        if r.tau * k2.mean() + r.fit * k2.std() <= (r.b / r.Sk) ** 2 and (not bars or gam.min() >= r.mean / 16 and k2.max() <= 8 * r.mean):
            nu = np.sqrt(k2 - gam)
            half = lambda v: np.r_[v[:128], 0, -v[127:0:-1]]
            return obj(x), obj(kap), obj(half(np.rint(un(nu) * 2.0 ** 30))), obj(half(np.rint(un((np.sqrt(k2) - nu) / gam) * 2.0 ** 16))), gam


def challenge(r, rng):
    while True:
        c = np.zeros(256)
        c[rng.choice(256, r.tau, replace=False)] = rng.choice([-1, 1], r.tau)
        if np.sqrt(np.mean((abs(ev(c)) ** 2 - r.tau) ** 2)) <= r.fit:
            return obj(c)


def pledge(st, msg, rnd_):
    full = np.array([cen(sum(mul(st["B"][i][c], v) for c, v in enumerate(list(rnd_[:2]) + list(msg))) + rnd_[2 + i]) for i in range(4)]) % Q
    return np.minimum(full // CELL, 255) * CELL + CELL // 2, full


def pack(bits):
    return [sum(b << i for i, b in enumerate(bits[a:a + 16])) for a in range(0, len(bits), 16)]


CACHE = {}


def deal(name, seed, long=1.0, far=0.0, nobit=0, wide=False, root=None, bump=0.0, pad_by=1.0):
    """A statement and a witness for one released attempt. The options make the prover depart from the honest program, in all that it sends."""
    r, rng = Row(name), np.random.default_rng(seed)
    uni = lambda *shape: obj(rng.integers(0, Q, shape))
    x, kap, nu, psi, gam = key(r, rng)
    st = dict(r=r, A=uni(r.k, r.l, 256), B=uni(4, 20, 256), c=challenge(r, rng), lam=obj(rng.integers(0, PP, (3, 4))))
    hat = [(lambda g: g / np.linalg.norm(g))(rng.standard_normal(d)) for d in [256] * r.p + [257]]
    rot = [haar(rng, len(h)) for h in hat]
    grain = lambda o, bits: np.floor(o * 2.0 ** bits + rng.random(o.shape)).astype(np.int64)
    st.update(O=[grain(o, 20) for o in rot[:-1]], On=grain(rot[-1][:256] * r.grow, 19), Os=grain(rot[-1], 16), coin=rng.integers(0, 2, (r.p + 1, 32)), exact=rot)
    bits = rng.integers(0, 2, (r.p + 1, 32))
    forced = bits ^ st["coin"]
    forced[-1, :10] = [(v >> i) & 1 for a in (0, 5) for v in [(int(bits[-1, a:a + 5] @ [16, 8, 4, 2, 1]) + int(st["coin"][-1, a:a + 5] @ [16, 8, 4, 2, 1])) % 32] for i in (4, 3, 2, 1, 0)]
    rad = [chi.ppf(float(f @ 2.0 ** -np.arange(1, 33)) + rng.random() * 2.0 ** -32, len(h)) for f, h in zip(forced, hat)]
    if wide or nobit or far:
        run = next(i for i in range(32) if forced[0, i] != forced[0, 0])
        if wide:
            forced[0, :20], rad[0] = 1, chi.isf(2.0 ** -33, 256)
        forced[0, run + 12] += nobit
        bits[0] = (forced[0] - st["coin"][0]) * (1 - 2 * st["coin"][0])
        rad[0] = radius(list(obj(forced[0])), 0, FINE[256], 20, 12) / 2.0 ** 48 if nobit else rad[0] + far
    hat[0] = long * hat[0]
    n0, g = np.array([s * a * o @ h for s, a, o, h in zip(r.sig, rad, rot, hat)]), rad[-1] * rot[-1] @ hat[-1]
    xf, kf = np.array([ev(v) for v in x]) / r.D, ev(kap).real / r.Sk
    nf = np.sqrt(kf ** 2 - gam)
    if root == "negative":
        kap, kf, nf = -kap, -kf, -nf
    if root == "imaginary":
        kap = obj(np.rint(kap.astype(float) / 2))
        kf = ev(kap).real / r.Sk
        nf = np.where(kf ** 2 < gam, 1j * np.sign(np.sin(np.pi * (1 - 2 * np.arange(256)) / 256)), 1) * np.sqrt(abs(kf ** 2 - gam))
    nf, pf = {"other": (-nf, (kf + nf) / gam), "first": (nf, 0.97 * (kf - nf) / gam), "second": (kf - 0.97 * (kf - nf), 0.97 * (kf - nf) / gam)}.get(root, (nf, (kf - nf) / gam))
    if root:
        nu, psi = (obj(v if root == "imaginary" else adjoint(v)) for v in (np.rint(un(nf) * 2.0 ** 30), np.rint(un(pf) * 2.0 ** 16)))
    gamma = (ev(g[:256]) * r.grow - pf * sum(a.conj() * ev(b) / s ** 2 for a, b, s in zip(xf, n0, r.sig))) / (nf + pf * gam) + bump * ev(np.eye(256)[3])
    centre = n0 + np.array([un(a * gamma) for a in xf])
    y = obj(np.floor(np.rint((centre + rng.standard_normal(centre.shape) / 16) * 256) / 256 + 0.5))
    kc = mul(kap, st["c"])
    pad = pad_by * sqrt(r.b ** 2 - sq(kc))
    theta = -(kc.astype(float) @ g[:256] + pad * g[256]) / r.S - r.wide / 2 * rad[-1] ** 2 + r.const
    w = dict(a=[obj(np.rint(h * 2.0 ** 19)) for h in hat[:-1]], a0=obj(np.rint(hat[-1] * 2.0 ** 18)), bits=obj(bits), forced=obj(forced), y=y, x=x, kap=kap, nu=nu, psi=psi,
             gamma=obj(np.rint(un(gamma) * 2.0 ** r.fg)), E=int(rng.integers(0, PP)), mu=[int(v) for v in rng.integers(0, PP, 4)], more=[int(v) for v in rng.integers(0, PP, 3)], free=[round(rad[0] * 2 ** 12) - HIGH if wide else 0] + [0] * r.p,
             set={**({"rho0": round(rad[0] * 2 ** 12)} if far and not wide else {}), **({"pad": round(16 * pad)} if pad_by != 1 else {})},
             ra=obj(np.rint(rng.standard_normal((6, 256)) * WIDTH)), r0=obj(np.rint(rng.standard_normal((6, 256)) * WIDTH)))
    st.update(o=(w["E"] + round((theta + rng.standard_normal() * 2.0 ** -14) / U0)) % PP, link=(st["lam"] @ obj([w["E"]] + w["more"]) + w["mu"][:3]) % PP, stated=list(w["more"]),
              g=image(st["A"], x) % Q, masks=uni(r.l, 256), Om=uni(6, r.l * 256), centre=centre, theta=theta, tag=(name, seed))
    send(st, w)
    seal(st, w)
    return st, w


def send(st, w):
    """Image, masked response and sketches for the nonce of w, whose entries are read modulo q as halves where they are no short integers."""
    r, x, y = st["r"], w["x"], cen(2 * w["y"]) * pow(2, -1, Q) % Q
    st["W"] = image(st["A"], y) % Q
    st["m"] = (y[:r.l] + pow(r.D, -1, Q) * np.array([mul(st["c"], v) for v in x[:r.l]]) + st["masks"]) % Q
    st["psi"] = st["Om"] @ st["masks"].ravel() % Q


def digits(v, n, b):
    out = []
    for _ in range(n - 1):
        out.append(cen(v, 2 ** b))
        v = (v - out[-1]) // 2 ** b
    return out + [v]


def messages(w):
    low, high = zip(*(digits(v[:128], 2, 12) for v in (w["nu"], w["psi"])))
    small = sum((digits(v, 4, 11) for v in [w["E"]] + w["more"] + w["mu"]), []) + sum((pack(list(b)) for b in w["bits"][:-1]), [])
    b0 = list(w["bits"][-1])
    last = list(w["kap"][:128]) + [w["a0"][256]] + pack(b0[:5]) + pack(b0[5:10]) + pack(b0[10:18]) + pack(b0[18:])
    fill = lambda v: obj(list(v) + [0] * (256 - len(v)))
    return w["a"] + [np.r_[low[0], low[1]], np.r_[high[0], high[1]], fill(small)], [w["a0"][:256], fill(last)], obj(small)


def seal(st, w):
    """The pledges on the values of w, with the rounding to cells moved into the randomness."""
    for tag, msg in zip(("ra", "r0"), messages(w)):
        st[tag], full = pledge(st, msg, w[tag])
        w[tag] = np.r_[w[tag][:2], w[tag][2:] + cen(st[tag] - full, Q)]


def figures(r, dither=2.0 ** -14):
    """Honest bounds, the bounds that the test gives, the sides of each equation over P, and the lengths and tolerances that a passing witness implies."""
    n, root, tol = 256 * r.p, sqrt(r.mean), 1.2e-4 + 2.0 ** -13
    lam = np.linspace(0.02, 60, 3000)[:, None] * r.sig.min() ** 2
    a = np.sqrt(lam) / r.sig / 2
    ru = sqrt(((FAIL + 256 * np.log(sqrt(np.pi) / 2 * erfi(a) / a).sum(1)) / lam[:, 0]).min())
    step = 2.0 ** -38 / 12 + 2.0 ** -40 / 4
    v = uneven(r.p) * step + tol ** 2 / 255.5 + (1 / 16 / r.sig[::-1]) ** 2  # the longest radii meet the least deviations
    t = np.linspace(0.01, 0.49, 500)[:, None] / v.max()
    rest = sqrt(((FAIL - 128 * np.log1p(-2 * t * v).sum(1)) / t[:, 0]).min())
    gam, eta, along = weighted(1.5, 16) * sqrt(2) / root, weighted(1.3, 8) * root, weighted(1, 1) * sqrt(2)
    sure = 2.83 * root * 8 * 2.0 ** -r.fg + along / 2 / min(r.K2) + 24.5 * sqrt(r.p) * 2.0 ** -24 + sqrt(n) * 2.0 ** -25
    s = ru + rest + sure
    part = top(257) * (1 / sqrt(12) / r.sig.min() + sqrt(600 * step + tol ** 2 / 255.5 + (1 / 16 / r.sig.min()) ** 2 + 560 * (2.0 ** -36 / 12 + 2.0 ** -38 / 4)))
    e = r.grow * (part + tol) + sure + along * 2.0 ** -24 / root + eta * 2.0 ** -10.7 + along / 2 * r.err
    e3, e4 = 7 * (1.3 * r.mean * 2.0 ** -16 + 2.0 ** -30), 7 * root * 2.0 ** -30 + 1.5 * r.mean / r.C2
    hi = top(16) * sqrt(dither ** 2 + (24 * r.B) ** 2 * (2.0 ** -34 + 2.0 ** -36 / 12) + (r.B * 2.0 ** -20) ** 2) + 4 * 24 * r.B * 2.0 ** -16.2 + 4 * tol * (0.8 * r.B + 24.6 * r.wide)
    xn = [1.3 * r.D * r.dev[0] * sqrt(256 * r.l), 1.3 * r.D * r.dev[-1] * sqrt(256 * r.k)]
    yn = [sqrt((r.sig[p] ** 2).sum() * 256) * top(256 * c) / sqrt(256 * c) * (1.1 if p.start else 1.02) for p, c in ((slice(0, r.l), r.l), (slice(r.l, None), r.k))]
    exact = dict(slack=sqrt(s * s + e * e) * 2 ** US, y1=yn[0], y2=yn[1], x1=xn[0], x2=xn[1], gamma=gam * 2 ** r.fg, nu=root * 2 ** 30, psi=1.5 / root * 2 ** 16,
                 e3=e3 * 2.0 ** 43, e4=e4 * 2.0 ** 49, kap=1.3 * root * r.Sk, rand=random_norm(), hi=hi / U0 / 2 ** 16, root=4 * 2.0 ** 21, sign=4 * 2.0 ** 21,
                 norm=top(16) * 0.6 * 2 ** 10, radius=4 * 2 ** 11, limbs=2.0 ** 13.9, parts=2.0 ** 15.6, hg=2.0 ** (r.AG - 52) + 8, small=2.0 ** 23, rho=4 * 24.6 * 2 ** 12)
    k, d = sqrt(SCORES + DISPUTES), sqrt(DISPUTES)
    honest = dict(dir=2 ** 19 * sqrt(r.p * DISPUTES + 9.1), rand=exact["rand"] * sqrt(SCORES + 2 * DISPUTES), y=d * sqrt(yn[0] ** 2 + yn[1] ** 2), x=sqrt(xn[0] ** 2 + xn[1] ** 2),
                  slack=d * exact["slack"], small=2.0 ** 24.3, nu=exact["nu"], psi=exact["psi"], gamma=d * exact["gamma"], eta=d * eta * 2.0 ** 32, Gamma=3.23 * r.mean * 2.0 ** 43, n1=k * 2.0 ** 54 / r.cut * 0.8,
                  quot=2.0 ** 30, r1=d * sqrt(n) * 2.0 ** (L - US - 1), r2=d * 16 * 2.0 ** (L0 - US - 1), reta=d * 8 * r.CE, rGamma=16 * 2.0 ** 11, r3=16 * 2.0 ** 15, r4=16 * 2.0 ** 10,
                  cut=k * r.cut / 2, lo=k * 2.0 ** (15 + r.e), rad=sqrt(SCORES + 17 * DISPUTES) * 2.0 ** 23, g0=sqrt(SCORES + 17 * DISPUTES) * 2.0 ** 8)
    need = {c: v * {"eta": 150, "n1": 150, "small": 160, "nu": 180, "psi": 180, "Gamma": 200, "gamma": 256, "reta": 256, "r1": 256}.get(c, 400) for c, v in honest.items()}
    x = 16 * max(need.values())
    width = {c: x / v for c, v in need.items()}
    used = sqrt(sum((width[c] * honest[c] * SHORT / x) ** 2 for c in honest) + 80 * (SHORT / 2620) ** 2)  # with the low parts of up to 80 inequalities
    big, far, most = 1.02 * 2.0 ** 23, 2.0 ** 16.8, lambda c: 1.02 * exact[c]  # far: what the line on the radius gives, once it holds over the integers
    room = max(ceil(log(2620 * 16 * v * v / 2 / x, 2)) for v in exact.values())  # bits that leave each inequality a remainder with a width of 16 or more
    strip = most("root") / 2 ** 8 / (2 * r.b ** 2)  # how far the length of kappa c may pass b
    sides = dict(squares=max(need[c] for c in ("dir", "rand", "y", "x", "slack", "small", "gamma", "nu", "psi")) ** 2,
                 nonce=max(kk * most("y1" if j < r.l else "y2") + k2 * most("x1" if j < r.l else "x2") * most("gamma") for j, (kk, k2) in enumerate(zip(r.K, r.K2)))
                 + far * 2.0 ** 41.03 + 2.0 ** (L - US) * most("slack") + need["r1"],
                 latent=2.0 ** (19 - r.fg) * most("nu") * most("gamma") + 2 * most("psi") * need["eta"] + far * 2.0 ** 37.03 + 2.0 ** (L0 - US) * most("slack") + need["r2"],
                 eta=r.WE[0] * most("x1") * most("y1") + max(r.WE) * most("x2") * most("y2") + r.CE * need["eta"] + need["reta"],
                 Gamma=r.WG[0] * most("x1") ** 2 + max(r.WG) * most("x2") ** 2 + 2.0 ** (r.AG - 43) * need["Gamma"] + 2 ** 12 * most("hg") + need["rGamma"],
                 first=2.0 ** 29 * most("nu") + most("psi") * need["Gamma"] + r.C1 * most("kap") + 2.0 ** 16 * most("e3") + need["r3"],
                 second=most("nu") ** 2 + 2.0 ** 17 * need["Gamma"] + r.C2 * most("kap") ** 2 + 2.0 ** 11 * most("e4") + need["r4"],
                 pad=2 ** 8 * (r.b ** 2 + (r.tau * most("kap")) ** 2) + 2 * big ** 2, cut=(16 * r.tau * most("kap") + big) * 2.0 ** 34.03 + r.cut * need["n1"] + need["cut"],
                 score=2.0 ** r.e * (PP * 33 + 2.0 ** 33 * 2 ** 14) + r.m0 * far * need["n1"] + 2.0 ** (16 + r.e) * most("hi") + need["lo"] + 2 ** (r.e - 4) * r.m1 * far ** 2,
                 link=2.0 ** 45 * 2 ** 14 + PP * 2 ** 14, ties=Q / 2 * sqrt(60000) * sqrt(honest["dir"] ** 2 + honest["rand"] ** 2 + honest["y"] ** 2) * 1.02 + Q * need["quot"],
                 radius=2.0 ** 36 * most("rho") + 2.0 ** 24 * most("radius") + 2.0 ** 54 + need["rad"])
    off = most("radius") * 2.0 ** -24 + need["rad"] * 2.0 ** -48
    d1 = most("slack") * 2.0 ** -US + need["r1"] * 2.0 ** -L + need["r2"] * 2.0 ** -L0 + 8 / root * need["reta"] / r.CE * 2.0 ** -32 + along * (1 / min(r.K2) + 2 * r.err) \
        + 19.6 * sqrt(r.p + 1) * (2.0 ** -17.1 + 2.0 ** -24) + 128 * r.B * (most("e4") * 2.0 ** -49 + need["r4"] * 2.0 ** -60) / r.mean
    lost = (2 ** 12 * most("hg") + need["rGamma"]) * 2.0 ** -r.AG / r.mean
    spread = 256 * (8 * (most("e3") * 2.0 ** -43 + need["r3"] * 2.0 ** -59) / root + 80 * lost + 16 * (most("e4") * 2.0 ** -49 + need["r4"] * 2.0 ** -60) / r.mean + 1 / r.C2) ** 2
    radial = sqrt(r.p + 1) * 1.2e-4 + off + 19.6 * (most("norm") * 2 ** 8 + need["g0"]) / 2.0 ** 37  # off the wide classes a radius is at most 19.6
    d1 += 1.01 * r.grow * radial + r.B * strip
    d2 = 1.1 * sqrt(19.6 ** 2 * (n * 2.0 ** -42 + 256 * 2.0 ** -40) + (256 * (1 / 12 + 1 / 256) / r.sig ** 2).sum()) + 3.8 * sqrt(spread / 4)
    tau = most("hi") * U0 * 2 ** 16 + need["lo"] * U0 / 2 ** r.e + need["cut"] * 24 * r.B / (16 * r.b * 2.0 ** 34 if r.e == 10 else 2.0 ** 54) + 8e-5 + 24 * r.B * strip + 19.7 * r.wide * (1.2e-4 + off)
    return dict(exact=exact, honest=honest, need=need, width=width, x=x, used=used, sides={c: v / P for c, v in sides.items()}, room=room, strip=strip, ru=ru, rest=rest, s=s, e=e, d1=d1, d2=d2, tau=tau,
                t_pad=sqrt(most("root")) / 2.0 ** 4 / r.S, t_rad=(1.2e-4 + off + 19.6 * (most("norm") * 2 ** 8 + need["g0"]) / 2.0 ** 37) * r.B / 15.9, t_mat=19.6 * r.B * 2.0 ** -17, radial=radial, spread=spread, mean=sqrt((256 * (1 / 12 + 1 / 256) / r.sig ** 2).sum() + n * 256 * step + r.p * 1e-4 ** 2))


def check(st, w, drop=(), review=False, rng=np.random.default_rng(0), mask=False):
    """The names of the checks that fail. Entries that follow from others are set at their best, unless w['set'] names them."""
    r, f, cls, bad, get = st["r"], figures(st["r"]), {}, [], w.get("set", {}).get
    put = lambda c, v: cls.setdefault(c, []).extend(np.ravel(v))
    cut = lambda name, v, d: (lambda h: (h, cen(v - h * d)))(get(name, rnd(cen(2 * v), 2 * d)))
    group = {}
    keep = lambda c, v: group.setdefault(c, []).extend(np.ravel(v))
    bits, coin = w["bits"], obj(st["coin"])
    if any(b * (b - 1) % P for b in bits.ravel()) and "bits" not in drop:
        bad.append("bits")
    forced = bits + coin - 2 * bits * coin
    for a in (0, 5):
        v = (sum(b << (4 - i) for i, b in enumerate(bits[-1, a:a + 5])) + sum(b << (4 - i) for i, b in enumerate(coin[-1, a:a + 5]))) % 32
        forced[-1, a:a + 5] = [(v >> i) & 1 for i in (4, 3, 2, 1, 0)]
    rad = []
    for b in ([r.p] if review else range(r.p + 1)):
        val = radius(list(forced[b]), w["free"][b], FINE[256 + (b == r.p)], 20, 12)
        rho, rem = cut(f"rho{b}", val, 2 ** 36)
        h, lo = cut("", rem, 2 ** 24)
        vec, scale = (w["a0"], 36) if b == r.p else (w["a"][b], 38)
        g1, g0 = cut("", sq(vec) - 2 ** scale, 2 ** (8 if b == r.p else 9))
        rad.append(rho), put("small", [rho * ("radius class" not in drop)]), keep("rho", rho), put("dir", vec), put("small", [h, g1, w["free"][b]]), put("rad", lo), put("g0", g0), keep("radius", h), keep("norm", g1)
        if not 0 <= w["free"][b] < 2 ** 15 and "free" not in drop:
            bad.append("free")
    kap, nu, psi = (w[c] if "adjoint" in drop else adjoint(w[c]) for c in ("kap", "nu", "psi"))
    kc, fv = mul(kap, st["c"]), mat(st["Os"], w["a0"])
    room = 2 ** 8 * (r.b ** 2 - sq(kc))
    pad = get("pad", isqrt(max(room, 0)))
    t = isqrt(max(pad, 0) * 2 ** 20)
    n1, rem = cut("n1", 16 * int((kc * fv[:256]).sum()) + pad * fv[256], r.cut)
    half = -round(r.const / U0)
    shown = cen(st["o"] - w["E"], PP)
    hi, lo = cut("hi", 2 ** r.e * (shown + half) + r.m0 * rad[-1] * n1 + 2 ** (r.e - 4) * r.m1 * rad[-1] ** 2, 2 ** (16 + r.e))
    put("small", [pad, t, (room - pad * pad) * ("root" not in drop), (pad * 2 ** 20 - t * t) * ("sign" not in drop), hi]), put("small", kap), put("n1", n1), put("cut", rem), put("lo", lo)
    keep("root", room - pad * pad), keep("sign", pad * 2 ** 20 - t * t), keep("hi", hi), keep("kap", kap), keep("small", [pad, t])
    fill, lat, small = messages(w)
    ties = [("pledge", tie(st, "r0", [b[:4] for b in st["B"]], list(w["r0"][:2]) + lat + list(w["r0"][2:]), st["r0"]))]
    put("rand", w["r0"]), keep("rand0", w["r0"])
    if not review:
        x, y, gam = w["x"], w["y"], w["gamma"]
        s, r1 = cut("s", np.array([r.K[j] * y[j] - r.K2[j] * mul(x[j], gam) - 4 * rad[j] * mat(st["O"][j], w["a"][j]) for j in range(r.p)]), 2 ** (L - US))
        eta, reta = cut("eta", sum(r.WE[j] * mul(star(x[j]), y[j]) for j in range(r.p)), r.CE)
        big, rg = cut("Gamma", sum(r.WG[j] * mul(star(x[j]), x[j]) for j in range(r.p)), 2 ** (r.AG - 43))
        hg, rg = cut("", rg, 2 ** 12)
        put("small", hg), keep("hg", hg)
        e2, r2 = cut("e2", rad[-1] * mat(st["On"], w["a0"]) - 2 ** (19 - r.fg) * mul(nu, gam) - 2 * mul(psi, eta), 2 ** (L0 - US))
        e3, r3 = cut("", 2 ** 29 * nu + mul(psi, big) - r.C1 * kap, 2 ** 16)
        e4, r4 = cut("", mul(nu, nu) + 2 ** 17 * big - r.C2 * mul(kap, kap), 2 ** 11)
        e2, r2, e3, e4 = [v * (c not in drop) for v, c in ((e2, "latent"), (r2, "latent"), (e3, "first"), (e4, "second"))]
        left = [m + sum(cen(a[0] * 2 ** (11 * i), PP) * v for i, v in enumerate(digits(w["E"], 4, 11))) - (l - a[1:] @ obj(st["stated"])) % PP for m, a, l in zip(w["mu"], st["lam"], st["link"])]
        quo = [v // PP for v in left]
        bad += ["link"] * ((len(w["mu"]) < len(st["link"]) or any(v % PP for v in left)) and "link" not in drop) + ["stated"] * (st["stated"] != w["more"] and "stated" not in drop)
        for c, v in (("y", y), ("x", x), ("slack", s), ("slack", e2), ("gamma", gam), ("eta", eta), ("Gamma", big), ("r1", r1), ("r2", r2), ("reta", reta), ("rGamma", rg), ("r3", r3),
                     ("r4", r4), ("small", e3), ("small", e4), ("small", small), ("small", quo), ("small", fill[-3]), ("small", fill[-2]), ("rand", w["ra"]), ("nu", nu), ("psi", psi)):
            put(c, v)
        for c, v in (("slack", s), ("slack", e2), ("y1", y[:r.l]), ("y2", y[r.l:]), ("x1", x[:r.l]), ("x2", x[r.l:]), ("gamma", gam), ("nu", nu), ("psi", psi),
                     ("e3", e3), ("e4", e4), ("rand", w["ra"]), ("limbs", small[:32]), ("limbs", quo), ("parts", fill[-3]), ("parts", fill[-2])):
            keep(c, v)
        if "turned" not in st:
            st["turned"] = np.array([np.concatenate([mul(star(st["c"]), v, Q) for v in row.reshape(-1, 256)]) for row in st["Om"]])
        resp = cen(r.D * (st["Om"] @ st["m"].ravel() - st["psi"]), Q) - cen(r.D * st["Om"], Q) @ y[:r.l].ravel() - st["turned"] @ x[:r.l].ravel()
        ties += [("pledge", tie(st, "ra", [b[:r.p + 5] for b in st["B"]], list(w["ra"][:2]) + fill + list(w["ra"][2:]), st["ra"])),
                 ("image", tie(st, "W", st["A"], list(y), st["W"])), ("rest", tie(st, "g", st["A"], list(x), st["g"])), ("response", resp)]
    for name, rows in ties:  # the quotient is the residue that closes the row modulo P
        if name not in drop:
            put("quot", cen(rows * pow(Q, -1, P)))
    for c, v in group.items():
        gap = cen(int(1.02 * f["exact"][{"rand0": "rand"}.get(c, c)]) ** 2 - sq(obj(v)))
        if gap < 0 and c not in drop:
            bad.append(c)
    z = np.zeros(M, object)
    for c, v in cls.items():
        z = z + (c not in drop) * mat(np.rint(rng.standard_normal((M, len(v))) * f["width"][c]).astype(np.int64), obj(v)) if f["width"][c] * len(v) < 2 ** 36 else z + wide(rng, f["width"][c], obj(v), c in drop)
    sigma = G * f["x"] / SHORT
    if mask:
        z = z + obj(np.rint(rng.standard_normal(M) * sigma * 0.9))
    if int((cen(z) ** 2).sum()) > (1.05 * sigma) ** 2 * M and "test" not in drop:
        bad.append("test")
    w["seen"] = {c: sqrt(float((cen(obj(v)) ** 2).sum())) for c, v in list(cls.items()) + [("=" + c, v) for c, v in group.items()]}
    return bad


def wide(rng, s, v, off):
    return 0 if off else cen(obj(np.rint(rng.standard_normal((M, len(v))) * s)) @ v)


def tie(st, tag, a, values, target):
    """Six combinations modulo q of the rows of [a | I] on the values, less the target, with coefficients reduced and centred."""
    if (st["tag"], tag) not in CACHE:
        om = obj(np.random.default_rng(len(tag) + 7).integers(0, Q, (6, len(a), 256)))
        CACHE[st["tag"], tag] = om, np.array([np.concatenate([cen(sum(mul(star(a[r][c]), o[r], Q) for r in range(len(a))), Q) for c in range(len(a[0]))] + [cen(o.ravel(), Q)]) for o in om])
    om, coef = CACHE[st["tag"], tag]
    return cen(coef @ cen(np.concatenate(values)) - cen(om.reshape(6, -1) @ np.ravel(target), Q))
