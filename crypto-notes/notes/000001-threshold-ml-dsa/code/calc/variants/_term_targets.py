"""Solvers for term_targets.py: duals beside a joint term that no test reads. A piece has variance 1 and the term rho."""
import itertools
import numpy as np
from scipy.optimize import isotonic_regression, minimize
from scipy.special import roots_genlaguerre, roots_hermitenorm
def herm(J, y):
    h = np.zeros((J + 1, len(y))); h[0] = 1
    if J: h[1] = y
    for j in range(1, J): h[j + 1] = (y * h[j] - np.sqrt(j) * h[j - 1]) / np.sqrt(j + 1)
    return h
S = np.linspace(-11, 11, 2201); dS = S[1] - S[0]; ph = lambda y: np.exp(-y * y / 2) / np.sqrt(2 * np.pi)
Y = np.linspace(-13, 13, 5201); wY = ph(Y) * (Y[1] - Y[0])
def sp(x, t):  # softplus, first and second derivative
    z = x / t; e = np.exp(-np.abs(z)); s = np.where(z > 0, 1 / (1 + e), e / (1 + e))
    return np.maximum(x, 0) + t * np.log1p(e), s, s * (1 - s) / t
def phi_a(y, ap, tau):
    """(1-y)_+^ap - 1 + ap y with a smoothed corner (an upper bound), and derivatives; series near 0."""
    m, m1, m2 = sp(1 - y, tau)
    m = np.maximum(m, 1e-300); p = np.exp(ap * np.log(m))
    small = np.abs(y) < 1e-3
    c2, c3, c4 = ap * (ap - 1) / 2, ap * (ap - 1) * (2 - ap) / 6, ap * (ap - 1) * (ap - 2) * (ap - 3) / 24
    f = np.where(small, c2 * y**2 + c3 * y**3 + c4 * y**4, np.expm1(ap * np.log(m)) + ap * y)
    q = np.exp((ap - 1) * np.log(m))
    f1 = np.where(small, 2 * c2 * y + 3 * c3 * y**2 + 4 * c4 * y**3, ap * (1 - q * m1))
    f2 = ap * (ap - 1) * q * m1 * (m1 / m) + ap * q * m2
    return f, f1, f2
def solve(nu, rho, pen, J, x0=None, verbose=False):
    """min over b (and t) of E_unt (1 + pen + sum b_j h_j(s))_+, s ~ N(-nu, 1).  pen: ('chi', D) or ('ord', a, eps)."""
    H = herm(J, S)[1:]; w = ph(S + nu) * dS; up = (1 + rho) ** (np.arange(1, J + 1) / 2); HY = herm(J, Y)[1:] * up[:, None]
    def penalty(v):
        b = v[:J]
        if pen[0] == 'chi':
            bt = b * up; n = np.sqrt(bt @ bt) + 1e-300; r = np.sqrt(pen[1])
            g = np.zeros(J + 1); g[:J] = r * bt * up / n; Hs = np.zeros((J + 1, J + 1))
            Hs[:J, :J] = r * (np.diag(up**2) / n - np.outer(bt * up, bt * up) / n**3); Hs[J, J] = 1e-9
            return r * n, g, Hs
        a, eps = pen[1], pen[2]; ap = a / (a - 1); lam = v[J] / eps
        if lam <= 0: return np.inf, None, None
        psi = b @ HY; y = psi / lam; f, f1, f2 = phi_a(y, ap, 0.02)
        Phi = wY @ f  # pen = lam ((1+eps)(1+Phi)^(1/ap) - 1) <= lam (eps + (1+eps) Phi/ap)
        k = (1 + eps) / ap; val = lam * (eps + k * Phi)
        gb = k * HY @ (wY * f1); gl = eps + k * (wY @ (f - y * f1))  # d/d lam
        Hbb = k / lam * (HY * (wY * f2)) @ HY.T; Hbl = -k / lam * HY @ (wY * f2 * y); Hll = k / lam * (wY @ (f2 * y * y))
        g = np.append(gb, gl / eps); Hs = np.zeros((J + 1, J + 1)); Hs[:J, :J] = Hbb; Hs[:J, J] = Hs[J, :J] = Hbl / eps; Hs[J, J] = Hll / eps**2 + 1e-12
        return val, g, Hs
    def F(v, t, hess=True):
        p, pg, pH = penalty(v)
        if not np.isfinite(p): return np.inf
        om = 1 + p + v[:J] @ H; f, f1, f2 = sp(om, t); val = w @ f
        if not hess: return val
        D = np.vstack([H + pg[:J, None], np.full((1, len(S)), pg[J])])
        g = D @ (w * f1); Hs = (D * (w * f2)) @ D.T + (w @ f1) * pH
        return val, g, Hs
    v = np.zeros(J + 1) if x0 is None else x0.copy()
    if x0 is None: v[0] = 0.05; v[J] = 0.01
    for t in (0.3, 0.1, 0.03, 0.01, 3e-3, 1e-3, 3e-4, 1e-4) if x0 is None else (0.03, 0.01, 3e-3, 1e-3, 3e-4, 1e-4):
        for it in range(200):
            val, g, Hs = F(v, t); d = np.sqrt(np.maximum(np.diag(Hs), 1e-300)); A = Hs / d / d[:, None]
            try: step = -np.linalg.solve(A + 1e-13 * np.eye(J + 1), g / d) / d
            except Exception: break
            dec = -g @ step
            if dec < 1e-11: break
            s = 1.0
            while s > 1e-10:
                nv = F(v + s * step, t, False)
                if np.isfinite(nv) and nv < val - 1e-4 * s * dec: break
                s /= 2
            if s <= 1e-10: break
            v = v + s * step
        if verbose: print(t, it, val, dec)
    p = penalty(v)[0]; val = w @ np.maximum(1 + p + v[:J] @ H, 0)
    return -np.log(val), v, p
def order(nu, rho, a, eps, J):
    best = None
    for f in (8, 64):
        v = solve(nu, rho, ('chi', f * 2 * eps / (a - 1)), max(6, J - 6))[1]; x = np.zeros(J + 1); x[:len(v) - 1] = v[:-1]; x[J] = 0.01
        r = solve(nu, rho, ('ord', a, eps), J, x)
        if best is None or r[0] > best[0]: best = r
    return best

# every key-free simulator
TAU, DIM = 49, np.array([1280., 1536.])
def law(share, m2, n):
    """Nodes and weights of the dominating law of sum_b share_b * (block b over its mean)."""
    xm = min(TAU, np.sqrt(128 * m2)); parts = []
    for d in DIM:
        x, w = roots_genlaguerre(n, m2 * d / xm**2 / 2 - 1); parts.append((1 - m2 / xm + 2 * xm / d * x, w / w.sum()))
    return (share[0] * parts[0][0][:, None] + share[1] * parts[1][0][None, :]).ravel(), np.outer(parts[0][1], parts[1][1]).ravel(), xm
def merge(x, w, n):
    o = np.argsort(x); x, w = x[o], w[o]; e = np.linspace(x[w > 1e-14].min(), x[w > 1e-14].max(), n + 1); i = np.clip(np.searchsorted(e, x) - 1, 0, n - 1)
    W = np.bincount(i, w, n); X = np.bincount(i, w * x, n); k = W > 0
    return X[k] / W[k], W[k]
yy = np.linspace(-3, 6, 90001); yy = yy[np.abs(yy) > 1e-3]
def majorant(ap, al):
    f = np.expm1(ap * np.log(np.maximum(1 - yy, 1e-300))) + ap * yy
    return max(((f - al * yy**2) / yy**4)[np.abs(yy) > 0.05].max(), 0) * 1.001
SA = np.linspace(-10, 10, 801); dA = SA[1] - SA[0]
def bound(E, R, a, eps, J, m2, al_extra=0.0, exact=True, given=None, flat=False):
    """E: squared shifts by block in units of a piece; R = 1 + rho, one number or one for each block. Returns -ln of what a party keeps."""
    E = np.array(E); tot = E.sum(); ap = a / (a - 1); j = np.arange(1, J + 1); R = R + np.zeros(2)
    xm = min(TAU, np.sqrt(128 * m2)); kmax = (xm * E / DIM).max(); xi, wi, _ = law(E / tot * (1.0 if flat else R + a * kmax), m2, J + 2)
    al = ap * (ap - 1) / 2 * 1.02 + al_extra; be = majorant(ap, al); mass = np.exp((a - 1) * (E / (2 * R)).sum())
    yn, wn = roots_hermitenorm(2 * J + 1); wn = wn / wn.sum(); hn = herm(J, yn)[1:]
    def nodes(x, w): return (hn[:, None, :] * (x[None, :, None] ** (j[:, None, None] / 2))).reshape(J, -1), np.outer(w, wn).ravel()
    Gx, wx = nodes(*merge(xi, wi, 40)); qs, qw = merge(*law(E / tot, m2, 30)[:2], 25)
    H = np.concatenate([herm(J, SA)[1:] * (q ** (j[:, None] / 2)) for q in qs], axis=1); w = np.concatenate([ph(SA + np.sqrt(q * tot)) * dA * c for q, c in zip(qs, qw)])
    k = mass / ap
    def pen(v, G, wg, hess):
        lam = v[J] / eps; y = v[:J] @ G / lam; f = al * y**2 + be * y**4; val = lam * k * (wg @ f)
        if not hess: return val
        f1, f2 = 2 * al * y + 4 * be * y**3, 2 * al + 12 * be * y**2; g = np.append(k * G @ (wg * f1), k * (wg @ (f - y * f1)) / eps); Hs = np.zeros((J + 1, J + 1))
        Hs[:J, :J] = k / lam * (G * (wg * f2)) @ G.T; Hs[:J, J] = Hs[J, :J] = -k / lam * G @ (wg * f2 * y) / eps; Hs[J, J] = k / lam * (wg @ (f2 * y * y)) / eps**2
        return val, g, Hs
    D = np.vstack([H, np.ones((1, H.shape[1]))])
    def F(v, t, hess=True):
        if (v <= 0).any(): return np.inf
        f, f1, f2 = sp(1 + v @ D, t); bar = t * 1e-3; val = w @ f - bar * np.log(v).sum()
        if not hess: return val + pen(v, Gx, wx, False)
        p, g, Hs = pen(v, Gx, wx, True)
        return val + p, g + D @ (w * f1) - bar / v, Hs + (D * (w * f2)) @ D.T + np.diag(bar / v**2)
    if given is None: v = np.abs(solve(np.sqrt(tot), E @ R / tot - 1, ('chi', 30 * eps / a), J)[1]) * 0.5 + 1e-9; v[J] = 0.01
    else: v = np.array(given)
    for t in (0.1, 0.03, 0.01, 3e-3, 1e-3, 3e-4) if given is None else ():
        for it in range(100):
            val, g, Hs = F(v, t); d = np.sqrt(np.diag(Hs)); step = -np.linalg.solve(Hs / d / d[:, None] + 1e-13 * np.eye(J + 1), g / d) / d; dec = -g @ step
            if dec < 1e-9: break
            s = 1.0
            while s > 1e-9 and not F(v + s * step, t, False) < val - 1e-4 * s * dec: s /= 2
            if s <= 1e-9: break
            v = v + s * step
    B = pen(v, *nodes(xi, wi), False); rough = w @ np.maximum(1 + v @ D, 0)
    if not exact: return -np.log(rough + B), v
    # kappa(q) on a grid, with the slack mu <= q <= (1 + kmax) mu, and the majorant in u = q - mean
    Sf = np.linspace(-12, 12, 2401); hf = herm(J, Sf)[1:]; qg = np.concatenate([np.linspace(0.01, 2, 300), np.linspace(2.05, 14, 60)])
    kap = np.array([max((ph(Sf + np.sqrt(q * tot) / c) * (Sf[1] - Sf[0])) @ np.maximum(1 + v[J] + (v[:J] * q ** (j / 2)) @ hf, 0) for c in (1, 1 + kmax)) for q in qg]) * np.sqrt(1 + kmax)
    x2, w2, _ = law(E / tot, m2, 60); u2 = (x2 - 1) * (1 + kmax); u = qg - 1 - kmax; n = m2 * DIM / xm**2; s2 = (m2 * (E / tot) ** 2 / DIM).sum() * (1 + kmax) ** 2
    ts = np.geomspace(0.05, 0.97 * (DIM / xm / 2 * tot / E).min() / (1 + kmax), 200); th = ts[:, None] * (1 + kmax) * xm * E / tot / DIM; cg = -(n * th).sum(1) - (n / 2 * np.log1p(-2 * th)).sum(1)
    right = np.exp(np.minimum((cg[:, None] - ts[:, None] * np.maximum(u, 0)[None, :]).min(0), 0)); left = np.exp(-np.maximum(-(qg - 1), 0) ** 2 / (4 * s2))
    i0 = np.searchsorted(qg, 1.0); mom = np.array([1, 0, w2 @ u2**2, w2 @ u2**3, w2 @ u2**4]); U = np.stack([(qg - 1) ** m for m in range(5)])
    def total(c):  # polynomial part in the mean, and the excess by shells under Chernoff's tails
        c = np.concatenate([c[:2], np.abs(c[2:])]); ex = np.maximum(kap - c @ U, 0); r, l = np.maximum.accumulate(ex[i0:]), np.maximum.accumulate(ex[:i0 + 1][::-1])
        return c @ mom + abs(c[1]) * kmax + r[0] + np.diff(r) @ right[i0:-1] + np.diff(l) @ left[1:i0 + 1][::-1]
    near = np.abs(qg - 1) < 2.5 * np.sqrt(2 * s2); fit = np.polyfit(qg[near] - 1, kap[near], 2)[::-1]; best = np.inf
    for c4 in (0, 10):
        best = min(best, minimize(total, np.concatenate([fit, [0.01, c4]]), method='Nelder-Mead', options=dict(maxiter=900, xatol=1e-5, fatol=1e-6)).fun)
    return -np.log(best + B), v, rough, best, B
ORD = [102, 150, 200, 260, 350, 520, np.inf]
def certs(T, f, lq, m2, part=1):
    """f: the term's share over T, one number or one for each block; part: the share of the key's variance on each block that stays hidden."""
    rho = np.array(f) * T; R = 1 + rho + np.zeros(2); E = 0.0203**2 * (T + rho) * np.array([11, 17]) / 28 * part
    J0 = {24: 5.5, 30: 7, 34: 8, 44: 10.5, 64: 15}[lq] * (np.log(12) / np.log(E @ R / E.sum() + 1.5)) ** 0.8; out = []
    for a1, a2 in zip(ORD, ORD[1:]):
        eps = (2 - 204 / a2) * np.log(2) / 2.0**lq
        c = sorted(((bound(E, R, a1, eps, J, m2, 0, False), J) for J in (int(J0) - 1, int(J0), int(J0) + 1, int(J0) + 2)), key=lambda x: -x[0][0])[:2]
        m, v = max(((bound(E, R, a1, eps, J, m2, given=r[1])[0], r[1]) for r, J in c), key=lambda x: x[0])
        out.append([a1, None if a2 == np.inf else a2, float(m), [float('%.6g' % x) for x in v]])
    return out

# the isotropic model
def basis(d, J, Kx, nr=24):
    r, wr = roots_genlaguerre(nr, d / 2 - 1) if d < 300 else (None, None)
    if r is None:  # Gauss rule of the gamma law by its recurrence
        k = np.arange(nr); al = d / 2 - 1; T = np.diag(2 * k + al + 1) + np.diag(np.sqrt(k[1:] * (k[1:] + al)), 1) + np.diag(np.sqrt(k[1:] * (k[1:] + al)), -1)
        r, V = np.linalg.eigh(T); wr = V[0] ** 2
    wr = wr / wr.sum(); t = 2 * r / d  # |x|^2 / d
    y = np.linspace(-10, 10, 801); wy = np.exp((d - 3) / 2 * np.log1p(-y * y / d)); wy /= wy.sum()
    Z = np.zeros((J + 1, len(y))); Z[0] = 1; Z[1] = y  # orthonormal zonal polynomials in y = sqrt(d) cos
    c = lambda n: np.sqrt(d * n * (n + d - 3) / ((2 * n + d - 4) * (2 * n + d - 2)))
    Z[1] = y / c(1)
    for n in range(1, J): Z[n + 1] = (y * Z[n] - c(n) * Z[n - 1]) / c(n + 1)
    rows, deg = [], []
    for l in range(1, J + 1):
        base = t ** (l / 2); V = np.stack([base * ((t - 1) * np.sqrt(d / 2)) ** k for k in range(Kx + 1)], 1) * np.sqrt(wr)[:, None]
        Qm, Rm = np.linalg.qr(V); Qm = Qm * np.sign(np.diag(Rm)) / np.sqrt(wr)[:, None]
        for k in range(Kx + 1): rows.append(np.outer(Qm[:, k], Z[l]).ravel()); deg.append(l + 2 * k)
    return np.array(rows), np.array(deg), np.outer(wr, wy).ravel(), np.outer(np.sqrt(t), y).ravel()
def iso(nu, rho, D, d, J, Kx, full=False):
    H, deg, w0, s = basis(d, J, Kx); w = w0 * np.exp(-nu * s - nu * nu / 2); up = (1 + rho) ** (deg / 2); n = len(deg); r = np.sqrt(D)
    def F(v, t, hess=True):
        bt = v * up; nb = np.sqrt(bt @ bt); f, f1, f2 = sp(1 + r * nb + v @ H, t); val = w @ f
        if not hess: return val
        pg = r * bt * up / nb; Dm = H + pg[:, None]
        return val, Dm @ (w * f1), (Dm * (w * f2)) @ Dm.T + (w @ f1) * r * (np.diag(up**2) / nb - np.outer(bt * up, bt * up) / nb**3)
    v = np.zeros(n); v[::Kx + 1] = solve(nu, rho, ('chi', 4 * D), J)[1][:J]
    for t in (0.1, 0.03, 0.01, 3e-3, 1e-3, 3e-4, 1e-4):
        for it in range(100):
            val, g, Hs = F(v, t); dd = np.sqrt(np.diag(Hs)); step = -np.linalg.solve(Hs / dd / dd[:, None] + 1e-13 * np.eye(n), g / dd) / dd; dec = -g @ step
            if dec < 1e-10: break
            st = 1.0
            while st > 1e-9 and not F(v + st * step, t, False) < val - 1e-4 * st * dec: st /= 2
            if st <= 1e-9: break
            v = v + st * step
    om = 1 + r * np.sqrt((v * up) @ (v * up)) + v @ H; A = sp(om, t)[1]  # the accept rule that the smoothed dual implies
    p = w @ A; err = ((H @ (w * A)) / up) / p
    return (-np.log(w @ np.maximum(om, 0)), -np.log(p), np.log2(err @ err / D)) + (v,) * full

# a term of signs: the bound
SEC = {4: 1 / 12, 6: 1 / 45, 8: 17 / 2520, 10: 31 / 14175, 12: 691 / 935550}  # -ln cos x = x^2/2 + x^4/12 + x^6/45 + ...
def sec(m): return SEC.get(m, 2 / m * (2 / np.pi) ** m * 1.001)
YL = np.linspace(-14, 14, 2801); dY = YL[1] - YL[0]
def keep(nu, rho, a, eps, v, p4, flip=False):
    """-ln of what a party keeps, with the certificate v, when sum of b^4 <= p4 rho^2 over all signs times coordinates."""
    J = len(v) - 1; R = 1 + rho; ap = a / (a - 1); lam = v[J] / eps; bt = v[:J] * R ** (np.arange(1, J + 1) / 2); Y = YL; H = herm(J, Y)
    x = p4**0.25 * np.sqrt(rho / R); lg = np.zeros(J + 1)
    for m in range(4, J + 1, 2): lg[m] = sec(m) * x**m
    c = np.zeros(J + 1); c[0] = 1
    for n in range(1, J + 1): c[n] = sum(m * lg[m] * c[n - m] for m in range(1, n + 1)) / n
    g = bt @ H[1:]; r = np.zeros_like(Y)
    for m in range(4, J + 1):
        if c[m]: r += c[m] * np.abs(sum(bt[j - 1] * np.exp(0.5 * np.log(np.arange(j - m + 1, j + 1)).sum()) * H[j - m] for j in range(m, J + 1)))
    t = np.linspace(0, 14, 1401); p = p4 * rho**2; th2 = (Y * Y / R)[:, None]
    ex = t * t / 2 + np.maximum(rho * t * t - (th2 * t * t + t**4 / 3) * p, 0) / 2
    C = np.minimum((np.exp(-ex).sum(1) - 0.5) * (t[1] - t[0]) / np.pi * np.sqrt(2 * np.pi * R), np.sqrt(R))
    f = np.maximum(phi_a((g + r) / lam, ap, 0.02)[0], phi_a((g - r) / lam, ap, 0.02)[0])
    pen = lam * (eps + (1 + eps) / ap * ((ph(Y) * dY * C) @ f))
    return -np.log((ph(S + nu) * dS) @ np.maximum(1 + pen + v[:J] @ herm(J, S)[1:], 0)), C[np.abs(Y) < 8].max()

# a term of signs: its damping
z = np.linspace(-40, 40, 16001)
def fisher(weights, dither=0.0):
    pts = np.array([np.dot(s, weights) for s in itertools.product((-1, 1), repeat=len(weights))]); pts, c = np.unique(np.round(pts, 9), return_counts=True); v = 1 + dither
    d = z[None, :] - pts[:, None]; e = np.exp(-d * d / (2 * v)) * (c / c.sum())[:, None] / np.sqrt(2 * np.pi * v); p = e.sum(0); dp = -(d * e).sum(0) / v
    return (dp * dp / np.maximum(p, 1e-300)).sum() * (z[1] - z[0])
def equal(k, rho): return fisher(np.full(k, np.sqrt(rho / k)))
def best(k, rho):
    f = lambda a: fisher(np.exp(a) / np.sqrt(np.exp(2 * a).sum()) * np.sqrt(rho))
    r = min((minimize(f, np.log(g) * np.arange(k), method='Nelder-Mead', options=dict(xatol=1e-2, fatol=1e-6, maxiter=250)) for g in (1.0001, 1.25, 1.6)), key=lambda r: r.fun)
    w = np.sort(np.exp(r.x)); return r.fun, w / w[0]

# hints that are any convex tilt
YC = np.linspace(-10, 10, 1201); wC = ph(YC) * (YC[1] - YC[0])
def convex(nu, rho, D, Dh, J, start, dp2=0.0):
    Y, wY = YC, wC; R = 1 + rho; j = np.arange(1, J + 1); up = R ** (j / 2); B = herm(J, Y)[:J] / np.sqrt(j)[:, None] * up[:, None]
    H = herm(J, S)[1:]; w = ph(S + nu) * dS; r = np.sqrt(D)
    cj = up**2 * np.maximum((j - 1) * dp2 * rho**2 / (4 * R**2), 1e-30)
    def F(v, t, hess=True):
        n3 = np.sqrt(cj @ v**2); g3 = cj * v / n3
        bt = v * up; nb = np.sqrt(bt @ bt); iso = isotonic_regression(-(v @ B), weights=wY); m = iso.x; n2 = np.sqrt(wY @ m**2)
        f0, f1, f2 = sp(1 + r * nb + Dh * (n2 + n3) + v @ H, t); val = w @ f0
        if not hess: return val
        e = iso.blocks; PB = np.add.reduceat(B * wY, e[:-1], axis=1) / np.sqrt(np.add.reduceat(wY, e[:-1])); A = PB @ PB.T; g2 = A @ v / n2
        Dm = H + (r * bt * up / nb + Dh * (g2 + g3))[:, None]
        return val, Dm @ (w * f1), (Dm * (w * f2)) @ Dm.T + (w @ f1) * (r * (np.diag(up**2) / nb - np.outer(bt * up, bt * up) / nb**3) + Dh * (A / n2 - np.outer(g2, g2) / n2 + np.diag(cj) / n3 - np.outer(g3, g3) / n3))
    v = solve(nu, rho, ('chi', start), J)[1][:J] * 0.5
    for t in (0.1, 0.03, 0.01, 3e-3, 1e-3, 3e-4):
        for it in range(300):
            val, gr, Hs = F(v, t); dd = np.sqrt(np.abs(np.diag(Hs))); step = -np.linalg.solve(Hs / dd / dd[:, None] + 1e-10 * np.eye(J), gr / dd) / dd; dec = -gr @ step
            if dec < 1e-10: break
            s = 1.0
            while s > 1e-12 and not F(v + s * step, t, False) < val - 1e-4 * s * dec: s /= 2
            if s <= 1e-12: break
            v = v + s * step
    return -np.log(F(v, 1e-6, False))
