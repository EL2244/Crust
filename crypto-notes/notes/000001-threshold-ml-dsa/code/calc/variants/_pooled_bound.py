"""A bound on the lack of the pooled pick under the plain rule, for all spectra that the caps allow, for pooled_pick_bound_*.py.

Units: v is the declared variance of a score, r = (tau / 256) |u|^2 is its variance given the latent u, and a spectrum is 1 + gamma times its mean."""
import numpy as np
from scipy.optimize import linprog, brentq
from scipy.special import logsumexp
from scipy.stats import binom, norm
from numpy.polynomial.hermite_e import hermeval

He = lambda n, x, v: v ** (n / 2) * hermeval(x / np.sqrt(v), [0] * n + [1])
DEV, TOP, FLOOR, OVER, DELTA = 0.4002, 5.402, 0.028, 1.016, 2. ** -12      # the caps, widened by the tolerance on kappa^2
Y, GAM, LN2 = np.linspace(1e-3, 14, 1400), np.linspace(FLOOR - 1, TOP - 1, 260), np.log(2)


class Row:
    def __init__(s, tau, T, v, K, L, rms=1.1, cut=6.5, share=0.8, far=0., outer=0., bits=90):
        """outer: the sum of the sizes of the values in outer shells, and far: the further free length that they give, in nat. 1.0002 and 1.002 cover the rounding of latents."""
        s.bits, s.outer = bits, outer * outer * v / T / tau / 128
        s.tau, s.T, s.v, s.K, s.L, s.cut, s.p, s.far, s.room, s.top_room = tau, T, v, K, 1.002 * L, cut, share, far, 1.0002, 1.0002
        s.free = 2 * (0.004 + 13.9 * np.sqrt(v / T / tau) / 8)      # the chance that a coefficient of a cheater's latent has two values
        s.rho, s.S = tau / 256, DEV * rms
        s.chi = np.maximum.accumulate(2 * np.log1p(s.rho * (np.cosh(Y) - 1)) / (s.rho * Y ** 2)) * 1.0005
        s.kappa, s.half = s.chi[-1], binom.sf(tau - 1, 256, s.rho)

    def length(s, n):
        """The length that the free parts of n cheaters pass with chance under 2^-bits, in nat."""
        j = np.arange(n + 1); t = np.geomspace(1e-3, 2, 80)
        return DELTA * np.sqrt(np.min((256 * logsumexp(binom.logpmf(j, n, s.free) + t[:, None] * j * j, axis=1) + s.bits * LN2) / t)) + s.far if n else 0.

    def P(s, x, v):
        return sum(s.a[i] * He(i, x, v) for i in range(5))

    def fit(s, hi, R):
        x, g = np.linspace(-1.4 * hi, hi, 400), 1 + s.S * np.linspace(-1, 1, 9)
        A = np.vstack([-np.array([He(n, x, y * s.v) for n in range(5)]).T for y in g])
        b = np.concatenate([-(1.001 * OVER * np.exp(x - y * s.v / 2) + 4.1 * R / 32768) for y in g])
        c = np.array([1., 0, 0, 0, 0]) + 3e-4 * np.array([He(n, np.array([hi]), s.v)[0] + He(n, np.array([-hi]), s.v)[0] for n in range(5)])
        s.a, s.hi = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * 5).x, hi

    @staticmethod
    def dual(F):
        """A bound on the sum of F(gamma) over 128 roots, for gamma of mean 0 and root mean square at most DEV."""
        be = np.concatenate([[0], np.geomspace(1e-5, 3, 36)]); H = F[None] - be[:, None] * GAM ** 2
        lo, up = np.full(len(be), -6.), np.full(len(be), 6.)
        for _ in range(26):
            m = (lo + up) / 2; right = GAM[np.argmax(H - m[:, None] * GAM, axis=1)] > 0
            lo, up = np.where(right, m, lo), np.where(right, up, m)
        return (128 * np.min(be * (DEV ** 2 + (GAM[1] - GAM[0]) ** 2 / 4) + np.max(H - lo[:, None] * GAM, axis=1))) + 0.01      # with the gaps of the grid

    def moment(s, vc, eta, N=0., less=0.):
        """log E[exp(eta r + N xi - less v_c / 2); c admissible] over a normal latent of declared variance vc."""
        lam = vc / s.tau * (1 + np.append(GAM, 0)); d = 1 - 2 * eta * s.room * s.rho * lam
        if d.min() < 0.02:
            return np.inf
        mean = lambda f: s.outer * (f[:-1] + (TOP - 1) * np.maximum(f[:-1] - f[-1], 0) + np.maximum(f[-1] - f[:-1], 0))      # a fixed part kappa e_j g of the latent, for any spectrum of its owner
        if N == 0:
            return s.dual(-np.log(d[:-1]) + mean(eta * s.rho / d))
        w = N * N * s.top_room * lam / d / 2 - less * lam / 2; w, w0, s2 = w[:-1], w[-1], 2 * s.kappa * s.rho
        mu = np.maximum(0, w - w0 - (1 - 1 / (1 + (s.cut - 1) * s.tau / (128 * s2))) / s2) / 128
        low = w0 - np.max(mu / np.maximum(GAM ** 2, 1e-9)) * 128 * DEV ** 2
        w = w - 128 * mu; x = s2 * (w - low)
        return np.inf if x.max() > 0.995 else s.dual(-np.log(d[:-1]) + s.tau * w / 128 + s.cut * s.tau * mu - np.log1p(-x) - x + mean(eta * s.rho / d + s2 * N * N / 4 / d ** 2 / (1 - np.append(x, s2 * (w0 - low))))) - np.log(s.p * s.half)

    def mean(s, xg, lg, r, M):
        """A majorant A + B x^2 + C (v_c - vc) + sum y_t (cosh tx - 1 - t^2 x^2 / 2) of the even part of exp(lg), best at r. Returns its mean as a function of r."""
        X = xg[-1]; x = np.concatenate([np.linspace(0, X, 64), X * np.array([1.03, 1.2, 2])]); t = np.geomspace(0.5, 1.6 * X / r + 3, 22)
        logH = lambda x: np.where(np.outer(x, t) > 30, np.outer(x, t) - LN2 - 1e-9, np.log(np.maximum(np.cosh(np.minimum(np.outer(x, t), 30)) - 1 - np.outer(x, t) ** 2 / 2, 1e-300)))
        k = np.interp(t * M, Y, s.chi, right=s.kappa) * t * t / 2
        lex = lambda q: np.where(k * q > 30, k * q, np.log(np.expm1(np.minimum(k * q, 30)) - t * t * q / 2 + 1e-300)) - np.log(s.p)
        even = lambda x, j: np.logaddexp(np.interp(x, xg, lg[j][0], right=lg[j][1]), np.interp(-x, xg, lg[j][0], left=lg[j][1])) - LN2
        l0 = lex(r); f = np.unique(np.concatenate([np.linspace(0, 1.03 * X, 1600), xg[xg >= 0], [X * (1 + 1e-9)]])); lf = logH(f) - l0; ef = [even(f, j) for j in (0, 1)]
        for turn in range(4):      # points of a finer grid that fail join the program
            lH, rows, rhs = logH(x), [], []
            for j, sg in enumerate((-1, 1)):
                g = even(x, j); w = np.maximum(g, 0)
                A = np.hstack([np.exp(-w)[:, None] * np.stack([np.ones(len(x)), x * x / r, np.full(len(x), sg * s.S)], 1), np.exp(np.minimum(lH - l0 - w[:, None], 10))])
                A[np.abs(A) < 1e-9] = 0; rows.append(-A); rhs.append(-np.exp(g - w))
            for how in ("highs-ds", "highs-ipm"):
                res = linprog(np.concatenate([[1, 1, 0], np.ones(len(t))]), A_ub=np.vstack(rows), b_ub=np.concatenate(rhs), bounds=[(-50, None), (0, None), (-50, 50)] + [(0, None)] * len(t), method=how)
                if res.status == 0:
                    break
            else:
                return None
            z = res.x; on = z[3:] > 0; H = np.exp(np.minimum(lf[:, on], 600)) @ z[3:][on]
            m = [z[0] + z[1] * f * f / r + sg * s.S * z[2] + H for sg in (-1, 1)]
            if min(y.min() for y in m) <= 0:
                return None
            d = np.maximum(ef[0] - np.log(m[0]), ef[1] - np.log(m[1]))
            if d.max() < 2e-4 or turn == 3:
                break
            pk = np.where((d[1:-1] >= d[:-2]) & (d[1:-1] >= d[2:]) & (d[1:-1] > 1e-4))[0] + 1; x = np.concatenate([x, f[pk], [f[np.argmax(d)]]])
        lift = max(1, np.exp(min(d.max(), 50))) * 1.0002
        return lambda q: lift * (z[0] + z[1] * q / r + np.exp(np.minimum((lex(q) - l0)[on], 600)) @ z[3:][on])

    def table(s, th, h, vc, vh, mus):
        """log E_z exp(th Pbar(x + z) + beta (h -+ (x + z))) at the best beta, with Pbar continued by its tangents past +-h; raised over shifts at the two prices mus."""
        bar = lambda y, w: np.maximum(s.P(y, w + vh * (1 - s.S)), s.P(y, w + vh * (1 + s.S)))
        unit = np.concatenate([-np.geomspace(1, 0.0005, 36), [0], np.geomspace(0.0005, 1, 36)]); wide = np.maximum(np.diff(unit, prepend=unit[0]), np.diff(unit, append=unit[-1]))
        if vh == 0:
            xg, mu = np.linspace(-h - 0.6, h + 0.6, 201), mus[0]; y = np.clip(xg[:, None] + (2 * h + 0.6) * unit, -h, h)
            dx = xg[1] - xg[0]; rim = mu * dx ** 2 / 8 * (np.abs(xg) > h - dx - th * max(abs(s.P(np.array([u * h]), vc * (1 - s.S)) - s.P(np.array([u * (h - 0.01)]), vc * (1 - s.S)))[0] for u in (1, -1)) * 220 / mu)      # not convex near the ends
            gap = np.maximum(np.diff(y, prepend=y[:, :1]), np.diff(y, append=y[:, -1:]))
            return xg, [[(np.max(th * s.P(y, vc * (1 + sg * s.S)) - mu * (y - xg[:, None]) ** 2 / 2 + mu * gap ** 2 / 8, axis=1) + rim, th * s.P(np.array([h]), vc * (1 - s.S))[0] - mu * 0.18) for sg in (-1, 1)]] * 2
        sz = np.sqrt(s.L * vh); X = h + 3 * sz + 0.2; xg = np.linspace(-X, X, 141); ws = [vc * (1 + sg * s.S) for sg in (-1, 1)]; one = lambda y, w: bar(np.array([y]), w)[0]
        up, down = ([max((one(u * (h + 1e-4), w) - one(u * h, w)) / 1e-4, 0) for w in ws] for u in (1, -1)); steep = th * max(up + down)
        bs = np.concatenate([[0], np.linspace(0.3, 2.4, 6) * max(th * max(up), 1 / sz), [steep]]); reach = 9 + (bs.max() + steep) * sz; far = (bs.max() + steep) / min(mus) + 0.05
        xs = np.concatenate([np.linspace(-X - far, -X, 30)[:-1], np.linspace(-X, X, 181), np.linspace(X, X + far, 30)[1:]])
        z = np.arange(-reach, reach + 0.1, 0.3); lw = -z * z / 2 - np.log(2.5066 / 0.3) + 1e-4; y = np.concatenate([[xs[0] - reach * sz - 1], np.linspace(-h, h, 600), [xs[-1] + reach * sz + 1]])
        Pl = [th * (bar(np.clip(y, -h, h), w) + np.maximum(y - h, 0) * p + np.maximum(-h - y, 0) * q) for w, p, q in zip(ws, up, down)]
        left, right, edge = np.full((2, 2, len(xg) - 1), np.inf), np.full((2, 2, len(xg) - 1), np.inf), np.zeros((2, 2))
        for b in bs:
            for sign in ((1,) if b == 0 else (1, -1)):
                val = np.empty((2, 2, len(xg)))
                for j in (0, 1):
                    sm = logsumexp(np.interp(xs[:, None] + z * sz, y, Pl[j] + b * (h - sign * y)) + lw, axis=1); slope = np.abs(np.diff(sm) / np.diff(xs)).max()
                    for i, mu in enumerate(mus):      # the best shift is a slope over mu
                        val[i, j] = np.max(np.interp(xg[:, None] + slope / mu * unit, xs, sm) - mu * (slope / mu * unit) ** 2 / 2 + mu * (slope / mu * wide) ** 2 / 8, axis=1)
                new = ((val[..., :-1] + val[..., 1:]).sum(1) < (left + right).sum(1))[:, None]      # one beta for a cell and for both ends of the range of v_c
                left, right = np.where(new, val[..., :-1], left), np.where(new, val[..., 1:], right)
                if b == bs[-1]:
                    edge = np.maximum(edge, val[:, :, -1 if sign == 1 else 0])      # with this slope the value cannot rise past the last point
        best = np.maximum(np.append(left, right[..., -1:], axis=2), np.append(left[..., :1], right, axis=2))
        return xg, [[(best[i, j], edge[i, j]) for j in (0, 1)] for i in (0, 1)]

    def gain(s, n, Ns):
        """What the free parts add to the largest score, at these slopes: one step for each free place under the challenge, and the further length."""
        return n * s.tau * s.free * np.expm1(Ns * DELTA) + Ns * (np.sqrt(s.tau) * s.far + DELTA)

    def largest(s, f, lo, hi, vh, mu):
        """log b(x): the integral over lo < x + y <= hi of exp(f(x + y)) against the largest normal density of the honest part y, with the price of the shift that y gives the other scores."""
        x = np.linspace(-1.5 * abs(hi) - 1, 1.5 * abs(hi) + 1, 401); n = 16 if hi - lo < 1 else 90; z = np.linspace(lo, hi, n + 1); dz = np.log((hi - lo) / n)
        if vh == 0:
            return x, None, z
        d = vh * (1 + s.S * np.linspace(-1, 1, 7)); y = z[None] - x[:, None]
        k = 1 / d - 1.25 * mu * np.maximum(s.L * vh / d - 1, 0)
        if k.min() <= 0:
            return None
        den = np.max(-y[..., None] ** 2 * k / 2 - np.log(2 * np.pi * d) / 2, axis=2) + 0.01; g = den + f(z)[None]
        return x, logsumexp(np.maximum(g[:, 1:], g[:, :-1]), axis=1) + dz, z

    def price(s, b, f, a, vc, etas, Ns, ET, EU, n=0):
        """min over N of a bound on log E[exp(eta r) b(xi)^a], for each eta: by the variance of xi given c (ET), or given the latent (EU)."""
        x, lb, z = b; w = vc * np.geomspace(0.3, 60, 90); dx = x[1] - x[0]
        if lb is None:      # no honest part: b is exp(f) on its range
            g = f(z)[None] - z[None] ** 2 / 2 / w[:, None] + s.gain(n, np.abs(z)[None] / w[:, None]); G = logsumexp(np.maximum(g[:, 1:], g[:, :-1]), axis=1) + np.log(abs(z[1] - z[0])) - np.log(2 * np.pi * w) / 2
            al = np.max(f(z)[None] - Ns[:, None] * np.abs(z)[None], axis=1)
        else:
            g = a * lb[None] - x[None] ** 2 / 2 / w[:, None] + s.gain(n, np.abs(x)[None] / w[:, None]); G = np.logaddexp(logsumexp(g, axis=1) + np.log(dx) - np.log(2 * np.pi * w) / 2 + 0.01, a * lb.max() + norm.logsf(x[-1] / np.sqrt(w)) + LN2)
            al = np.max(a * lb[None] - Ns[:, None] * x[None] * np.sign(z[-1]), axis=1) + Ns * dx
        if s.outer:      # a normal part with a mean m has phi_w(x - m) exp(-N^2 w / 2 - N m) <= exp(-N x) / sqrt(2 pi w)
            g = f(z)[None] - Ns[:, None] * np.abs(z) if lb is None else a * lb[None] - Ns[:, None] * x
            H = logsumexp(np.maximum(g[:, 1:], g[:, :-1]), axis=1) + np.log(abs(z[1] - z[0]) if lb is None else dx) - np.log(np.pi * 1.1 * vc) / 2 + s.gain(n, Ns) + 1.9
            H = H if lb is None else np.where(g[:, 0] < g.max(1) - 20, H, np.inf)
            return np.minimum(np.min(H + ET, axis=1), np.min(al + s.gain(n, Ns) + EU, axis=1))
        most = vc * s.top_room * (1 + s.S) / np.maximum(1 - np.maximum(etas, 0) * vc * s.room * TOP / 128, 1e-9); out = []
        for e in range(len(etas)):
            m = np.searchsorted(w, most[e]) + 1
            out.append(min(np.min(np.max(G[None, :m] - Ns[:, None] ** 2 * w[None, :m] / 2, axis=1) + 0.3 + ET[e]), np.min(al + s.gain(n, Ns) + EU[e])))
        return np.array(out)

    def bound(s, R, h=0, a=1., eta=0., at=1., wide=11.2, show=False, alone_c=False, rough=False, slant=0):
        """log2 of E[lbar; lbar > exp(eta)] by the moment of order a, for lbar over 2 E_H (S - at R)_+ / R with h honest signers. h = 0 bounds the mean lack for fixed keys."""
        v, K = s.v, s.K; vc, vh = max(v * (s.T - h) / s.T, 1e-3 * v), 0 if alone_c else v * h / s.T; M = wide * np.sqrt(vc * s.room / s.tau) + np.sqrt(128 * s.outer); G = at * R - (s.T + 2) * R / 32768
        seg = vc * s.room * np.array(([0, .9, 1.3, 1.7, 2.15, 2.7, 3.4, 4.3] if rough else [0, .8, 1.05, 1.3, 1.5, 1.7, 1.9, 2.15, 2.4, 2.7, 3.1, 3.6, 4.3]) + ([5.2, 6.2, 7.4] if wide > 12 else []))
        nc = max(s.T - max(h, 1), 0); sh = s.L * s.tau * s.length(nc) ** 2      # the free parts shift the scores by a vector of at most this squared length
        etas = np.linspace(0, 0.97, 8 if rough else 14) * 128 / (vc * s.room * TOP); ends = np.where(etas > 0, seg[:-1, None], seg[1:, None]) * etas
        vt = vc + vh; Pm = lambda x: max(s.P(np.array([x]), vt * (1 + y * s.S))[0] for y in (-1, 1)); dh = (1.2 if rough else 0.6) * np.sqrt(v)
        lv = np.arange(5.4 * np.sqrt(v), brentq(lambda x: Pm(x) - G, 0, 30) + dh, dh); vH = vh * (1 + s.S)
        mu0 = min(400., 0.9 / a / max(sh, 1e-4)); mu = min(max(480 / R, 0.1 / (vh * s.L) ** 0.9 * slant), 0.3 / (vh * s.L)) if vh else mu0
        Ns = np.arange(1, wide * 1.45 / np.sqrt(v), (1.5 if rough else 0.75) / np.sqrt(v)) * (1 if h == 0 else min(a, 1.5)); fine = np.linspace(etas[0], etas[-1], 50); Ef = np.array([s.moment(vc, e) for e in fine]); E0 = np.interp(etas, fine, Ef)
        less = (0,) if rough else (0, 3, 9); ETs = [np.array([[s.moment(vc, e, N, x) for N in Ns] for e in etas]) for x in less]; ET = ETs[0]
        EU = np.interp(etas[:, None] + np.interp(Ns * M, Y, s.chi, right=s.kappa) * Ns ** 2 / 2, fine, Ef, right=np.inf) - np.log(s.p)
        ths = np.geomspace(0.12, 6, 17) * 40 / R / a; under, tops, start = [], [], [9, 9]
        for hh in lv:
            lo = hh - dh; tabs, tp = {}, {}
            both = lambda z, th, x: np.max([th * s.P(u * z, vc * (1 + y * s.S) + vh * (1 + q * s.S)) + x / 2 / a * vc * (1 + y * s.S) for u in (-1, 1) for y in (-1, 1) for q in (-1, 1)], axis=0)
            zero = lambda z: 0 * z; alone = s.price(s.largest(zero, lo, hh, vh, 0), zero, a, vc, etas, Ns, ET, EU, nc)
            def value(i, kind, j):
                if not 0 <= i < len(ths) or ths[i] * a * Pm(hh) > 45:
                    return np.inf
                if i not in tabs:
                    tabs[i] = s.table(ths[i], hh, vc, vh, (mu0, mu))
                xg, lg = tabs[i]; f = s.mean(xg, [(a * p, a * q) for p, q in lg[kind]], 0.3 * seg[j] + 0.7 * seg[j + 1], M)
                if f is None:
                    return np.inf
                rr = np.linspace(seg[j], seg[j + 1], 9); m = np.array([f(q) for q in rr]); chord = np.log(np.maximum(m[1:], m[:-1]))      # the mean rises with r
                core = np.max((K - kind) * chord[None] - etas[:, None] * np.where(etas[:, None] > 0, rr[:-1], rr[1:]), axis=1)
                if kind and i not in tp:
                    tp[i] = np.full(len(etas), np.inf)
                    for x, E in zip(less, ETs):      # P falls as v_c rises, and exp(-x v_c / 2) joins the moment
                        f = lambda z: both(z, ths[i], x); b = s.largest(f, lo, hh, vh, mu)
                        tp[i] = tp[i] if b is None else np.minimum(tp[i], s.price(b, f, a, vc, etas, Ns, E, EU + (np.inf if x else 0), nc))
                return np.min(core + (tp[i] if kind else E0)) + a * np.log(2 / (np.e * ths[i] * R)) - a * ths[i] * G + a * sh / 2 * (mu0 if kind == 0 or vh == 0 else 5 * mu)
            res = []
            for kind in (0, 1):
                cap, got, i = np.min((alone if kind else E0) - ends, axis=1) + a * np.log(8), [], start[kind]      # the added mass is at most 8
                for j in range(len(seg) - 1):
                    while i > 0 and ths[i] * a * Pm(hh) > 45:
                        i -= 1
                    val = {k: value(k, kind, j) for k in (i - 1, i, i + 1)}
                    for way in (-1, 1):
                        while val.get(i + way, np.inf) < val[i]:
                            i += way; val[i + way] = value(i + way, kind, j)
                    got.append(min(val[i], cap[j]))
                    if j == 3:
                        start[kind] = i
                res.append(logsumexp(got))
            under.append(res[0]); tops.append(res[1])
            if show:
                print("    h %.2f, P %.1f: all under %.1f, largest here %.1f" % (hh, Pm(hh), res[0] / LN2, res[1] / LN2), flush=True)
            if len(tops) > 3 and (tops[-1] + a * np.log(K)) < min(under) - 14:
                break
        last = np.min(np.minimum(ET, EU)[0] + s.gain(nc, 1.5 * Ns) + Ns ** 2 * vH / 2 / a - Ns * lv[len(tops) - 1]) + a * np.log(8); two = np.log(2 * K)
        tot = min(a * logsumexp([under[i] / a] + [two + x / a for x in tops[i + 1:]] + [two + last / a]) for i in range(len(tops)))
        s.part = tot
        return logsumexp([tot + (1 - a) * eta, np.min(E0 - etas * seg[-1]) + np.log(8), np.log(4096) + norm.logsf(wide)]) / LN2

    def over(s, R, h=0, a=1., eta=0.):
        """log2 of the same for the sum over k of E_H (1.016 exp(xi - v/2) - P + eps)_+ / R, heavy against exp(eta) W^c / R."""
        vc, vh = max(s.v * (s.T - h) / s.T, 1e-3 * s.v), s.v * h / s.T; Ns = np.arange(3, 17, 0.35) / np.sqrt(s.v); best = np.inf; g = 1 + s.S * np.linspace(-1, 1, 13)
        for x in (1, 4, 10):
            if (h, x) not in s.__dict__.setdefault("memo", {}):
                s.memo[h, x] = np.array([[s.moment(vc, 0, N, x) for N in Ns]])
            gap = lambda z, w: np.log(np.maximum(OVER * np.exp(z - w / 2) - s.P(z, w) + 4.1 * R / 32768, 1e-300))
            f = lambda z: np.max([gap(z + 0.01, vc * y + vh * q) + ((x + a - 1) / 2 / a) * vc * y for y in g for q in (g[0], 1, g[-1])], axis=0) + 0.02
            p, lb, z = s.largest(f, s.hi - 0.01, s.hi + 6 * np.sqrt(s.v), vh, 0)
            best = min(best, s.price((p, lb if lb is None else lb - p + p / a, z), f, a, vc, np.zeros(1), Ns, s.memo[h, x], np.full((1, len(Ns)), np.inf), s.T - max(h, 1))[0])
        return (np.log(s.K / R) + best + a * np.log(1.3) + (1 - a) * eta + s.gain(s.T - max(h, 1), 2 * (a - 1))) / LN2      # 1.3: the bound holds for each opened remainder

    def tail(s, x):
        """log2 of the chance that some score, or the cheaters' part of one, passes x in size."""
        Ns = np.arange(3, 30, 0.5) / np.sqrt(s.v)
        return (np.log(4 * s.K) + min(s.moment(s.v, 0, N) + s.gain(s.T - 1, N) - N * x for N in Ns)) / LN2

    def cap(s, R, most, target=-72):
        """Fits the envelope at the least cap at which the sum of l_k has a mean under 2^-74 and heavy parts under 2^target at some counts of honest signers."""
        def f(hi):
            s.fit(hi, R)
            return max([s.over(R) + 74 + target] + [min(s.over(R, h, a, FAIL) for a in (1, 1.2, 1.5)) for h in {1, min(most, round(.18 * s.T)), min(most, round(.3 * s.T))}]) - target
        s.fit(brentq(f, 6 * np.sqrt(s.v), 13 * np.sqrt(s.v), xtol=0.02) + 0.01, R)
        import pooled_pick_integers as I      # whole coefficients on the scale, certified by interval arithmetic
        I.SPREAD = I.Fr(44, 100); v, top = I.Fr(round(s.v * 1000), 1000), I.Fr(int(s.hi * 4096) + 1, 4096)
        s.n = I.fit(v, R, top, int(np.ceil(s.a[4] * I.scale(R) / 2 ** 54))); s.sure = isinstance(I.certify(s.n, v, R, top), int); s.a, s.hi = [float(y) for y in I.reals(s.n, R)], float(top)


HIGH, FAIL = -7 * LN2, np.log(0.0029 / 1024)      # heavy: over 2^-7 of the mass of high, or over 2^-10 of the floor 0.0029 W^c / R under a failure


def honest(row, R, h, rough=False, ms=(0.3, 0.2, 0.12, 0.06, 0.03), guarded=True):
    """log2 of the heavy parts with h honest signers: high, views with a mass of high under m, failures, and guarded; and m."""
    x = h / row.T; a = 1 + 3.3 * x * (1 + (row.K - 32) / 300) ; rough = rough or x > 0.55
    for m in ms:
        low = row.bound(R, h, at=0.98 - m, alone_c=True, rough=True) + np.log2(25.1 * m) + HIGH / LN2
        if low < -74:
            break
    return (min(row.bound(R, h, y, HIGH + np.log(m), rough=rough, slant=z) for y, z in (((a, 0),) if x > 0.2 or rough else ((a, 2), (1, 0), (1, 2)))), low,
            min(row.over(R, h, y, FAIL) for y in (1, 1.2, 1.5, 2, 2.8, 4)), row.bound(R, h, at=1.99, rough=True, wide=12.5) if guarded else 0, m)


OUTER = ((11.7, .006, -15.5), (19.2, .012, -32), (26.7, .018, -49), (31, .024, -66))      # sum of sizes, further length, log2 of the weight


weight = lambda n, j: j * (np.log2(n) - 28.8) - np.log2(np.prod(np.arange(1., j + 1)))      # j values in the 27 last shells, with 44 points for the last one


def job(x):
    (name, tau, T, most, v, K, L, R), what = x
    row = Row(tau, T, v, K, L); row.cap(R, most)
    def like(**k):
        f = Row(tau, T, v, K, L, **k); f.a, f.hi = row.a, row.hi
        return f
    add = lambda xs: np.log2(np.sum(2. ** np.array(xs)))
    if what == "mean":
        import _pooled_pick as pp
        pp.MU = 0; far = [(like(outer=g, far=f), p) for g, f, p in OUTER]
        return (row.hi, row.n, row.sure, row.a, add([row.bound(R)] + [f.bound(R, rough=True) + p for f, p in far]), add([row.over(R)] + [f.over(R) + p for f, p in far]), row.length(T - 1) / DELTA,
                honest(row, 0.9 * R, min(most, round(.25 * T)))[0], pp.spread(v, K, 4)[0],
                max(np.max(np.exp(y - w / 2) / row.P(y, w)) for w in np.linspace(0, 1.44 * v, 9) + 1e-6 for y in [np.linspace(-8, np.log(8 * R) + w / 2, 400)]))
    if what == "aborts":      # S_K over 4R, and a score out of range: free places at 2^-170, up to ten narrow outer shells, and j wide ones
        x = min(14 * LN2 - 0.73 * v - 0.05, np.log(8 * R) - 0.05); far = [(like(outer=11.7 * j, far=.016 + .006 * j, bits=170), weight(T, j)) for j in range(6)]
        return add([min(add([f.bound(R, at=3.8, wide=15, rough=True) + np.log2(2.5), f.tail(x)]), 0) + p for f, p in far] + [-160])
    y = honest(row, R, what); z = [honest(like(outer=g, far=f), R, what, True, (y[4],), False) for g, f, _ in OUTER]
    bar = add([min(like(outer=11.7 * j, far=.016 + .006 * j, bits=170).bound(R, what, at=7.8, wide=15, rough=True, alone_c=True) + np.log2(2.5), 0) + weight(T - what, j) for j in range(6)])
    last = like(outer=31, far=.024); star = 4 + 7 / 8 * add([row.bound(R, what, at=7.9, wide=15, rough=True), last.bound(R, what, at=7.9, wide=15, rough=True) - 15.5])      # Hoelder; K |P|_8 / R is under 2^4
    guard = last.bound(R, what, at=1.99, rough=True, wide=12.5) + 1 - 15.5
    return list(y) + [add([add(q[:3]) + p for q, (_, _, p) in zip(z, OUTER)] + [guard]), bar, star]


def run(rows):
    from multiprocessing import Pool
    ok = True
    with Pool(2) as pool:
        for r in rows:
            name, tau, T, most, v, K, L, R = r
            out = pool.map(job, [(r, "mean"), (r, "aborts")] + [(r, h) for h in range(1, most + 1)], 1); (hi, n, sure, a, mean, over, length, short, model, ratio), aborts, hs = out[0], out[1], np.array(out[2:])
            z = np.log2(1.4 * max(np.sum(2. ** (y[[0, 1, 2, 3, 5]] + [0, 0, 0, 1, 0])) for y in hs) + 44 * (2. ** -78 + 2. ** -84) + 2. ** -78 + 2. ** -84 + 2. ** -90 + 2. ** hs[:, 7].max())
            aborts = np.log2(2. ** aborts + 2. ** hs[:, 6].max()) + 0.5
            al, g = 1000, lambda e: np.expm1(1000 * e) / (1000 * e)
            tb = 1.12 * 2. ** 68 * K * R * 2. ** -96 * max(np.expm1(1.44 * v * h / T) * np.exp(1.46 * v * (T - h) / T + 0.034) for h in range(1, most + 1))
            loss = 2. ** (z + 68) + g(2. ** -7) * (1.4 * 2. ** (mean + 68) + 2. ** -19) + g(2. ** -10) * (1.4 * 2. ** (over + 68) + 2. ** -14) + 0.3751 + 0.51 * al * ((2. ** 32 * 2. ** -42.2 + np.sqrt(tb)) ** 2 + 360 * 2. ** 68 * K / R * 2. ** -98) + 192 * LN2 / al
            print("%s: v %.3f, K %d, L %.2f, R %d; cap %.1f, envelope %s" % (name, v, K, L, R, np.exp(hi - v / 2), ", ".join("%.4f" % x for x in a)))
            print("   integers: top %d; %s; certified %s; free length %.1f steps; W over P at most %.1f" % (round(hi * 4096), ", ".join(map(str, [n[0] >> 46, n[1] >> 32, n[2] >> 15] + n[3:])), sure, length, ratio))
            print("   mean of l_0 2^%.1f, of the l_k 2^%.1f; aborts 2^%.0f; B* 2^%.0f" % (mean, over, aborts, hs[:, 7].max()))
            print("   by h (high, low mass, failures, guarded, outer values; m0): " + "; ".join("%d: %s; %.2f" % (h + 1, " ".join("%.0f" % x for x in y[[0, 1, 2, 3, 5]]), y[4]) for h, y in enumerate(hs)))
            print("   Z - 1 under 2^%.1f; loss %.2f bits at order %d; controls: high at 0.9 R 2^%.1f, and the model with no ranking asks R = %.0f" % (z, loss / LN2, al, short, model), flush=True)
            ok = ok and aborts < -141 and hs[:, 7].max() < -100 and sure and ratio < 4 and loss / LN2 < 1.7 and short > hs[min(most, round(.25 * T)) - 1][0] + 5 and model < R
    print("ok" if ok else "FAIL")
    raise SystemExit(0 if ok else 1)
