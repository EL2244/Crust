#!/usr/bin/env python3
"""The overflow bound for every filtered key, and the first term of the proposal bound for exact tables.

The free choices (cut Theta, power h, levels Q, tilts, triples for K) are searched in double precision.
The bound is then evaluated at these choices in interval arithmetic; the factor 1 + eta is left out."""
import sys
from math import comb, exp, sqrt, acosh
from multiprocessing import Pool
from mpmath import iv
from scipy.special import logsumexp, gammaln
from scipy.optimize import minimize_scalar
from sets import *

V = {128: '0.2644', 256: '0.2563'}
KAPPA, PHI0 = '1.07', 2.0 ** -14
iv.prec = 64


def pairs(e):
    """W -> sum of binomial products."""
    t = {}
    for i in range(e + 1):
        for j in range(e + 1):
            w = ((e - 2 * i) ** 2 + (e - 2 * j) ** 2) // 2
            t[w] = t.get(w, 0) + comb(e, i) * comb(e, j)
    return t


def below(xi, b, A, start=0.0):
    """Certifies ln(1 + xi cosh x) - b x^2 <= A for x >= start. The first part is convex with slope below 1,
    so a cell of width c exceeds its ends by at most b c^2 / 4, and the function falls beyond 1 / (2b)."""
    def f(x):
        x = iv.mpf(x)
        return iv.log(1 + xi * (iv.exp(x) + iv.exp(-x)) / 2) - b * x * x
    end = float((1 / (2 * b)).b) + 0.01
    stack = [(start, f(start).b, end, f(end).b)]
    while stack:
        x, fx, y, fy = stack.pop()
        if (iv.mpf(max(fx, fy)) + b * (iv.mpf(y) - x) ** 2 / 4).b <= A.a:
            continue
        if y - x < 1e-9:
            return False
        m = (x + y) / 2
        fm = f(m).b
        stack += [(x, fx, m, fm), (m, fm, y, fy)]
    return True


class K:
    """ln K(y) <= min(sqrt(k y), min over lines alpha + b y)."""

    def __init__(self, d, k):
        self.d, self.k, self.done = d, k, {}
        xi0, lines = k / (d - k), []
        for b in np.geomspace(0.004, 0.14, 260):
            x = np.linspace(0, 1 / (2 * b), 3000)
            lc = np.logaddexp(x, -x) - log(2)
            slack = b * x[1] ** 2 / 4 + 1e-8
            top = lambda lx: (np.logaddexp(0, lx + lc) - b * x * x).max() + slack
            r = minimize_scalar(lambda lx: d * top(lx) - k * lx, bounds=(-80, 1), method='bounded')
            two = (r.fun - log(comb(d, k)), b, exp(r.x), top(r.x))
            three = (d * (log(1 - k / d) + top(log(xi0))), b, None, top(log(xi0)))
            lines.append(min(two, three, key=lambda t: t[0]))
        self.lines = lines
        self.al, self.b = np.array([l[0] for l in lines]), np.array([l[1] for l in lines])

    def log(self, y):
        return np.minimum(np.sqrt(self.k * y), (self.al + np.multiply.outer(y, self.b)).min(-1))

    def cert(self, y):
        """y is an interval; returns an interval whose upper end bounds ln K."""
        f = float(y.b)
        t = int((self.al + f * self.b).argmin())
        if sqrt(self.k * f) <= self.al[t] + f * self.b[t]:
            return iv.sqrt(self.k * y)
        if t not in self.done:
            _, b, xi, A = self.lines[t]
            d, k, A = self.d, self.k, iv.mpf(A)
            x = iv.mpf(xi) if xi else iv.mpf(k) / (d - k)
            assert below(x, iv.mpf(b), A)
            self.done[t] = d * A + (-k * iv.log(x) - iv.log(comb(d, k)) if xi else d * iv.log(1 - iv.mpf(k) / d))
        return self.done[t] + self.lines[t][1] * y


def chord(phi, x, Y, d):
    v = [phi(t) for t in x]
    s = [(v[j + 1] - v[j]) / (x[j + 1] - x[j]) for j in range(9)]
    return d * (v[0] - s[0] * x[0]) + sum((s[j] - s[j - 1]) * Y[j - 1] for j in range(1, 9))


class Bound:
    def __init__(self, i, f, depth=230, levels=500):
        self.i, self.f = i, f
        self.d, self.k, self.NL = d, k, NL = SETS[i][0], SETS[i][1], SETS[i][9]
        u = weight(i) * SCALE / 1024
        self.phi, self.plo, self.x, self.Y = f[0] * u, f[1] * u, [t * u for t in f[2:12]], [t * u for t in f[12:]]
        self.K, v = K(d, k), float(V[d])
        self.hmax = min(int(sqrt(1 / (v * self.x[9])) - 1e-9), 48)
        self.lA = {}
        for h in range(2, self.hmax + 1):
            t = [log(c) + w * k * self.phi / 2 + chord(lambda x: -log(1 - w * v * x) / 2, self.x, self.Y, d)
                 for w, c in pairs(h).items()]
            self.lA[h] = log(2) + (h - 1) * log(h - 1) - h * log(h) + logsumexp(t)
        om = np.linspace(1e-3, 0.999, 4000) / (2 * (self.phi + self.x[9]))
        cum = chord(lambda x: -np.log(1 - 2 * om * (self.phi + x)) / 2, self.x, self.Y, d)
        Q = np.linspace(0.7 * d * self.phi, 12 * d * self.phi, 2000)
        top = Q[((cum - np.outer(Q, om)).min(1) < -depth * log(2)).argmax()]
        self.Q = Q = np.linspace(0.7 * d * self.phi, top, levels)
        t = cum - np.outer(Q, om)
        self.tilt, self.lP = om[t.argmin(1)], np.minimum(0, t.min(1))
        self.E = self.hmax + 4
        self.lS = np.zeros((levels, self.E + 1))
        for e in range(1, self.E + 1):
            p = pairs(e)
            w, c = np.array(list(p)), np.log(np.array(list(p.values()), dtype=float))
            self.lS[:, e] = logsumexp(c + self.K.log(np.outer(Q, w)), axis=1)
        self.S = {}

    def bulk(self, th, M2):
        """Best tilt and ln b for every level."""
        r = self.lS - np.arange(self.E + 1) * log(th)
        m = np.minimum.accumulate(r, axis=1)
        z = np.geomspace(0.02, 400, 220)
        a = np.arange(0, 1500)
        la = np.outer(np.log(z), a) - gammaln(a + 1)
        tail = logsumexp(la[:, self.E:], axis=1)
        t = np.concatenate([la[:, 1:self.E], tail[:, None]], axis=1)
        ls = logsumexp(m[:, None, 1:] + t[None], axis=2)
        lb = -z * M2 / th - 1 + self.NL * np.logaddexp(0, ls) - np.log(z / th)
        return z[lb.argmin(1)] / th, np.minimum(lb.min(1), log(self.NL * th)), r.argmin(1)

    def search(self, M, kappa=float(KAPPA), phi0=PHI0):
        kp = kappa * exp(-self.k * self.plo / 2)
        M2 = (M - phi0) * 4 * self.NL / kp

        def total(lt):
            h = min(self.lA, key=lambda h: self.lA[h] + (1 - h) * lt)
            om, lb, e = self.bulk(exp(lt), M2)
            lb = np.append(np.maximum.accumulate(lb), log(self.NL) + lt)
            inc = lb + np.log(np.maximum(1e-300, -np.expm1(np.append(-np.inf, lb[:-1]) - lb)))
            s = logsumexp(np.append(inc + np.append(0, self.lP), log(self.NL) + self.lA[h] + (1 - h) * lt))
            return s, h, om, lb, e
        g = np.linspace(log(M2) - 4, log(M2) + 0.3, 18)
        j = int(np.argmin([total(t)[0] for t in g]))
        lt = minimize_scalar(lambda t: total(t)[0], bounds=(g[max(j - 1, 0)], g[min(j + 1, 17)]), method='bounded',
                             options={'xatol': 2e-3}).x
        s, h, om, lb, e = total(lt)
        keep, last = [], 0.0
        for n in range(len(self.Q)):
            if last + lb[n + 1] > s - 7:
                keep.append(n)
                last = self.lP[n]
        return -(s + log(kp / (4 * self.NL))) / log(2), exp(lt), h, om, e, keep

    def certify(self, M, kappa=KAPPA, phi0=PHI0):
        """M and kappa are decimal strings. Returns a lower bound on the bits."""
        _, th, h, om, es, keep = self.search(float(M), float(kappa), phi0)
        d, k, NL, f = self.d, self.k, self.NL, self.f
        u = weight(self.i) * 2 * iv.log(2) / 2 ** 38
        phi, plo, x, Y = f[0] * u, f[1] * u, [t * u for t in f[2:12]], [t * u for t in f[12:]]
        v, p, th = iv.mpf(V[d]), iv.mpf(k) / d, iv.mpf(th)
        # cosh x - 1 <= (x^2 / 2) cosh x settles the condition on v near zero
        x0 = 0.99 * acosh(float(v.a) * d / k)
        assert (p * (iv.exp(x0) + iv.exp(-x0)) / 2).b <= v.a and below(p / (1 - p), v / 2, -iv.log(1 - p), x0)
        assert (h * h * v * x[9]).b < 1
        kp = iv.mpf(kappa) * iv.exp(-k * plo / 2)
        M2 = (iv.mpf(M) - phi0) * 4 * NL / kp
        A = sum(c * iv.exp(w * k * phi / 2 + chord(lambda t: -iv.log(1 - w * v * t) / 2, x, Y, d))
                for w, c in pairs(h).items())
        total = NL * 2 * iv.mpf(h - 1) ** (h - 1) / iv.mpf(h) ** h * th ** (1 - h) * A
        cap, b0, P = NL * th, iv.mpf(0), iv.mpf(1)
        for n in keep:
            Q, w, e0 = iv.mpf(self.Q[n]), iv.mpf(om[n]), int(es[n])
            z, psi, term, best, a = w * th, iv.mpf(1), iv.mpf(1), iv.mpf(1), 0
            while a < e0 or a < 2 * float(z.b) + 40:
                a += 1
                term = term * z / a
                if a <= e0:
                    if (n, a) not in self.S:
                        self.S[n, a] = sum(c * iv.exp(self.K.cert(W * Q)) for W, c in pairs(a).items())
                    best = iv.mpf(min(best.b, (self.S[n, a] / th ** a).b))
                psi += term * best
            psi += term * best                 # the terms beyond a shrink by at least one half each
            b = iv.exp(-w * M2 - 1 + NL * iv.log(psi)) / w
            b = iv.mpf(max(b0.b, min(b.b, cap.b)))
            total += P * (b - b0)
            t = iv.mpf(self.tilt[n])
            assert (2 * t * (phi + x[9])).b < 1
            P = iv.exp(-t * Q + chord(lambda y: -iv.log(1 - 2 * t * (phi + y)) / 2, x, Y, d))
            P, b0 = iv.mpf(min(P.b, iv.mpf(1))), b
        total += P * (cap - b0)
        bits = -iv.log(iv.mpf(total.b) * kp / (4 * NL)) / iv.log(2)
        return float(bits.a), float(th.a), h, len(keep)


def proposal(i):
    """Bits of C_g M_0^-g (avg N^(g+1))^n at the best g, in double precision."""
    d, k, l1, lk, l2, q, w1, w2, J, NL, M, M0 = SETS[i]
    x = np.arange(q)
    x = np.where(x > q // 2, x - q, x)
    D = np.exp(-SCALE * w2 * x.astype(float) ** 2 / 2)
    N = np.zeros(q)
    for j in range(J):
        N += np.roll(D, (2 * j * q + J) // (2 * J))
    ln = np.log(N * q / J / D.sum())
    f = lambda g: g * log(g) - (g + 1) * log(g + 1) - g * log(M0 / 256) + l2 * d * (logsumexp((g + 1) * ln) - log(q))
    return -minimize_scalar(f, bounds=(1, 5000), method='bounded').fun / log(2)


def row(i):
    r = Bound(i, filters()[i]).certify('%.1f' % SETS[i][10])
    return '%d  %.1f  %.2f  %.0f %d %d' % (i, int(proposal(i) * 10) / 10, int(r[0] * 100) / 100, *r[1:])


if __name__ == '__main__':
    print('set; bits of the proposal term; bits of the overflow bound (kappa 1.07, phi_0 2^-14); Theta, h and the number of levels')
    with Pool(3) as p:
        for r in p.imap(row, [int(a) for a in sys.argv[1:]] or SETS):
            print(r, flush=True)
