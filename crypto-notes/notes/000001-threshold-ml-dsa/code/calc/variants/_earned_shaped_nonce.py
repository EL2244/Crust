"""The cost of a flag and a release under a shaped nonce, by the inversion bound of proofs/rime-earned-nearer.md, as a hook for _earned_nearer.py.
Units: h = nu^2 / tau is the mean weight along the challenge, b2 the variance of the multiplier, F the bound on tr H^2 and top the bound on the largest value of H."""
from math import pi

import numpy as np
from numba import njit

import _earned_nearer as NR

RHO, UMAX, D0, DK = .55, 4.5, 2.0**-57, 2.0**-39      # the blur and the cut of the integral, in units of 1/k and k
@njit
def re_b(h, b2, s):
    g = b2*h; w = g*(1 - g - 2*s*g*g/(1 + g)); return (h*s*(s + 1)*(1 - w)/(2*(1 + s*w))).real
@njit
def envelope(h, b2, s, top, n):
    """The least concave function over Re B on [0, top] that does not fall, at h, on a grid of n points on each side."""
    best = re_b(h, b2, s)
    for i in range(n):
        lo = h*i/n; bl = re_b(lo, b2, s); best = max(best, bl)
        for j in range(1, n + 1):
            hi = h + (top - h)*(j/n)**2
            if hi > h: best = max(best, ((hi - h)*bl + (h - lo)*re_b(hi, b2, s))/(hi - lo))
    return best
@njit
def rest_part(y, k, sb):
    """The bound on the part of the transform that reads no challenge, for y = k beta^2 sqrt(F / 256)."""
    return 128*(y - np.log1p(y)) + 256*y*y*(.5/k + sb)
@njit
def one(nu, lm, tau, b2, F, top, orders, n, exact):
    """The bounds on the means of theta^+ and of exp(-a theta) - 1 + a theta over theta > 0, for each order a."""
    h = nu*nu/tau; top = max(top, h); sb = b2*top; out = np.zeros(len(orders) + 2); lo, hi = 2.0, min(9/nu, .2/(sb*sb) if sb > 0 else 1e9)
    f = lambda k: rest_part(k*b2*np.sqrt(F/256), k, sb) + tau*re_b(h, b2, k + 0j) - k*lm - 2*np.log(k)
    for _ in range(60):
        a, b = lo + .382*(hi - lo), lo + .618*(hi - lo)
        if f(a) < f(b): hi = b
        else: lo = a
    k = (lo + hi)/2; base = rest_part(k*b2*np.sqrt(F/256), k, sb) - k*lm; peak = tau*envelope(h, b2, k + 0j, top, n); m = 450; du = UMAX*k/m; r2 = 0.0 if exact else (RHO/k)**2
    for i in range(8*m if exact else 2*m):      # upper sums: each factor falls in u, but for the envelope, which is read at both ends
        u = i*du; s = k + 1j*u
        e = peak if i >= m and not exact else tau*max(envelope(h, b2, s, top, n), envelope(h, b2, s + 1j*du, top, n)) if n else tau*re_b(h, b2, s + .5j*du)
        if not n: u += .5*du; s = k + 1j*u
        wgt = np.exp(base + e + r2*(k*k - u*u)/2)*du/pi/abs(s)**2; out[0] += wgt
        for j in range(len(orders)): out[j + 1] += wgt*orders[j]**2/abs(s + orders[j])
    rest = np.exp(base + peak + r2*k*k*(1 - 4*UMAX*UMAX)/2)/(pi*2*UMAX*k)*(0.0 if exact else 1.0); out[0] += rest
    for j in range(len(orders)): out[j + 1] += rest*orders[j]**2/(2*UMAX*k)
    out[-1] = k; return out
ORDERS = np.array(sorted({a for a, _ in NR.ORD}), float); NU, LAST = [0.0], []; plain = NR.nats
def nats(nu, *a): NU[0] = nu; return plain(nu, *a)
NR.nats = nats
def shaped(s0, f, peak, tau=59, n=0, exact=False):
    """s0: the widening over nu at the mean shift; f: tr H^2 over 256 h^2; peak: the largest value of H over h."""
    memo = {}
    def cost(nus, lm, a, h):
        key = (NU[0], lm, nus[0], nus[-1])
        if key not in memo:
            if len(memo) > 50: memo.clear()
            h0 = NU[0]**2/tau; memo[key] = np.array([one(x, lm, tau, s0*NU[0]/h0, f*256*h0*h0, peak*h0, ORDERS, n, exact) for x in nus])
        t = np.maximum.accumulate(memo[key]); ep = np.minimum(t[:, 0] + 2*np.exp(lm)*D0, .5); LAST[:] = [nus, memo[key][:, -1]]
        return ep + DK, np.minimum(np.exp(np.minimum(2*a*ep, 50))*(t[:, 1 + int(np.searchsorted(ORDERS, a))] + 2*(a*D0*np.exp(lm))**2), -a*np.log1p(-ep))
    return cost
def lattice(nu, k, b2, F, top, e1, tau=59, z1=.14):
    """log2 of eps_c, the error of the step from the coset to the integral, for |u| <= UMAX k. e1 is log2 eps_1."""
    g = np.linspace(0, b2*max(top, nu*nu/tau), 400)[:, None]; s = k + 1j*np.linspace(0, UMAX*k, 200)[None]; w = g*(1 - g - 2*s*g*g/(1 + g)); p = 1 + s*w
    wide, mean, y = (abs(p)**2/p.real - 1).max(), (abs(s)*abs(1 - w)*abs(p)/p.real).max()*nu, (k*b2)**2*F; sb = g.max()
    norm, tr, t = (16*np.sqrt(y) + UMAX**2*(.5 + 2*sb)*y)/2, 16*np.sqrt(y) + UMAX**2*(1 + 2*sb)*y, np.arange(1, 40, .25); g0 = mean + np.sqrt(tr) + np.sqrt(wide)*t
    assert p.real.min() >= 1
    return (norm + np.logaddexp(e1*np.log(2) + z1*g0*g0/(2*(1 - z1)), -t*t/2).min())/np.log(2)
def square_tail(w1, rb, rw, m, chances, top=14.0, lift=1.0):
    """Levels of F / 256 h^2 and of the largest value of H_B / h that a normal rest passes but with these chances. Values are rounded up, and the 128 roots are convolved."""
    from scipy.stats import gamma
    mu, n, cut = m/256, 14000, 3000; wa = (1 - w1)/(7*(1 - mu + mu*rb) + rw); v = np.arange(1, 5201)*.05; pv = gamma.sf(v - .05, 7) - gamma.sf(v, 7)
    x = np.arange(1, 4001)*.05; one_ = lambda a: gamma.sf(x - .05, a) - gamma.sf(x, a); small = np.zeros(4001)      # the first part and row 0, in steps of 0.01
    np.add.at(small, np.minimum(np.ceil((w1/7*x[:, None] + wa*rw*x[None])*100).astype(int), 4000).ravel(), np.outer(one_(7), one_(1)).ravel())
    keep = np.flatnonzero(small > 0); u = keep/100; HA, HB = lift*(u[None] + wa*v[:, None]), lift*(u[None] + wa*rb*v[:, None]); mass = np.outer(pv, small[keep]).ravel()
    p = np.bincount(np.minimum(np.ceil(((1 - mu)*HA**2 + mu*HB**2)/128/top*n).astype(int), n).ravel(), mass, n + 1); over = p[n]; p = p[:n]
    for _ in range(7):
        q = np.convolve(p, p); over = 2*over + q[n:].sum(); p = q[:n]
    sf = np.cumsum(p[::-1])[::-1] + over; order = np.argsort(-HB.ravel()); hb, cum = HB.ravel()[order], 128*np.cumsum(mass[order])
    return [(float(np.argmax(sf < c)*top/n), float(hb[np.searchsorted(cum, c)])) for c in chances]
