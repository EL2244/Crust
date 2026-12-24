"""A rule outside (E) of proofs/lower-bounds/reject-kept.md. The signer tracks r, the density of its vector over that of a fresh one, divides the chance of a yes by r, and lets a keep fall short.
It holds a reserve for the keep: where r lies under the target of the yes plus 0.7 of the target of the keep, it divides by this sum.
The nodes (rate, loss, multiple) are those of a coarse search at 17 of 17, the reference widths and a share of 0.062 for each counted signer.
Ideal: a flat spectrum, orthogonal shifts of different challenges and real multiples. The grid on r spreads each mass to two nodes, so errors, caps and lacks err high."""
from math import exp, log, pi, sqrt

import numpy as np

H, DX, SHARE = .002, .02, .062
RG, XI = np.arange(0, 1.2001, H), np.arange(-11.5, 11.5001, DX); PX = np.exp(-XI*XI/2)/sqrt(2*pi)*DX; NR = len(RG)
NODES = [(.06454, .001700, .0701), (.1704, .01085, .2297), (.2427, .02435, .3808), (.3511, .0656, .7299), (.4079, .1072, 1.032), (.4440, .1473, 1.327), (.4698, .1855, 1.600)]
def spread(vals, w):
    """The masses w at the values vals, on the grid of r, row by row."""
    p = np.clip(vals/H, 0, NR - 1 - 1e-9); i = p.astype(int); t = p - i; rows = np.arange(len(vals))[:, None]*NR
    return (np.bincount((rows + i).ravel(), (w*(1 - t)).ravel(), len(vals)*NR) + np.bincount((rows + i + 1).ravel(), (w*t).ravel(), len(vals)*NR + 1)[:len(vals)*NR]).reshape(-1, NR)
def step(r, x, nu, a, g, f, th):
    A, K = a*np.exp(nu*x - nu*nu/2)[None], g*np.exp(-f*nu*x - f*f*nu*nu/2)[None]; return A, K, A*np.minimum(1, r[:, None]/(A + th*K))
def after(r, nu, a, g, f, th): A, K, y = step(r, XI - f*nu, nu, a, g, f, th); return np.maximum(r[:, None] - y, 0)/K
def err(r, nu, a, g, f, th): A, K, y = step(r, XI, nu, a, g, f, th); return ((np.sqrt(y) - np.sqrt(A))**2*PX).sum(1)
def short(r, nu, a, g, f, th): A, K, y = step(r, XI, nu, a, g, f, th); return ((A - y)*PX).sum(1)
def life(nu, a, g, f, n, th):
    """The errors of a yes, summed over the depths with the weights g^depth, the largest cap on r, and the most that the chance of a yes lacks at any depth. The cap makes the rate of a keep exactly g."""
    V = after(RG, nu, a, g, f, th); K, E, L = spread(V, np.broadcast_to(PX, V.shape)), err(RG, nu, a, g, f, th), short(RG, nu, a, g, f, th); D, atom, mass, total, most, lack = 1., 1., np.zeros(NR), 0, 1., 0
    for k in range(n + 1):
        lack = max(lack, atom*short(np.array([D]), nu, a, g, f, th)[0] + mass @ L)
        total += g**k*(atom*err(np.array([D]), nu, a, g, f, th)[0] + mass @ E); v, q = after(np.array([D]), nu, a, g, f, th)[0], mass @ K; lo, hi = .9, 1.19
        for _ in range(40): m = (lo + hi)/2; lo, hi = (m, hi) if atom*(np.minimum(v, m) @ PX) + q @ np.minimum(RG, m) < 1 else (lo, m)
        low = v < hi; new = q + (atom*spread(v[low][None], PX[low][None])[0] if low.any() else 0); top = RG >= hi
        atom, mass, D, most = atom*PX[~low].sum() + new[top].sum(), np.where(top, 0, new), hi, max(most, hi)
    return total, most, lack
def depth(a, d):
    """A piece is dropped after n keeps in a row: n, the rate of a keep, the mean steps from a fresh state, and the losses for each step."""
    n, g = int(min(300, max(10, 6/a))), 1 - a - d; S = (1 - g**(n + 1))/(1 - g); return n, g, S, (1 - a*S)/S
def order(top):
    """The node of each counted place, with the forward step at the rate top as the last node, and the pieces lost for a pass."""
    a, d = np.array([(a, depth(a, d)[3]) for a, d, _ in NODES] + [(top, 1 - top)]).T; R, out = 0, []
    for _ in range(16): j = int(((R + d)/a).argmin()); R = (R + d[j])/a[j]; out.append(j)
    return out, a, R
def moved(a, d, lack, slack):
    """How far the chances of a yes, a keep and a loss move. An error of the cap scales the vector that the next step meets, and again the keep of that step."""
    g = 1 - a - d; return lack + a*slack, 2*g*slack, lack + (a + 2*g)*slack
def past(rk, slack=0, th=.7):
    """For the second half of (F), for squared shifts up to 1.3 means and a cap that errs by slack: the largest change of the chance of an outcome over this chance, on all nodes; the largest cap; the mean steps of each signer for a pass,
    the outside one first; how far 50 times these steps move two densities apart, at the worst signer; and D - 1 at 1.14 means if the lack of each yes stays with the piece.
    Among n steps the losses number at most twice their mean plus 140, but for a chance of e^-52, by Bernstein's inequality."""
    one, two = (x/SHARE for x in rk.shift(124000, 24500)[:2]); full, wide = rk.lengths(one, two), sqrt(SHARE/(1 - 16*SHARE)); top, own = rk.top_rate("forward", full, 64), rk.level(full*wide, 64); at = lambda x: sqrt(x*(one + two)); rows = []
    for a, d, f in NODES:
        n, g, _, lost = depth(a, d); x = [life(at(m), a, g, f, n, th) for m in (.8, 1, 1.14, 1.3)]; y, k, l = moved(a, d, max(z[2] for z in x), slack)
        rows.append((max(y/a, k/g), l/d, lost, max(z[1] for z in x), x[2][1] - 1 + 2*slack, x[2][2]/a))
    rows += [(rk.changed(at(1)*w, a, 0, 1), 0, 0, 1, 0, rk.lack(at(1.14)*w, a, 0, 1)*(w == 1)) for w, a in ((1, top), (wide, own))]      # plain cuts: each step is charged its largest change
    path, a, _ = order(top); many = [1/np.prod(a[path])/own] + [1/np.prod(a[path[i:]]) for i in range(16)]; steps = [(rows[j], 50*m) for j, m in zip([-1] + path, many)]
    return max(max(r[:2]) for r in rows), max(r[3] for r in rows), many, max((1 + rk.span(r[0], n))*(1 + rk.span(r[1], 2*n*r[2] + 140)) - 1 for r, n in steps), max(r[4] + rk.span(r[5], n) for r, n in steps)
def check(rk, th=.7, slack=0):
    """The largest error of a released piece over 2^-64, the largest D - 1 at 1.14 means, kB of opened pieces and challenges. th is the reserve. The later places move forward only, and count too.
    With a cap that errs by slack all outcomes read the key part, and a step adds their squared changes over four times their chances."""
    one, two = (x/SHARE for x in rk.shift(124000, 24500)[:2]); z, w = np.polynomial.hermite_e.hermegauss(7); z = z + .9; w = w/w.sum()*np.exp(-.9*z + .405)
    nus = np.sqrt(one + two + sqrt(2*one*one/rk.N1 + 2*two*two/rk.N2)*z); worst, far = 0, 0
    for a, d, f in NODES:
        n, g, S, lost = depth(a, d)
        more = sum(x*x/(4*p) for x, p in zip(moved(a, d, 0, slack), (a, g, d)))
        worst = max(worst, (sum(x*life(nu, a, g, f, n, th)[0] for nu, x in zip(nus, w))/S + more)*(a + lost)/(a*lost)*2.0**64); far = max(far, life(sqrt(1.14*(one + two)), a, g, f, n, th)[1] - 1)
    full = rk.lengths(one, two); top = rk.top_rate("forward", full, 64)
    worst, far = max(worst, rk.error(full, top, 0, 1)[0]/(1 - top)*2.0**64), max(far, rk.CAP[64]*rk.lack(sqrt(1.14*(one + two)), top, 0, 1)); path, a, R = order(top)
    return worst, far, (R + 16)*rk.BYTES/17e3, 1/rk.level(full*sqrt(SHARE/(1 - 16*SHARE)), 64)/np.prod(a[path])
