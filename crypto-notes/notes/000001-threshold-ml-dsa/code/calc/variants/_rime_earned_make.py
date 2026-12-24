"""Steps that turn a row of a search into the integers of specs/rime-earned.md: widths, normalisers, windows, scores, the bound S0 and admission."""
from functools import lru_cache

from numba import njit
from scipy.optimize import brentq
from scipy.special import ndtr

from _rime_earned_bound import *

LONGEST = 85      # the largest L'': at 86 to 88 Digits would refuse a third of its bytes
def shape(r, fields, **fixed_):
    """Widths, grids, pick, K, D and a first lm from the row r of a search."""
    b = lambda s: round(2**40*r["T"]/s**2); o = dict.fromkeys(fields, 0); t = 48 if r["fm"] == 65 else 59
    o.update(format=r["fm"], t=r["T"], n=r["N"], b1=b(r["s1"]), bw=b(r["sr"]), ba=b(r["sa"]), bb=b(r["sb"]), l=r["grid"][0], ratio=r["grid"][1], fine=min(r["grid"][2], LONGEST), l0=r["grid"][3], m=r["m"], nk=r["pick"][0], ng=r["pick"][1],
             listed=r["G"], k=r["K"], price=r["D"], ceiling=16*r["D"], lm=ceil(r["lm"]*2**16), nc=r["n"], peak=int(r["filt"][1]*t*256), squares=int((r["filt"][2]*t)**2/2), sizes=[], counts=[0])
    o.update(fixed_); return o
def grids(o):
    """Normalisers just over their bounds, and the least windows at which Round lies within 2^-84."""
    VA, VB, V2, dA, dB = widths(o); c = lambda v, d, e: int(two(64)*d/(mp.sqrt(2*mp.pi*v)*(1 + rip(v, d))*(1 + two(-e))))
    o["ca"], o["cw"], o["cb"] = c(VA, dA, 30), c(two(40)/o["bw"], G//o["l0"], 30), c(V2(0), dB, 27); o["ha"] = o["hb"] = o["hw"] = 20
    for h, f in (("ha", lambda x: round_bound(x, 0)), ("hw", lambda x: round_bound(centred(x), 0)), ("hb", lambda x: round_bound(x, 1))): o[h] = next(x for x in range(4, 30) if f(dict(o, **{h: x}))["div"] < two(-84))
def scores(o, J, caps=(200, 300, 400, 550, 700, 900, 1200, 1600, 2000)):
    """The hints that a model expects under the best of J offsets, for each pair of d0 and cap, from the fewest on."""
    T, L, n, m = o["t"], o["l"], 256*scored(o), o["m"]; s0 = sqrt((terms_of(o) + 1)*2**26/12); sa, sb = sqrt(T*2**40/o["ba"]), sqrt(T*2**40/o["bb"])
    x = (np.arange(64*L) + .5)/(64*L)*G - G/L/2; x = (x + G/2) % G - G/2; H = lambda s, u: ndtr((u - G/2)/np.hypot(s, s0)) + ndtr((-u - G/2)/np.hypot(s, s0)); z, w = np.polynomial.hermite_e.hermegauss(41); w = w/w.sum()
    ha, hb = H(sa, x).reshape(L, 64).mean(1), sum(v*H(sb, (x + sqrt(sa*sa - sb*sb)*u + G/2) % G - G/2) for u, v in zip(z, w)).reshape(L, 64).mean(1)
    gain, aim, U, out = np.minimum(np.arange(L), L - np.arange(L)), log(J) - log(4*np.pi*log(J))/2 + .577, np.random.default_rng(1).random((1500, 256)), []
    for d0 in range(3, 17):
        for cap in caps:
            sc = np.minimum(np.maximum(gain - d0, 0)**3, cap).astype(float)
            if (sc == cap).sum() < 1: continue
            t = lambda th: (lambda u: u/u.mean())(np.exp(-th*sc)); p = t(brentq(lambda th: (t(th)*np.log(t(th))).mean()*n - aim, 0, 20/cap, xtol=1e-9))/L
            b = np.searchsorted(np.cumsum(p), U).clip(0, L - 1); b = np.take_along_axis(b, np.argsort(-gain[b], axis=1, kind="stable"), 1); out.append((scored(o)*(hb[b[:, :m]].sum(1) + ha[b[:, m:]].sum(1)).mean(), d0, cap))
    return sorted(out)
def set_s0(o, J):
    """The largest S0 with J p_ok at most 4."""
    sc, n = score(o), 256*scored(o); o["s0"] = int(np.searchsorted(tail_of_scores(o, int(n*np.mean(sc) - 3.2*np.std(sc)*sqrt(n))), 4/J, side="right")) - 1
# ---- admission, in floating point ----
ROOTS = np.exp(1j*np.pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256)
@lru_cache(3)
def fit_values(t, squares, peak, n, seed):
    rng, cs, ps = np.random.default_rng(seed), [], []
    while sum(map(len, ps)) < n:
        c = np.zeros((20000, 256)); np.put_along_axis(c, 1 + np.argsort(rng.random((20000, 255)), axis=1)[:, :t], rng.choice([-1., 1.], (20000, t)), axis=1)
        p = abs(c @ ROOTS.T)**2; ok = (((p - t)**2).mean(1)/2 < squares + .5) & (p.max(1) <= peak/256 - 1/256); cs.append(c[ok]); ps.append(p[ok])
    return np.concatenate(cs)[:n], np.concatenate(ps)[:n]
@lru_cache(2)
def orders(rows, n, seed): return np.argsort(np.random.default_rng(seed).random((n, rows, 256)), axis=2)[:, :, :48].copy()
def pairs(o, n, seed):
    """n values of c' that pass the filters, their squared spectra, and a set of places for each."""
    return *fit_values(terms_of(o), o["squares"], o["peak"], n, seed), np.ascontiguousarray(orders(scored(o), n, seed + 1)[:, :, :o["m"]])
@njit
def products(P, I, chi, w1, wa, w0, dl, a1, a2, l, k, m, C):
    out = np.empty(len(P))
    for n in range(len(P)):
        s, kk, L, bad = 0.0, np.zeros(256), np.empty((m, m)), False
        for t in range(128):
            y1, y0, yw = 1 + a1 - 2*chi*P[n, t]*w1, 1 + a2 - 2*chi*P[n, t]*wa, 1 + a2 - 2*chi*P[n, t]*w0
            if y1 <= 0 or y0 <= 0 or yw <= 0: bad = True; break
            s += l*np.log(y1) + (k - 1)*np.log(y0) + np.log(yw); kk += P[n, t]/y0/128*C[t]
        for row in range(k - 1):
            if bad: break
            for i in range(m):
                for j in range(i + 1):
                    v = (1.0 if i == j else 0.0) - 2*chi*dl*kk[abs(I[n, row, i] - I[n, row, j])]
                    for u in range(j): v -= L[i, u]*L[j, u]
                    if i > j: L[i, j] = v/L[j, j]
                    elif v <= 0: bad = True; L[i, i] = 1.0
                    else: L[i, i] = np.sqrt(v); s += np.log(v)/2
        out[n] = -1e9 if bad else s
    return out
def ln_products(o, n, seed, fit=False):
    """The logarithm of the product that Admit forms, on n pairs. The spectrum rises to the next step of 2^-8, as in Spec, or for a fit by a whole step."""
    _, p, I = pairs(o, n, seed); u = lambda b, x: b*x/2.0**60
    return products(p + 1/256 if fit else (np.floor(256*p) + 1)/256, I, o["chi"]*1.0, u(o["b1"], o["x1"]), u(o["ba"], o["x2"]), u(o["bw"], o["x2"]), u(o["bb"] - o["ba"], o["x2"]), o["a1"]/2**15, o["a2"]/2**15, l1(o), scored(o) + 1, o["m"], RE.RC.COS)
def admission(o, rel, z, share, n):
    """chi, a1, a2, nr, fm and fe for chi nu^2 = rel, a test of norms at z deviations, and a share of n pairs to admit."""
    nu2, k, l = mean_shift(o), scored(o) + 1, l1(o); w1 = terms_of(o)*256*l*o["b1"]*o["x1"]/2**60/nu2; o["chi"] = round(rel/nu2/100)*100; r = o["chi"]*nu2; o["a1"] = o["a2"] = o["nr"] = 0
    if o["nc"]: o["a1"], o["a2"] = round(2**16*r*w1/(256*l)), round(2**16*r*(1 - w1)/(256*k)); o["nr"] = round(256*(l*o["a1"] + k*o["a2"]) + z*sqrt(512*(l*o["a1"]**2 + k*o["a2"]**2)))
    x = np.quantile(ln_products(o, n, 5, True), 1 - share) - .012; o["fe"] = ceil(15 - x/log(2) + 1e-9); o["fm"] = int(2**(x/log(2) + o["fe"])); assert 2**15 <= o["fm"] < 2**16
bound = lambda o: log(o["fm"]) - o["fe"]*log(2)
def admitted(o, n, seed):
    """The number of n fresh pairs that the row admits."""
    return int((ln_products(o, n, seed) >= bound(o)).sum())
def gap(o, n):
    """On the n pairs of 2,000 that lie nearest the bound: the largest distance of Admit's product in integers from the one in floats, and the number of equal verdicts."""
    c, _, I = pairs(o, 2000, 77); y, d, same = ln_products(o, 2000, 77), [], 0
    for i in np.argsort(abs(y - bound(o)))[:n]:
        places, S = [sorted(map(int, row)) for row in I[i]], spec(list(map(int, c[i]))); v, x = admit_product(o, places, S); d.append(abs(y[i] - log(v) - x*log(2))); same += admit(o, places, S) == (y[i] >= bound(o))
    return max(d), same
def compare(made, stored, fields):
    """The fields in which two rows differ."""
    return ["%s %s (table %s)" % (k, made[k], stored[k]) for k in fields if made[k] != stored[k]]
