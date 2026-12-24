"""The models of two counts with levers and of tests on tables, read with a credit in place of their counts."""
from math import comb, log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
def levers(form, T, N, ratio, **more):
    """2^44 attempts of each party, with responses at ratio times their honest rate. For small sets the price D is rounded down to a whole number, which raises the ratio."""
    if T < N and ratio == 1.25: a, rel = (x := levers(form, T, N, 1.26, **more))[2], x[5]; ratio = a/rel/max(1, int(a/rel/1.25))
    import _rime_levers as RL
    import rime_levers_costs as LC
    old = RL.least_m; RL.least_m = lambda nu, Q, *a, **k: old(nu, ratio*Q, *a, **k)
    try: r = LC.row(form, 3, T, N, 0, **more)
    finally: RL.least_m = old
    return [r[x] for x in ("kB", "down", "attempts", "rounds", "lnM", "rel")]
NS = {}
def tables(T, nd, f, m, sets, cx, rhos, more):
    """Tests on tables with a check on angles, plain and centred, in the model of term_rivals.py, at more times the honest releases of 2^44 attempts."""
    if not NS: src = HERE/"term_rivals.py"; NS.update(__file__=str(src), __name__="part"); exec(src.read_text().split("def jobs():")[0], NS)
    out = []
    for ce in (0, 1):
        r = NS["angles1"](T, nd, f, m, sets, cx, 38, ce, rhos, 1.1)
        for _ in range(4): r = NS["angles1"](T, nd, f, m, sets, cx, 44 + log2(more/r[4]), ce, rhos, max(1, r[3]))
        out.append(r)
    return [out[0][0], out[1][0], out[0][5], out[0][1], out[0][4]]
live = lambda each: tables(25, 0, 12, 1.06/13, 25, .018, (0,), 1.25 if each else 1)      # the all-live signer at 13 of 25
ramp = lambda each: tables(17, 8, 8, .139, 17*comb(25, 17), .02, (0,), 1.25*17/9 if each else 1)      # the ramp at 17 of 25 with eight corrupt
def leak(ups, V, lm, Q, seed=1, sig=1.72):
    """One polynomial of a key part under the clipped test on (1 - ups) c x, on fit challenges. Gives the mean square error of least squares about d = s - (1 - ups) x, V kappa, the mean square of s less the estimate, that of the tested vector, and whether rounding the estimate over ups gives s."""
    import numpy as np
    import _rime_earned as RE
    rng = np.random.default_rng(seed); x = np.round(rng.normal(0, sig, 256)*1024)/1024; s = np.floor(x); tw = np.exp(1j*np.pi*np.arange(256)/256); F = lambda a: np.fft.fft(a*tw); B = lambda a: (np.fft.ifft(a)/tw).real
    pool = F(RE.fit_pool(65, 1, 4.5, 1.0)[0].astype(float)); G, U, n = np.zeros(256), np.zeros(256, complex), 0
    while n < Q:
        c = pool[rng.integers(len(pool), size=8192)]*rng.choice([-1, 1], (8192, 1))*np.exp(-1j*np.pi*(2*np.arange(256) - 1)[None]*rng.integers(256, size=(8192, 1))/256)
        y = np.round(rng.normal(0, V**.5, (8192, 256))); v = B(c*F((1 - ups)*x)); ok = np.log(rng.random(8192)) < -(y*v).sum(1)/V - (v*v).sum(1)/(2*V) - lm
        ok &= np.cumsum(ok) <= Q - n; z = y[ok] + np.round(B(c[ok]*F(s))); G += (abs(c[ok])**2).sum(0); U += (c[ok].conj()*F(z)).sum(0); n += ok.sum()
    d = B(U/G)
    return ((d - s + (1 - ups)*x)**2).mean(), V*(1/G).mean(), ((s - d)**2).mean(), (((1 - ups)*x)**2).mean(), bool(ups) and bool((np.round((d + (1 - ups)/2)/ups) == s).all())
