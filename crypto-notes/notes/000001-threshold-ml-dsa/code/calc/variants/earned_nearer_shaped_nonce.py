"""What a shaped nonce saves in Rime with earned responses at 17 of 25, on ML-DSA-87's verifier and the widths (0.7, 0.45).

Run: python3 earned_nearer_shaped_nonce.py   (about five minutes on two cores)
Rows under a check pay 0.025 bit for the keys that (E3) refuses. Each row keeps the shape that the search finds with a plain nonce, and is priced again under the bound for shaped nonces. Then true costs on drawn rests, sets and challenges are set beside the bound.
"""
import sys
from math import comb, exp, log, log2, sqrt
from multiprocessing import Pool

import numpy as np

import _earned_nearer as NR
import _earned_sets_check as SC
import _earned_shaped_nonce as SH
import _group_keys as GK
import _rime_earned as RE

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
NONE, SAMPLE = dict(check="none", filters=RE.FILTERS[3:4], admit=(.96,), fine=180), dict(check="sample", filters=RE.FILTERS[3:4], admit=(.987,), fine=210)
ROWS = [("no check", 2.737, 0, 2.0, 118000, 22000), ("no check", 2.737, 0, 16.8, 124000, 22000), ("no check", 2.4, 0, 2.0, 121000, 22000), ("no check", 2.4, 0, 16.8, 121000, 22000)]
ROWS += [("sample", m0, n, L, 118000, 21000) for m0 in (2.737, 2.4) for n in (10**6, 10**7) for L in (2.0, 16.8)]
def bounds(r):
    """F / 256 h^2 and the top value over h: levels that a rest passes but for 2^-155 with no check, with the roundings of the copies, and for 2^-31 under a check."""
    f, top = SH.square_tail(r["w1"], (r["sa"]/r["sb"])**2, (r["sa"]/r["sr"])**2, r["m"], (2.0**(-155 if r["check"] == "none" else -31),))[0]
    if r["check"] != "none": return f, top
    k = GK.Key(17, 25, 5 if r["m0"] > 2.5 else 9); w = k.weights(17); e = float(sum(c*w[p]**2 for p, c, _ in k.terms(17)[1]))*1.5/1024/(k.variance(17)*.45**2)
    return (f**.25 + (50*4*e*e)**.25)**4, (sqrt(top) + sqrt(50*e))**2
def one(j):
    how, m0, n, L, s1, sb = j; k = dict(NONE if how == "no check" else dict(SAMPLE, n=n), m0=m0, wide=320, only=(s1, 42000, sb, 65000, 41)); at = lambda c: NR.price(87, 17, 25, 44, (((.7, .45), L - .025*bool(c and n)),), 222.1, cost=c, **k)
    r = at(None); f, top = bounds(r); s, x = min(((s0, at(SH.shaped(s0, f, top, n=6))) for s0 in np.array((16, 20, 24, 28) if n == 0 else (26, 30, 34, 38))*r["nu"]/59), key=lambda y: y[1]["kB"])
    h = x["nu"]**2/59; b2 = s*x["nu"]/h; SH.NU[0] = x["nu"]; nus = x["nu"]*np.sqrt(RE.tails(*x["at"])[0]); SH.shaped(s, f, top, n=6)(nus, x["lm"], x["a"], 1); e1 = RE.smooth(x)[0]
    lat = max(SH.lattice(v, kk, b2, f*256*h*h, top*h, e1) for v, kk in zip(*SH.LAST))
    fine = max(SH.one(v, x["lm"], 59, b2, f*256*h*h, top*h, SH.ORDERS[-4:], 30, False)[0]/SH.one(v, x["lm"], 59, b2, f*256*h*h, top*h, SH.ORDERS[-4:], 6, False)[0] for v in nus[::8])
    return r, x, f, top, b2, lat, min(SH.LAST[1]), max(SH.LAST[1]), fine
def margin(x, f, top, b2):
    """The bits that a shaped row loses more, at its M and D, if its levels rise by the margin of the check."""
    SH.NU[0], Qa = x["nu"], 9*2.0**44; cost = SH.shaped(b2*x["nu"]/59, f, top, n=6)
    lost = lambda d: NR.nats(x["nu"], x["lm"], Qa/x["D"], Qa*4*x["pick"][1]/x["pick"][0], {h: RE.tails(*x["at"][:2], round(x["at"][2] + d, 4), *x["at"][3:]) for h in (1, 2, 9)}, 222.1, RE.ORD, cost)[0]
    return lost(SC.LIFT) - lost(0)
def truth(r, b2, lm, f, top, count=24):
    """The mean of theta^+ on drawn rests, sets and fit challenges, by the exact transform, beside the bound at the same shift with the rest's own F, and the plain test. A rest is scaled so that its shift is 1.15 means."""
    rng, C, out = np.random.default_rng(2), RE.fit_pool(87, *r["filt"])[0], []; var = np.array([r["s1"]]*7 + [r["sr"]] + [r["sa"]]*7, float)**2/17; mu = r["m"]/256
    rot = lambda x: np.stack([np.concatenate([-x[256 - a:], x[:256 - a]]) for a in range(256)], 1); tw = np.exp(1j*np.pi*np.arange(256)/256)
    for i in range(count):
        x = rng.normal(size=(15, 256))*np.array([.7]*7 + [.45]*8)[:, None]*sqrt(r["m0"]); W = np.repeat(1/var[:, None], 256, 1)
        for a in range(8, 15): W[a, rng.choice(256, r["m"], replace=False)] = 17/r["sb"]**2
        H = sum(rot(x[a]).T @ (W[a][:, None]*rot(x[a])) for a in range(15)); c = C[i].astype(float); t = 1.15*r["nu"]**2/(c @ H @ c); H, x = H*t, x*sqrt(t); h, V = np.linalg.eigh(H); c2 = (V.T @ c)**2
        P = abs(np.fft.fft(x*tw))**2; HA = (P/var[:, None]).sum(0); HB = HA + (17/r["sb"]**2 - 1/var[-1])*P[8:].sum(0); F = ((1 - mu)*HA**2 + mu*HB**2).sum(); nu = sqrt(c @ H @ c)
        def K(s): g = b2*h; w = g*(1 - g - s*g*g/(1 + g)); return (s/2*np.log1p(g) - np.log(1 + s*w)/2 + c2*h*s*(s + 1)*(1 - w)/(2*(1 + s*w))).sum() - s*lm
        b = SH.one(nu, lm, 59, b2, F, HB.max(), np.array([1024.]), 6, False); u = (np.arange(4000) + .5)*b[-1]/500
        out.append((sum((np.exp(K(b[-1] + 1j*v))/(b[-1] + 1j*v)**2).real for v in u)*(u[1] - u[0])/np.pi, b[0], NR.parts(np.array([nu]), lm, 1024, 0)[0][0], (h*h).sum()/F, h.max()/HB.max(), SH.one(nu, lm, 59, b2, f*256*(r["nu"]**2/59)**2, top*r["nu"]**2/59, np.array([1024.]), 6, False)[0]))
    return np.array(out)
if __name__ == "__main__":
    x, y = SH.one(.04, .25, 59, 0., 0., 0., np.array([1024.]), 0, True), NR.parts(np.array([.04]), .25, 1024, 0); check("control: with no widening the transform returns the closed forms within 0.1%", abs(x[0]/y[0][0] - 1) < 1e-3 and abs(x[1]/y[1][0] - 1) < 1e-3)
    with Pool(2) as p: got = p.map(one, ROWS, 1)
    print("check; m_0; samples; bits lost | plain: kB sent; M | shaped: kB sent; received; M; K; D; attempts; k of g; a; R | saving | beta^2; F / 256 h^2; top / h; h | k from, to; log2 eps_c | bits of the flip")
    for j, (r, x, f, top, b2, lat, k0, k1, _) in zip(ROWS, got):
        print("  %s; %.3f; %.0e; %.1f | %.0f; %.3f | %.0f; %.0f; %.3f; %d; %d; %.0f; %d of %d; %d; %d | %.0f%% | %.0f; %.2f; %.1f; %.3e | %.0f, %.0f; %.0f | %.1f" % (*j[:4], r["kB"], exp(r["lm"]), x["kB"], x["down"], exp(x["lm"]), x["K"], x["D"], x["attempts"], *x["pick"], x["a"], x["R"], 100*(1 - x["kB"]/r["kB"]), b2, f, top, x["nu"]**2/59, k0, k1, lat, RE.RL.flip(x["lm"], x["pick"])))
    check("control: the first row returns 511 kB with a plain nonce (%.1f)" % got[0][0]["kB"], abs(got[0][0]["kB"] - 511) < 1.5)
    check("each row has beta^2 >= 16 and eps_c under 2^-60", all(g[4] > 15.99 and g[5] < -60 for g in got))
    check("beta^2 times the top is under 1/20, a draw is kept with chance over 0.16, and a finer envelope adds under 0.1%", all(g[4]*g[3]*g[1]["nu"]**2/59 < .05 and 1/g[1]["draws"] > .16 and g[8] < 1.001 for g in got))
    r, x, f, top, b2 = got[6][:5]; t = truth(x, b2, x["lm"], f, top); print("log2 of the clipped mass on 24 drawn triples at 1.15 means: true %.1f to %.1f, bound %.1f to %.1f at the rest's values and %.1f at the row's, plain test at this M %.1f; tr H^2 / F %.2f to %.2f; largest value over the top %.2f to %.2f" % (*np.log2([t[:, 0].min(), t[:, 0].max(), t[:, 1].min(), t[:, 1].max(), t[:, 5].mean(), t[:, 2].mean()]), t[:, 3].min(), t[:, 3].max(), t[:, 4].min(), t[:, 4].max()))
    y = np.log2(t.mean(0)); print("in the mean over the triples: true %.1f, bound %.1f at the rest's values; the row's bound gives away %.2f of the bits between the plain test and the true mass" % (y[0], y[1], (y[5] - y[0])/(y[2] - y[0])))
    check("the bound lies over the true mass, tr H^2 under F and H under its top on each triple", (t[:, 0] < t[:, 1]).all() and t[:, 3:5].max() <= 1)
    lv = {h: RE.tails(*x["at"]) for h in (1, 2, 9)}; Qa = 9*2.0**44; bad = SH.plain(x["nu"], x["lm"], Qa/x["D"], Qa*4*x["pick"][1]/x["pick"][0], lv, 222.1, RE.ORD)[0]
    check("control seen to fail: a plain nonce at the shaped row's M loses %.1f bits in place of 2" % bad, bad > 3)
    refused = 25*comb(24, 16)*2*2.0**-31; print("under a check (E3) refuses at most %.3f of the keys, by a union over all rests and both bounds, or %.3f bit" % (refused, -log2(1 - refused)))
    print("bits that the margin of the check on all sets (%.3f of the mean square) adds on the shaped rows with a check and m_0 = 2.737:" % SC.LIFT, "; ".join("%.0e samples, %.1f bits lost: %.2f" % (*j[2:4], margin(*g[1:5])) for j, g in zip(ROWS[4:8], got[4:8])))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
