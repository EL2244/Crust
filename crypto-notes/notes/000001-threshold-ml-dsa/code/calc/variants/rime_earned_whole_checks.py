"""Whole simulated key checks at the counts of Table 8 in specs/rime-earned.md, for the column pass of Table 14.

Run: python3 rime_earned_whole_checks.py [--all [RUN ...]]   (about three minutes)
A key or rest is normal at the variances R1 and R2, so its squared length is a chi-square value apart from its direction. Each drawn direction takes all nc samples of its row, and no tail is extended.
Its largest values give the length up to which it meets all counts, and the chi-square law gives the chance that it fails them and meets the test of norms. The chance to fail that test is an integral.
Directions come from wider laws, on row 5 also with one frequency raised, and are weighed by the ratio of the densities. Row 5 takes a union bound over all rests of all parties, which can only lower
the chance to pass. The value is E of section 4, in floating point and with the scored rows in 16 bits.
Ideal: normal keys, and samples from a fast generator that the keys of a run share, while the errors read the keys as independent. The test on sizes is bounded apart, and samples that run out are left to rime_earned_integers.py.
--all runs the checks (about 14 core-hours) and writes _rime_earned_whole.txt. Each run draws all directions again, weighs the stored lengths, and repeats 32 keys of each row on a part of the samples, and on row 5 on all.
"""
import json
import sys
from multiprocessing import Pool

from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import logsumexp
from scipy.stats import chi2

import _rime_earned_tails as TL
from _rime_earned_bound import *

STORE, checks, EARLY, FINE, UNDER = TL.HERE/"_rime_earned_whole.txt", [], 20000, 24, 10      # the helper counts values in 24ths of a level, from ten levels under the first to 48 over it
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
# a run: rows that share samples, keys of a row, parts of the samples
RUNS = {"a": (("row 1", "row 2"), 64, 250), "b": (("row 5",), 256, 50), "c": (("row 9", "row 10"), 96, 50)}
ROWS = {name: run for run, x in RUNS.items() for name in x[0]}
# the mix: draws of each 32, the tilt as a share of the one that puts the mean at the test of norms, and the share by which the rate at one frequency falls
ONE, MANY = ((32, .8, 0),), ((16, 1, 0), (8, .75, 0), (4, .85, .5), (2, .7, .65), (2, .5, .75))
ROOTS = np.exp(1j*np.pi*np.outer(2*np.arange(128) + 1, np.arange(256))/256)
def forms(o):
    """For each polynomial: its weight in the mean of the value, in units of 2^-24 for a squared norm over the variance, and its weight in the test of norms."""
    l, up = l1(o), (lambda x: 1 if fixed(o) else x/(x - 1))
    return np.repeat([o["b1"]*o["x1"], o["bw"]*o["x2"], heavy(o)*o["x2"]], [l, 1, l])*terms_of(o)/2**36, np.repeat([o["a1"]*up(o["x1"]), o["a2"]*up(o["x2"])], [l, l + 1])
def norms_fail(o):
    a, l = forms(o)[1], l1(o); d = 256*(l + 1); return quad(lambda y: chi2.pdf(y, d)*chi2.sf((o["nr"] - a[-1]*y)/a[0], 256*l), d - 12*sqrt(2*d), d + 16*sqrt(2*d), epsabs=0, epsrel=1e-8, limit=400)[0]
def draw(name):
    """The row; the values of its keys at the 128 roots over 16 deviations, at the length that puts the mean value on the first level; their weights and parts of the mix."""
    o, n = TL.table(name), RUNS[ROWS[name]][1]; (w, a), mix, rng = forms(o), ONE if fixed(o) else MANY, np.random.default_rng([o["number"], 0, 0]); v = w/w.max(); edge = brentq(lambda th: 256*(a/(1 - th*v)).sum() - o["nr"], 0, .9)
    part = np.tile(np.repeat(np.arange(len(mix)), [x[0] for x in mix]), n//32); th, ph = (np.array([x[k] for x in mix])[part] for k in (1, 2)); rate = np.repeat((1 - edge*th[:, None]*v)[:, :, None], 128, 2)
    rate[np.arange(n), :, rng.integers(128, size=n)] -= ph[:, None]*v; z = (rng.normal(size=rate.shape) + 1j*rng.normal(size=rate.shape))/np.sqrt(2*rate); z *= np.sqrt(o["lv"]/(2*(abs(z)**2).sum(2) @ w))[:, None, None]
    e = abs(z)**2; s = np.einsum("p,npt->nt", v, e)/e.sum((1, 2))[:, None]; half = 128*len(w)      # a normal law with the rates r gives a direction the density prod r / (sum r e / sum e)^half
    ln = [log(k/32) + 128*np.log(1 - edge*t*v).sum() + np.log(1 - p*v/(1 - edge*t*v)).sum() + logsumexp(-half*np.log(1 - edge*t*s.sum(1)[:, None] - p*s), axis=1) - log(128) for k, t, p in mix]
    return o, z, np.exp(-logsumexp(ln, axis=0)), part
def blocks(o, z, lift=1):
    """The bytes of the blocks for the helper, and the keys."""
    l, unit = l1(o), 2.0**36*o["dl"]/FINE; x = (z @ ROOTS.conj()).real/8*np.sqrt(np.repeat([o["x1"], o["x2"]], [l, l + 1]))[:, None]; step = 2**max(0, ceil(log2(sqrt(o["x2"])/470)))
    P = np.einsum("p,npt->nt", np.repeat([o["b1"]*o["x1"], o["bw"]*o["x2"], o["ba"]*o["x2"]], [l, 1, l])*1.0, abs(z)**2); g = np.zeros((len(z), 129)); g[:, :128] = 2*P @ ROOTS[:, :128].real*np.append(1, np.full(127, 2))/unit
    g[:, 0] = terms_of(o)*g[:, 0] - FINE*(o["lv"]/o["dl"] - UNDER); g[:, 128] = lift*(o["bb"] - o["ba"])*step*step/unit; y = np.floor(x[:, l + 1:]/step + .5)
    return b"".join(g[b].T.astype("<f4").tobytes() + y[b].transpose(1, 2, 0).astype("<i2").tobytes() for b in (np.arange(-(-len(z)//32)*32) % len(z)).reshape(-1, 32)), x
def calls(run, keys=None, samples=None):
    """The calls of the helper for a run, or for the first keys of each row on the first samples of each part."""
    names, n, parts = RUNS[run]; path = "%s/%s" % (TL.WORK.name, run); got = [draw(x) for x in names]; o = got[0][0]; open(path, "wb").write(b"".join(blocks(x[0], x[1][:keys])[0] for x in got))
    return [[TL.built("_rime_earned_whole"), o["format"], o["m"], o["peak"], o["squares"], len(names)*(keys or n)//32, samples or o["nc"]//parts, 1000*o["number"], p, path] for p in range(parts)]
def lengths(o, h):
    """For each key the largest factor on its squared length at which it meets all counts, and the level that binds."""
    up = np.cumsum(h[:, ::-1], 1)[:, ::-1]; up = np.append(up, np.zeros((len(h), 1)), 1); out = []; assert not h[:, -1].any()
    for z, c in enumerate(o["counts"]):
        i = (up > c).sum(1) - 1; k = np.arange(len(h)); at = i + 1 - (c + .5 - up[k, i + 1])/h[k, i]; assert i.min() > 0      # the value that has c others over it
        out.append((o["lv"] + z*o["dl"])/(o["lv"] + (at/FINE - UNDER)*o["dl"]))
    return np.min(out, 0), np.argmin(out, 0)
coarse = lambda h: [int(v) for v in np.cumsum(h.sum(0)[::-1])[::-1][(UNDER - 4)*FINE::2*FINE][:12]]
tied = lambda o: [o[k] for k in "b1 bw ba bb m peak squares x1 x2 a1 a2 nr nc lv dl counts".split()]      # what the stored lengths read
def finish(run, h):
    """The lines of a run from the counts of all its samples."""
    names, n, _ = RUNS[run]; early = TL.spread(calls(run, 32, EARLY)[:1])[0]; out = {}
    for r, name in enumerate(names): s, z = lengths(TL.table(name), h[r*n:(r + 1)*n]); out[name] = dict(row=tied(TL.table(name)), early=coarse(early[32*r:32*r + 32]), length=[round(1e5*(v - 1)) for v in s], level=[int(v) for v in z])
    return out
def stored(): return {l.split(":")[0]: json.loads(l.split(":", 1)[1]) for l in STORE.read_text().splitlines()[1:]}
def write(new):
    out = dict(stored() if STORE.exists() else {}, **new); STORE.write_text("python3 rime_earned_whole_checks.py --all\n" + "".join("%s: %s\n" % (k, json.dumps(out[k], separators=(",", ":"))) for k in ROWS if k in out))
def weigh(name, shorter=0.0):
    """Keys; the chances to fail the test of norms (by the integral and by the weights) and the counts alone, with errors; the shares of the last by part of the mix and by the level that binds, and the largest of one key."""
    (o, z, w, part), s = draw(name), stored()[name]; n = 2*(abs(z)**2).sum(2)
    past = lambda f: chi2.sf(f*n.sum(1), 256*n.shape[1]); N = past(o["nr"]/(n @ forms(o)[1])); L = w*np.maximum(0, past(1 + np.array(s["length"])/1e5 - shorter) - N); est = lambda v: (v.mean(), v.std()/sqrt(len(v) - 1))
    return len(w), norms_fail(o), est(w*N), est(L), np.bincount(part, L)/L.sum(), np.bincount(s["level"], L, len(o["counts"]))/L.sum(), L.max()/L.sum()
def direct(name, samples=4000):
    """Four keys by the lines of the specification, with products over the integers, beside the helper on other samples: the largest gap in standard errors at ten levels, and the same with the second term of the helper higher by 5%."""
    o, z, _, _ = draw(name); z = z[:4]; x = blocks(o, z)[1]; rng, l, t, hits, n = np.random.default_rng(3), l1(o), terms_of(o), np.zeros((4, 10)), 0; X, path, gaps = np.rint(x), TL.WORK.name + "/direct%d" % o["number"], []
    while n < samples:
        c = np.zeros(256); c[1 + rng.choice(255, t, replace=False)] = rng.choice([-1, 1], t); p = abs(ROOTS @ c)**2
        if ((p - t)**2).mean()/2 >= o["squares"] + .5 or p.max() > (o["peak"] - 1)/256: continue
        n += 1; C = np.lib.stride_tricks.sliding_window_view(np.append(-c, c)[1:], 256)[::-1]; I = np.argsort(rng.random((l, 256)), 1)[None, :, :o["m"]]; Wd = X @ C; sq = (Wd*Wd).sum(2)
        E = o["b1"]*sq[:, :l].sum(1) + o["bw"]*sq[:, l] + o["ba"]*sq[:, l + 1:].sum(1) + (o["bb"] - o["ba"])*(np.take_along_axis(Wd[:, l + 1:], I, 2)**2).sum((1, 2)); hits += E[:, None] > 2**36*(o["lv"] + o["dl"]*np.arange(-3, 7))
    for lift in (1, 1.05):
        open(path, "wb").write(blocks(o, z, lift)[0]); h = TL.spread([[TL.built("_rime_earned_whole"), o["format"], o["m"], o["peak"], o["squares"], 1, 40000, 7, 0, path]])[0][:4]; h = np.cumsum(h[:, ::-1], 1)[:, ::-1][:, (UNDER - 3)*FINE:(UNDER + 7)*FINE:FINE]/40000
        gaps.append((abs(hits/samples - h)/np.sqrt(h*(1 - h)*(1/samples + 1/40000))).max())
    return gaps
def again(run, low=9):
    """For the first 32 keys of each row: whether 20,000 samples give the stored counts; then, on 2,000,000 samples and the lowest levels, the largest gap to the stored lengths of the keys that these levels bind,
    in parts of 10^5, at the counts of the table and at nine tenths of them."""
    names, s = RUNS[run][0], stored(); h = TL.spread(calls(run, 32, EARLY)[:1])[0]; more = sum(TL.spread(calls(run, 32, 500000)[:4])); gaps = []
    for r, x in enumerate(names):
        o = TL.table(x); binds = np.array(s[x]["level"][:32]) < low; at = lambda f: 1e5*(lengths(dict(o, counts=[int(f*c*2e6/o["nc"]) for c in o["counts"][:low]]), more[32*r:32*r + 32])[0] - 1)
        gaps.append([abs(at(f) - s[x]["length"][:32])[binds].max() for f in (1, .9)])
    return all(np.allclose(coarse(h[32*r:32*r + 32]), s[x]["early"], rtol=1e-4, atol=2) for r, x in enumerate(names)), *np.max(gaps, 0)[:1], *np.min(gaps, 0)[1:]
if __name__ == "__main__":
    if "--all" in sys.argv:
        for run in sys.argv[2:] or RUNS: write(finish(run, sum(TL.spread(calls(run)))))
        sys.exit(0)
    model = {"row %d" % m["number"]: m["passing"] for m in json.loads((TL.HERE/"_rime_earned_integers.json").read_text())["models"]}; TL.built("_rime_earned_whole")
    with Pool(4) as p: R, D, low = dict(zip(ROWS, p.map(weigh, ROWS, 1))), p.map(direct, ("row 1", "row 5", "row 9"), 1), p.starmap(weigh, [(n, .01) for n in ROWS], 1)
    A = [again(run) for run in RUNS]
    print("row | rests | samples | keys | times the rests: chance to fail the test of norms; the counts alone, error | pass; error | table | largest share of one key"); P = {}
    for name, (n, pn, _, (pl, se), _, _, top) in R.items():
        o = TL.table(name); m = TL.rests(o); P[name] = 1 - m*(pn + pl), m*se; print("  %s | %d | %.0e | %d | %.4f; %.4f, %.4f | %.3f; %.3f | %.2f | %.2f" % (name, m, o["nc"], n, m*pn, m*pl, m*se, *P[name], model[name], top))
    print("shares of the chance to fail the counts alone, in percent: by the level that binds | by part of the mix")
    for name, r in R.items(): print("  %s: %s | %s" % (name, *(" ".join("%.0f" % (100*x) for x in r[k]) for k in (5, 4))))
    sizes = max(TL.rests(o)*256*(l1(o)*chi2.sf(4**o["nb1"]/o["x1"], 1) + (l1(o) + 1)*chi2.sf(4**o["nb2"]/o["x2"], 1)) for o in map(TL.table, ROWS)); print("the test on sizes fails with chance at most %.1e" % (ceil(sizes*1e6)/1e6))
    low = {n: 1 - TL.rests(TL.table(n))*(r[1] + r[3][0]) for n, r in zip(ROWS, low)}
    check("no share of the table lies over the simulated one by more than two errors; control seen to fail: if the squared lengths that meet the counts were less by 1%%, the shares would be %s" % ", ".join("%.2f" % v for v in low.values()), all(low[n] + 2*P[n][1] < model[n] < P[n][0] + 2*P[n][1] for n in ROWS))
    check("the weights give the integral for the test of norms within three errors; control seen to fail: the integral at a bound higher by 1%", all(abs(r[1] - r[2][0]) < 3*r[2][1] < abs(norms_fail(dict(TL.table(n), nr=TL.table(n)["nr"]*1.01)) - r[2][0]) for n, r in R.items()))
    check("the helper meets the lines of the specification on rows 1, 5 and 9 within %.1f errors; control seen to fail: %.0f errors or more with its second term higher by 5%%" % (max(v[0] for v in D), min(v[1] for v in D)), max(v[0] for v in D) < 4 and min(v[1] for v in D) > 8)
    check("the stored lengths read the rows of the tables; control seen to fail: a last count of 1", all(stored()[n]["row"] == tied(o) != tied(dict(o, counts=o["counts"][:-1] + [1])) for n in ROWS for o in [TL.table(n)]))
    check("32 keys of each row give the stored counts after 20,000 samples, and where one of the nine lowest levels binds, the stored lengths within %.0f parts in 10^5 after 2,000,000; control seen to fail: %.0f parts or more at nine tenths of the counts"
          % (max(x[1] for x in A) + .5, min(x[2] for x in A) - .5), all(x[0] and x[1] < 30 and x[2] > 100 for x in A))
    o = TL.table("row 5"); h = TL.spread(calls("b", 32)); off = lambda x, f: abs(1e5*(lengths(dict(o, counts=[c//f for c in o["counts"]]), x)[0] - 1) - stored()["row 5"]["length"][:32]).max()
    check("32 keys of row 5 give the stored lengths on all samples; control seen to fail: half of the samples at half of the counts", off(sum(h), 1) < 2 < 100 < off(sum(h[:25]), 2))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
