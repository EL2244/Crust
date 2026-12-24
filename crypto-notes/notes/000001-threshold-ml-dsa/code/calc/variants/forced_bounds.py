"""Figures of section 4 of proofs/rime-forced.md: what no form with local tests and proofs on demand can name, at 17 of 25.

Run: python3 forced_bounds.py   (about three minutes)
The row is row A of Table 1. Rates of combining come from the model of _rime_earned.py, with the errors of cells added.
Two toys attack variants of our own form: eta opens at a refusal, and the coin opens at a refusal. They read covariances only and solve no lattice problem.
Controls: printed figures of other files come back, the estimator on eta fails when the sets are hidden from it, and the regression on coins comes near its formula at a smaller noise.
"""
import json
from math import ceil, comb, exp, hypot, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.stats import binom, norm

import _forced_rime as FR
import _rime_earned as RE

T, N, G2, TAU, TOP = 17, 25, 261888, 59, 524168
ROW = dict(K=78, M=1370/1024, s1=118000, sr=55000, sa=39000, sb=22000, L=62, L2=6, L0=32, m=41, live=json.loads((Path(__file__).resolve().parent/"_forced_rows.json").read_text())["A"]["live"], nu1=.0459, d1=.00855, beta=.197, m0=2.737, rho=(.7, .45))
checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
r = ROW; p = 1/r["M"]; dA = 2*G2/r["L"]; dB = dA/r["L2"]; d0 = 2*G2/r["L0"]; due = r["K"]*r["live"]
V1, VW, VA, VB = [(r[x])**2/T for x in ("s1", "sr", "sa", "sb")]
KEY = sqrt(60*320)
def passes(s1=r["s1"], sr=r["sr"], sa=r["sa"], sb=r["sb"], more=0., key2=0.):
    """The chance that a release fits, for summed widths; more adds hints, key2 adds a variance at all places."""
    e = lambda s, d: hypot(s, sqrt(T/12)*d)
    return RE.fits(87, e(sa, dA), e(sb, dB), e(sr, d0), r["m"], more, round(hypot(KEY*r["rho"][1], sqrt(key2)), -1))*RE.box(87, s1, KEY*r["rho"][0]) - .005
honest = passes()
w = 256/VW + 7*(256 - r["m"])/VA + 7*r["m"]/VB
nu = sqrt(TAU*r["m0"]*(1792*r["rho"][0]**2/V1 + w*r["rho"][1]**2))
check("the row: a release fits with %.3f, mean shift %.4f (prices: 0.744 and 0.0332)" % (honest, nu), abs(honest - .744) < .001 and abs(nu - .0332) < .0001)
# ---- 1. one session for each cheater ----
def lost(f):
    """Mean number of sets that fail before a clean one, if each failure drops one cheater and places are uniform."""
    out, alive = 0, 1
    for i in range(f): alive *= 1 - comb(N - f, T)/comb(N - i, T); out += alive
    return out
print("1. sets lost in the mean beside 1, 3, 8 cheaters at random places:", ", ".join("%.2f" % lost(f) for f in (1, 3, 8)), "; bytes ahead of the message in one session, with fixed fields and five heads: %.0f kB" % ((r["K"]*(224*log2(16*r["L"]) + 32*log2(16*r["L0"]) + 7*r["m"]*log2(251)/8) + 128 + 48 + 192 + 5*FR.SIG)/1e3))
print("   witnesses among the holders: N >= 2f + 1 up to f = %d, N >= 3f + 1 up to f = %d" % ((N - 1)//2, (N - 1)//3))
# ---- 2. a free coin ----
one = next(f for f in range(1, T) if (f + 1)*(1 - p) >= 1); two = next(f for f in range(1, T) if p**f <= .5)
print("2. free coin, refusal %.3f: cheaters that block all attempts, by arcs %d, by two coalitions %d" % (1 - p, one, two))
def slow(K, p, f, bits):
    m = int(log(2.0**-bits*4*f)/log(1 - p))
    return next(n for n in range(1, 10**5) if binom.sf(m, n*K, p**(f - 1)*(1 - p)/(1 - p**f)) >= 1/(4*f))
check("control: 55 and 111 sessions at 60 attempts and sixteen cheaters: %d, %d" % (slow(60, exp(-.278172), 16, 48), slow(60, exp(-.278172), 16, 80)), abs(slow(60, exp(-.278172), 16, 48) - 55) <= 1 and abs(slow(60, exp(-.278172), 16, 80) - 111) <= 1)
print("   on private links no judge of flags names with chance 1/2 under these sessions, at 2^-48 and 2^-80:", "; ".join("f = %d: %d, %d" % (f, slow(r["K"], p, f, 48), slow(r["K"], p, f, 80)) for f in (3, 8, 16)))
# ---- 3. what must stay shut ----
ZETA = np.exp(1j*np.pi*np.arange(256)/256)
fw = lambda x: np.fft.fft(x*ZETA, axis=-1)
bw = lambda X: (np.fft.ifft(X, axis=-1)/ZETA).real
def rest(rng):
    """A rest: a hidden integer vector of the key's widths plus a known real vector."""
    sd = np.repeat(r["rho"], [7, 8])[:, None]; s = np.rint(rng.normal(size=(15, 256))*sd*1.06); k = rng.normal(size=(15, 256))*sd*sqrt(r["m0"] - 1)
    return s, k
def sets(rng, n):
    I = np.zeros((n, 7, 256), bool); np.put_along_axis(I, np.argsort(rng.random((n, 7, 256)), axis=2)[:, :, :r["m"]], True, axis=2); return I
def etas(rng, x, n):
    I = sets(rng, n); eta = np.zeros((n, 256)); X = fw(x)
    for a in range(0, n, 500):
        V = np.concatenate([np.full((min(500, n - a), 7, 256), V1), np.full((min(500, n - a), 1, 256), VW), np.where(I[a:a + 500], VB, VA)], 1)
        eta[a:a + 500] = bw((np.conj(X)*fw(rng.normal(size=V.shape)/np.sqrt(V))).sum(1))
    return eta, I
def top(vec, weight, I, start, row, rounds=6):
    """Power steps on the sum of weight (1_I - m/256) u u^T over all turns u of vec; gives the direction."""
    a, F = I[:, row] - r["m"]/256, fw(vec); v = start/np.linalg.norm(start)
    for _ in range(rounds):
        v = bw((np.conj(F)*fw(weight[:, None]*a*bw(F*fw(v)))).sum(0)); v /= np.linalg.norm(v)
    return v
def wrong(v, s, k):
    """Entries of the hidden vector that rounding misses, at the length that fits the integers best, and the sine of the angle to the rest."""
    x = s + k; t = min(np.linspace(.8, 1.2, 81)*np.linalg.norm(k)*sqrt(r["m0"]/(r["m0"] - 1)), key=lambda t: ((np.rint(t*v - k) - (t*v - k))**2).sum())
    return int((np.rint(t*v - k) != s).sum()), sqrt(max(0, 1 - (v @ x)**2/(x @ x)))
rng = np.random.default_rng(1); s, k = rest(rng); x = s + k; delta, pm = 1/VB - 1/VA, r["m"]/256
gbar, xx = nu*nu/TAU, 256*r["rho"][1]**2*r["m0"]
angle = lambda n: 16*sqrt(256*pm*(1 - pm))*gbar/(r["m"]*(1 - pm)*delta*xx*sqrt(n))
n = 16000; eta, I = etas(rng, x, n)
for count in (1000, 4000, 8000, 16000):
    got = [wrong(top(eta[:count], np.ones(count), I[:count], k[8 + row], row), s[8 + row], k[8 + row]) for row in range(7)]
    print("3. eta opens at %d refusals: wrong entries of 1,792: %d; angle %.3f (formula %.3f)" % (count, sum(g[0] for g in got), np.mean([g[1] for g in got]), angle(count)))
check("16,000 opened eta give the hidden second part on rows 1 to 7, in %.0f sessions" % (n/(due*(1 - p))), sum(g[0] for g in got) == 0)
blind = wrong(top(eta, np.ones(n), sets(rng, n), k[8], 0), s[8], k[8])
check("control: with other sets in place of the true ones %d of 256 entries are wrong" % blind[0], blind[0] > 40)
C = quad(lambda z: (norm.pdf(z)*z)**2/norm.cdf(z), -9, 9)[0]; sy = sqrt(4*nu**3*(r["M"] - 1)/C); kap = TAU/256
coin = lambda n, sy: 16*sy/(2*kap*sqrt(256*pm*(1 - pm))*delta*xx*sqrt(n))
pool = RE.fit_pool(87, 1, 4.0, .95)[0].astype(float); n = 40000
c = np.array([np.roll(pool[i % len(pool)], j)*np.where(np.arange(256) < j, -1, 1) for i, j in enumerate(rng.integers(0, 256, n))]); I = sets(rng, n); y = np.zeros(n)
for a in range(0, n, 2000):
    v = bw(fw(c[a:a + 2000])[:, None]*fw(x)[None]); y[a:a + 2000] = (v[:, :7]**2).sum((1, 2))/V1 + (v[:, 7]**2).sum(1)/VW + (v[:, 8:]**2/np.where(I[a:a + 2000], VB, VA)).sum((1, 2))
small = sy/200; own = y.std(); got = wrong(top(c, y - y.mean() + small*rng.normal(size=n), I, k[8], 0, 12), s[8], k[8])
check("control of the regression at a noise 200 times smaller: angle %.3f (formula %.3f)" % (got[1], coin(n, hypot(small, own))), .6 < got[1]/coin(n, hypot(small, own)) < 1.5)
need = lambda f, th: next(2.0**(e/4) for e in range(20, 240) if f(2.0**(e/4)) <= th)
print("   an opened coin reads the squared shift with the error %.4f, against its value %.5f; the angle of 16,000 opened eta needs 2^%.1f coins, of 2^%.1f refusals in 2^44 attempts" % (sy, nu*nu, log2(need(lambda n: coin(n, sy), angle(16000))), 44 + log2(1 - p)))
# ---- 4. refusals that are not reviewed ----
for f in (3, 8, 16):
    W = (binom.cdf(f, T, 1 - p) - p**T)/(1 - p**T)
    print("4. f = %d: due attempts %.1f, with 1 to f refusers %.1f; one review names with %.4f given one blocked pass; a judge that knows the cheaters: %.4f for a review, among %.1f attempts" % (f, due, due*W, 1/(due*W), p**f, due*p**(T - f)))
mu = due*p**T; print("   blocked passes in a session: mean %.2f, exactly one in %.2f of the spoiled sessions; statements for each signer in an empty session: %.1f" % (mu, mu*exp(-mu)/(1 - exp(-mu)), due/T))
def played(f, rule, count=200000):
    """Sessions with one blocked pass, whose refusers follow the honest sizes cut at f. The judge reviews 8 attempts by a rule on sizes."""
    g = np.random.default_rng(f); z = np.arange(1, T + 1); h = binom.pmf(z, T, 1 - p); k = round(due); sizes = g.choice(z, (count//20, k), p=h/h.sum()); cut = h*(z <= f); sizes[:, 0] = g.choice(z, count//20, p=cut/cut.sum())
    score = rule(sizes) + g.random(sizes.shape); return ((score < score[:, :1]).sum(1) < 8).mean()
W8 = (binom.cdf(8, T, 1 - p) - p**T)/(1 - p**T); seen = [played(8, lambda z: z), played(8, lambda z: np.where(z <= 8, -z, 99)), played(8, lambda z: np.where(z <= 8, 0, 99))]
check("eight reviews by fewest, most or any refusers name with %.3f, %.3f, %.3f (bound %.3f)" % (*seen, 8/(round(due)*W8)), max(seen) < 8/(round(due)*W8) + .01 and min(seen) > .09)
g = np.random.default_rng(0); z = np.arange(1, T + 1); h = binom.pmf(z, T, 1 - p); sizes = g.choice(z, (10000, round(due)), p=h/h.sum()); sizes[:, 0] = 1
check("control: against cheaters who refuse alone, the rule of the fewest names with %.2f" % (lone := ((sizes + g.random(sizes.shape) < sizes[:, :1] + g.random((10000, 1))).sum(1) < 8).mean()), lone > .9)
cover = lambda s_: comb(T, s_)*(1 - (p**s_ - p**T)/(1 - p**T))**due
print("   chance that s signers hold a refusal in each due attempt, at most:", ", ".join("%d: %.3f" % (s_, min(1, cover(s_))) for s_ in (5, 6, 7, 8)))
# ---- 5. noise that is bounded and not drawn by a toss ----
Z1 = .28; gain = lambda f: f*(f - 1)*(1 - Z1)      # each cheater keeps the share 2 zeta_1 of its variance apart, so that E's smoothing holds
shared = lambda f: passes(sr=sqrt((T + gain(f))*VW), sa=sqrt(gain(f)*VB + T*VA), sb=sqrt((T + gain(f))*VB))
print("5. one shared n' among f cheaters, releases that fit (honest %.3f):" % honest, ", ".join("%d: %.3f" % (f, max(0, shared(f))) for f in (2, 3, 4, 5, 8)))
print("   distance of two worlds with disjoint cheaters, for a release and uncorrelated rests: %.4f at f = 3, %.4f at f = 8" % tuple(sqrt(2*f/(T*(1 - Z1)))*nu/sqrt(2*np.pi) for f in (3, 8)))

# ---- 6. pairs ----
print("6. sets that can fail with verdicts on pairs beside eight: %d; with opened keys: 8" % (comb(10, 2) - 1))

print("controls hold" if all(checks) else "A CONTROL FAILED")
