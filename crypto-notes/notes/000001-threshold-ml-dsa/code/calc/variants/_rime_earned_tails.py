"""Simulated tails of the key check in specs/rime-earned.md, and a model of keys that is fitted on them.

Run: python3 _rime_earned_tails.py [NAME ...]   (about two core-hours for all runs; it writes _rime_earned_tails.txt)
Each run takes 512 normal keys at the variances R1 and R2 of its row, in streams that share their samples.
"""
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from math import exp
from pathlib import Path

from _rime_earned_bound import *

HERE = Path(__file__).resolve().parent; STORE = HERE/"_rime_earned_tails.txt"
# name: row, seed, streams, samples for each key. The fit of rows 1 and 2 reads their short runs beside the tail of row 5, and the long runs test it
RUNS = {"row 1": (1, 11, 2, 20000), "row 2": (2, 12, 2, 20000), "row 5": (5, 5, 32, 4*10**6), "row 9": (9, 9, 32, 3*10**6), "row 10": (10, 10, 32, 3*10**6), "row 1 long": (1, 1, 32, 4*10**6), "row 2 long": (2, 2, 32, 4*10**6)}
WORK = tempfile.TemporaryDirectory()
def built(name):
    """A helper in C. Its floats round in one order, so the output does not change with the processor."""
    exe = Path(WORK.name)/name
    if not exe.exists(): subprocess.run(["gcc", "-O3", "-march=native", "-ffp-contract=off", "-o", exe, HERE/(name + ".c"), "-lm"], check=True)
    return exe
def spread(jobs):
    with ThreadPoolExecutor(int(os.environ.get("PYTHON_CPU_COUNT", os.cpu_count()))) as p: return list(p.map(lambda a: np.array([l.split() for l in subprocess.run(list(map(str, a)), capture_output=True, text=True, check=True).stdout.splitlines()], float), jobs))
def simulate(name, o, samples=None):
    """The mean and deviation of ln(deviation / mean) over keys and its correlation with the mean; three groups of 170 keys by this ratio, with their tails (the two keys with the largest ratio are in no group); the tail of all keys after 20,000 samples."""
    _, seed, streams, n = RUNS[name]; exe = built("_rime_earned_tails")
    a = np.concatenate(spread([[exe, *(o[k] for k in "format b1 bw ba bb m peak squares x1 x2".split()), 32//streams, samples or n, seed, s] for s in range(streams)]))
    rel = a[:, 1]/a[:, 0]; lr = np.log(rel); down = lambda x: [int(v) for v in np.cumsum(x.sum(0)[::-1])[::-1] if v]; by = np.argsort(rel, kind="stable")[:510].reshape(3, 170)
    return dict(lnrel=[float("%.12g" % v) for v in (lr.mean(), lr.std(), np.corrcoef(lr, a[:, 0])[0, 1])], groups=[[round(rel[g].mean(), 5), round(a[g, 2].mean(), 4), down(a[g, 63:])] for g in by], early=down(a[:, 3:63]))
def stored(): return {l.split(":")[0]: json.loads(l.split(":", 1)[1]) for l in STORE.read_text().splitlines()[1:]}
def curve(c, u):
    """ln of a tail on the grid u. From three steps before the last count of 30 on, it follows a parabola fitted on the last 14 steps. Then the chance at which the parabola starts."""
    n, c = c[0], np.array(c[1:], float); k = int((c >= 30).sum()); y = np.log(c[:k]/n); a = max(k - 14, 0); co = np.polyfit(u[a:k], y[a:k], 2, w=np.sqrt(np.minimum(c[a:k], 3000)))
    co[0] = min(co[0], -.2); ext = np.polyval(co, u[k - 3:]); return np.concatenate([y[:k - 3], ext + (y[k - 3] - ext[0])]), exp(y[k - 3])
U = np.arange(-2, 10.01, .2)
def fitted(name, shape=None, noise=None):
    """The numbers of a run, with the tails of the run named shape. A seed for noise draws the counts of the tails again, as Poisson values."""
    d, rng = stored(), np.random.default_rng(noise); again = lambda c: c if noise is None else np.cumsum(rng.poisson(-np.diff(c + [0]))[::-1])[::-1]
    return d[name]["lnrel"], U, [(log(g[0]), curve(again(h[2]), U)[0]) for g, h in zip(d[name]["groups"], d[shape or name]["groups"])]
grid = lambda o, k: (o["lv"] + np.arange(k)*o["dl"])/2**24
def up3(c): e = 10**max(0, len(str(int(c))) - 3); return int(-(-ceil(c)//e)*e)
rests = lambda o: 1 if fixed(o) else o["n"]*sets(o)
class Draws:
    """A key is its three squared norms, which give the mean of the value, and a normal ln(deviation / mean). Its tail lies on the line through the tails of the groups, and its hits are drawn.
    A tilt draws keys wide and weighs them, for the row on which all rests must pass."""
    def __init__(s, o, n, seed, tilt=0.0, shape=None, run=None, noise=None):
        rng, l = np.random.default_rng(seed), l1(o); (lm, ls, rho), s.u, s.g = fitted(run or "row %d" % o["number"], shape, noise); s.rel = exp(lm)
        w, d = np.array([o["b1"]*o["x1"], o["bw"]*o["x2"], heavy(o)*o["x2"]])*terms_of(o)/2**60, np.array([256*l, 256, 256*l]); mu, sd = w @ d, sqrt(2*(w*w) @ d)
        th = tilt*w/sd; sc = 1/(1 - 2*th); s.n = rng.chisquare(d, (n, 3))*sc; s.w = np.exp(-(s.n @ th) + (d/2*np.log(sc)).sum()); s.mean = s.n @ w
        z, sh = rng.normal(size=n), .25*tilt; s.w *= np.exp(-sh*z - sh*sh/2); s.lr = lm + ls*(rho*(s.mean - mu)/sd + sqrt(1 - rho*rho)*(z + sh)); s.sd = s.mean*np.exp(s.lr); s.rng = rng
    def norms(s, o): return o["a1"]*s.n[:, 0] + o["a2"]*(s.n[:, 1] + s.n[:, 2]) <= o["nr"]
    def hits(s, o, x):
        u = (x[None] - s.mean[:, None])/s.sd[:, None]; y = [np.interp(u, s.u, g, left=0.0) for _, g in s.g]; r = [a for a, _ in s.g]; f = np.clip((s.lr - r[1])/(r[2] - r[0]), -2, 2)[:, None]
        lam = np.minimum.accumulate(o["nc"]*np.exp(np.minimum(0, y[1] + f*(y[2] - y[0])*(u > 1))), axis=1); inc = lam - np.concatenate([lam[:, 1:], np.zeros((len(lam), 1))], 1); inc = np.where(inc > 1e6, inc + np.sqrt(inc)*s.rng.normal(size=inc.shape), s.rng.poisson(np.minimum(inc, 1e6)))
        return np.cumsum(inc[:, ::-1], 1)[:, ::-1]
    def counts(s, o, eps):
        """At each level the count that a share eps of all keys passes, among those that meet the test of norms, rounded up to three digits."""
        ok = s.norms(o); h, w, c = s.hits(o, grid(o, 45))[ok], s.w[ok]/len(s.w), []
        while not c or c[-1] and len(c) < 45: i = np.argsort(-h[:, len(c)]); j = np.searchsorted(np.cumsum(w[i]), eps); c.append(up3(h[i[min(j, len(i) - 1)], len(c)]))
        return c
    def passing(s, o):
        """One less the chance that a key fails, raised by its standard error, times the number of rests; and this error times the number."""
        bad = s.w*(~s.norms(o) | (s.hits(o, grid(o, len(o["counts"]))) > np.array(o["counts"])).any(1)); m, se = rests(o), bad.std()/sqrt(len(bad))
        return 1 - m*(bad.mean() + se), m*se
def table(name):
    """The row in integers, of which a run reads widths, filters and variances."""
    return next(o for o in json.loads((HERE/"_rime_earned_integers.json").read_text())["rows"] if o["number"] == int(name.split()[1]))
def repeats(name, o):
    """Whether a new run on the row o gives the stored numbers of the keys and the stored tail after 20,000 samples."""
    new, old = simulate(name, o, 20000), stored()[name]
    return np.allclose(new["lnrel"], old["lnrel"], atol=1e-7) and [g[:2] for g in new["groups"]] == [g[:2] for g in old["groups"]] and len(new["early"]) == len(old["early"]) and np.allclose(new["early"], old["early"], rtol=1e-5, atol=2)
if __name__ == "__main__":
    out = stored() if STORE.exists() else {}
    for name in sys.argv[1:] or RUNS:
        out[name] = simulate(name, table(name)); STORE.write_text("python3 _rime_earned_tails.py\n" + "".join("%s: %s\n" % (k, json.dumps(out[k], separators=(",", ":"))) for k in RUNS if k in out))
