"""A toy of tests in turn on kept pieces, with proved verdicts, for a stock ML-DSA-65 verifier.

Run: python3 kept_pieces_toy.py

All T parties sign on a dealt key of stock pieces and answer in the clear. A proof of verdicts is an ideal check of the opened rule against its hash.
A root is the hash of all leaves, and steering takes 512 offsets. Nonces and exponentials are drawn in floating point, from streams whose labels hold a token and an address.
With the host first a session has one attempt and no masks. Lanes have Rime's cells, steering and challenges of 49 terms, one variance and one root for each lane.
They have no grids, file, view, turn bound at Commit, blocks, mask slots, parts, counts or ledger.
"""
import hashlib
import importlib
import sys
from math import exp, log, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"rime"))
ML, ST = importlib.import_module("_mldsa"), importlib.import_module("_steer")
ps, Z, Q, times = ML.SETS[65], ML.ZETAS, ML.Q, ML.times
P, DELTA, HALF = 2**31 - 2**27 + 1, 2.0**-26, 2**29
rng = np.random.default_rng(1); LOG, TABLE = {}, {}
def H(*x):
    """A hash whose queries the log keeps."""
    d = hashlib.shake_256(b"|".join(v.tobytes() if isinstance(v, np.ndarray) else repr(v).encode() for v in x)).digest(64); LOG[d] = x; return d
stream = lambda *label: np.random.default_rng(np.frombuffer(hashlib.shake_256(repr(label).encode()).digest(32), np.uint32))      # a keyed draw, which the log does not see
oracle = lambda x: TABLE.get(x) or hashlib.shake_256(x).digest(48)
ball = lambda ct: ML.sample_in_ball(ps, ct)
tw = np.exp(1j*np.pi*np.arange(256)/256)
F = lambda v: np.fft.ifft(v.reshape(*v.shape[:-1], -1, 256)*tw)*256
back = lambda f: (np.fft.fft(f)/256/tw).real
auto = lambda c: times(c, np.concatenate([c[:1], -c[:0:-1]]))
cell = lambda w: (w + (w >> 10)) >> 13
opened = lambda cells: ((2*(sum(cells) % 1024) + len(cells))*Q >> 11) % Q
# ---- the rule and the three outcomes ----
def rate(t, nu2, lm):
    """The mean of min(1, exp(theta + t)) for a normal theta of mean -nu2/2 - lm and variance nu2."""
    lam, nu = lm - t, sqrt(nu2); return exp(-lam)*ndtr((lam - nu2/2)/nu) + ndtr(-(lam + nu2/2)/nu)
level = lambda want, nu2, lm: brentq(lambda t: rate(t, nu2, lm) - exp(want - lm), want - 1e-9, want + 2, xtol=1e-15)
def form(rule, c, xi=None):
    v = int(rule[256]) - int(c @ rule[:256])
    if xi is not None: a = auto(c); v -= 49*int(xi[0]) + int(xi[1:] @ a[1:128])
    return v % P
def verdict(rule, c, xi=None):
    v = form(rule, c, xi); return "yes" if v < HALF else "no" if v >= P - HALF else None
class Tester:
    """One key part x with the variances var. quad: the rule has the term in c c*, and thresholds are levelled."""
    def __init__(s, x, var, M, quad, slack, s2, noise=0.0, delta=DELTA):
        s.x, s.var, s.lm, s.quad, s.slack, s.s2, s.noise, s.delta = x, var, log(M), quad, slack, s2, noise, delta; s.key = rng.bytes(32)
        s.fx = np.conj(F(x/var)); s.xi = np.rint(back((s.fx*F(x)).sum(0))[:128]/delta/np.r_[2, np.ones(127)]).astype(np.int64) if quad else None
    def draw(s, n, tk=None, at=None):
        """n pieces. With a token tk, piece m reads the streams whose labels hold tk and at(m)."""
        if tk: y = np.array([stream(s.key, "nonce", tk, at(m)).standard_normal(2816) for m in range(n)]); E = np.array([(lambda r: r.exponential() + s.noise*r.standard_normal())(stream(s.key, "E", tk, at(m))) for m in range(n)])
        else: y = rng.standard_normal((n, 2816)); E = rng.exponential(size=n) + s.noise*rng.standard_normal(n)
        y = np.rint(y*np.sqrt(s.var)).astype(np.int64); E = E - s.noise**2/2
        a = np.rint(back((F(y)*s.fx).sum(1))/s.delta).astype(np.int64); e = np.minimum(np.floor((E - s.lm + s.slack)/s.delta), 2**28).astype(np.int64)
        return y, E, np.hstack([a, e[:, None]]) % P
    def cuts(s, nu2): return (level(0, nu2 + s.noise**2, s.lm), level(s.s2, nu2 + s.noise**2, s.lm)) if s.quad else (0, s.s2)
    def outcome(s, y, E, c):
        v = times(c, s.x); nu2 = (v*v/s.var).sum(); x = -(y*v/s.var).sum() - nu2/2 - s.lm + E; t1, t2 = s.cuts(nu2)
        return "firm" if x + t1 >= 0 else "soft" if x + t2 >= 0 else "no"
def widths(T): return np.repeat({3: (73908.0**2, 13065.0**2), 5: (58570.0**2, 10354.0**2)}[T], [1280, 1536])
def admitted(n, bound=2048):
    out = []
    while len(out) < n:
        c = ball(rng.bytes(48))
        if (auto(c)[1:128]**2).sum() <= bound: out.append(c)
    return np.array(out)
def nested(quad, slack, s2, delta=DELTA, count=1500, tests=60):
    """Outcomes that their verdict does not back, and the largest error of the form in units of delta."""
    t = Tester(rng.integers(-4, 5, 2816), widths(5), 2.02, quad, slack, s2, .006*quad, delta); y, E, r = t.draw(count); bad = worst = 0; a = np.where(r > P//2, r - P, r)
    for c in admitted(tests):
        v = times(c, t.x); nu2 = (v*v/t.var).sum(); th = -(y*(v/t.var)).sum(1) - nu2/2 - t.lm; t1, t2 = t.cuts(nu2)
        near = -th - rng.choice([t1, t2 + 1e-12], count) + rng.choice([0, -1e-9], count)      # thresholds at the edges of both tests
        for x in (E, near):
            ee = np.minimum(np.floor((x - t.lm + slack)/delta), 2**28).astype(np.int64); f = ee - a[:, :256] @ c - (49*t.xi[0] + t.xi[1:] @ auto(c)[1:128] if quad else 0); m = f % P
            bad += ((th + x + t1 >= 0) & (m >= HALF)).sum() + ((th + x + t2 < 0) & (m < P - HALF)).sum()
        worst = max(worst, abs(f - (th + near + slack + (0 if quad else nu2/2))/delta).max())
    return int(bad), worst
def rates(scale, M, noise, s2, count=12000):
    """On the 20 shortest and 20 longest of 3,000 shifts: M times the rates of firm, of the flag over exp(s2), unlevelled firm, and of the bare verdict (at a constant higher by exp(0.8), where little clips); the centre of firm responses."""
    t = Tester(scale*rng.integers(-4, 5, 2816), widths(5), M, True, 0, s2, noise); C = admitted(3000); V = np.array([times(c, t.x) for c in C]); n2 = (V*V/t.var).sum(1); o = np.argsort(n2); out = []
    y = np.rint(rng.standard_normal((count, 2816))*np.sqrt(t.var)); n = noise*rng.standard_normal((count, 1)) - noise**2/2
    for I in (o[:20], o[-20:]):
        lin = -(y/t.var) @ V[I].T; th = lin - n2[I]/2 - t.lm + n; t1, t2 = np.array([t.cuts(x) for x in n2[I]]).T; m = lambda x: np.minimum(1, np.exp(x)); w = m(th + t1)
        out.append((sqrt(n2[I].mean()), M*w.mean(), M*m(th + t2).mean()/exp(s2), M*m(th).mean(), M*exp(.8)*m(th + n2[I]/2 - .8).mean(), (w*(n2[I] - lin)).sum()/(w*n2[I]).sum(), t1.max(), (n2[I] - lin).mean()/n2[I].mean()))
    return out
# ---- keys, steering, combining ----
class Group:
    def __init__(g, T, M, quad):
        g.T, g.M, g.var = T, M, widths(T); rho = rng.bytes(32); g.ahat = ML.expand_a(ps, rho); g.x = rng.integers(-4, 5, (T, 2816)); g.t = [g.image(x) for x in g.x]
        g.t1, t0 = ML.power2round(sum(g.t) % Q); g.pk = ML.pk_encode(rho, g.t1); g.key = ST.Key(ps, g.ahat, t0, int(sqrt(T*(g.var[-1] + 8185**2/12))), 1, 3); g.memo = {}
        top = 1.9*49*(20/3/g.var).sum(); g.test = [Tester(x, g.var, M, quad, *((2**-12, 2**-12 + 1e-5, sqrt(top/256)) if quad else (2**-20, top/2 + 2**-19))) for x in g.x]
    def image(g, y): return (ML.mat_vec(g.ahat, y[:1280], Z) + y[1280:]) % Q
    def place(g, w):
        k = w.tobytes()
        if k not in g.memo:
            key, pw = g.key, ST.phase(ps, w); ca = (((pw + key.ph[1] + 8) >> 4) % 256).reshape(1, -1, 256).astype(np.int32); at = ST.least_score(ca, key.cb, key.r1, 512)
            v = (pw + key.ph[1] + ST.turn(key.ph[0], at) + 2048) % 2**16; off = 8*(v % 4096 - 2048); u = np.zeros(1280, np.int64); u[256] = 1; u[:256] = ST.turn(np.eye(1, 256, dtype=np.int64)[0], at)
            near = np.argsort(-abs(off), kind="stable")[:3]; w1 = []
            for ch in range(8):
                m = np.zeros(1536, np.int64); m[near] = [(ch >> b & 1)*(1 if off[near[b]] >= 0 else -1) for b in range(3)]; w1.append((((v >> 12) + m) % 16, m))
            if len(g.memo) > 4000: g.memo.clear()
            g.memo[k] = u, off, w1
        return g.memo[k]
    def inputs(g, mu, w): return [mu + ML.w1_encode(ps, x) for x, _ in g.place(w)[2]]
    def steer(g, mu, w, values=None):
        """Rime's rule: the best of eight by predicted hints. Gives (choice, ctilde) or None."""
        u, off, w1 = g.place(w); best = None
        for ch, x in enumerate(g.inputs(mu, w)):
            ct = values[ch] if values else oracle(x); c = ball(ct); y = (off - 32768*w1[ch][1] + times(c, g.key.t0s) + 32768) % 2**16 - 32768; d = 16384 - abs(y); cost = (ST.excess(g.key.r2, d) >> 2)**2
            sc = int(np.where(d >= 0, cost, 2*(g.key.r2 >> 2)**2 - cost).sum())
            if ST.admissible(ps, c) and (best is None or sc < best[0]): best = (sc, ch, ct)
        return best and best[1:]
    def combine(g, w, ch, ct, zs): u, _, w1 = g.place(w); return ST.combine(ps, g.ahat, g.t1, w1[ch][0], ct, ball(ct), (u + sum(zs)) % Q)
    def near(g, i, cells, c, z): return abs(ML.centred(cells*8185 + 4092 - ML.mat_vec(g.ahat, z, Z) + times(c, g.t[i]))).max() < 7*sqrt(g.var[-1]) + 12000
fit = lambda ct: (auto(ball(ct))[1:128]**2).sum() <= 1200
def first_fit(values): return next(((ch, ct) for ch, ct in enumerate(values) if fit(ct)), None)
def prove_ok(leaf, opening, c, claim, xi): return H(*opening) == leaf and verdict(opening[-2], c, xi) == claim      # the ideal proof
# ---- form A: the host goes first ----
def host_session(g, b, msg, L):
    """One attempt of two remote signers under b pieces of the host. Gives a signature or None."""
    mu, R = ML.message_hash(g.pk, b"", msg), range(1, g.T); nonce = {i: g.test[i].draw(1)[0][0] for i in R}; sd = {i: rng.bytes(48) for i in R}; pad = lambda i, s: np.frombuffer(hashlib.shake_256(b"pad" + bytes([i]) + s).digest(3072), np.uint16).astype(np.int64) % 1024
    cm = {i: H("commit", i, sd[i]) for i in R}; total = sum(cell(g.image(nonce[i])) + pad(i, sd[i]) for i in R) % 1024; L["pieces"] += 1
    tk = rng.bytes(64); nm = H("name", tk); salt = lambda kind, k: stream(g.test[0].key, kind, tk, (0, k)).bytes(32)
    y, E, rule = g.test[0].draw(b, tk, lambda k: (0, k)); hi = [cell(g.image(v)) for v in y]; img = [("img", nm, k, hi[k], salt("img", k)) for k in range(b)]; rl = [("rule", nm, k, rule[k], salt("rule", k)) for k in range(b)]
    leaves = [H(*x) for x in img + rl]; ssid = H("session", mu, sorted(cm.items()), nm, H("root", leaves), H("sum", total))
    bare = (total - sum(pad(i, sd[i]) for i in R)) % 1024; zero = [np.zeros(1536, np.int64)]*(g.T - 2); got = []
    for k in range(b):
        w = opened([bare, hi[k]] + zero); pick = g.steer(mu, w); got.append(pick and (pick, g.test[0].outcome(y[k], E[k], ball(pick[1])))); L["leaves"] += 1
        if pick and got[k][1] != "no": break
    else: return None
    (ch, ct), out = got[k]; c = ball(ct); flags = {}
    for i in R:      # a remote signer reads only the challenge
        assert ST.admissible(ps, c); v = times(c, g.x[i]); flags[i] = log(rng.random()) <= -(nonce[i]*v/g.var).sum() - (v*v/g.var).sum()/2 - log(g.M)
    if not all(flags.values()) or out != "firm": return None
    def check(claims):
        assert H("session", mu, sorted(cm.items()), nm, H("root", leaves), H("sum", total)) == ssid and all(H("commit", i, sd[i]) == cm[i] for i in R); seen = set()
        for j in range(k + 1):
            assert H(*img[j]) == leaves[j] and img[j][1:3] == rl[j][1:3] == (nm, j); wj = opened([bare, img[j][3]] + zero); X = g.inputs(mu, wj)
            if seen & set(X): return False
            seen |= set(X); pj = g.steer(mu, wj)
            if j < k and pj and not prove_ok(leaves[b + j], rl[j], ball(pj[1]), "no", None): return False
        return pj and pj[1] == claims and (k == b - 1 or prove_ok(leaves[b + k], rl[k], c, "yes", None))
    assert check(ct); L["other"] &= not check(rng.bytes(48)); L["asked"] += 1
    return g.combine(w, ch, ct, [y[k][:1280] + times(c, g.x[0][:1280])] + [nonce[i][:1280] + times(c, g.x[i][:1280]) for i in R])
def host_loop(g, b, yes, any_pick, armed):
    """The simulator's loop beside a corrupt host whose rules say yes with chance yes and no otherwise. Gives the share of uniform trials with a pick, mean trials, and answers that fit."""
    mu = rng.bytes(64); picks = trials = good = n = 0
    def pick(hi, rule, cells, values):
        for k in range(b):
            p = g.steer(mu, opened([cells, hi[k], hi[b]]), values[k])
            if p and (verdict(rule[k], ball(p[1])) == "yes" or any_pick and (k == b - 1 or verdict(rule[k], ball(p[1])) is None)): return k, p[0]
    fresh = lambda: [[rng.bytes(48) for _ in range(8)] for _ in range(b)]
    while good < armed and n < 12*armed:
        n += 1; hi = rng.integers(0, 1024, (b + 1, 1536)); rule = [skewed(yes) for _ in range(b)]
        if not pick(hi, rule, rng.integers(0, 1024, 1536), fresh()): continue
        picks += 1
        if not any_pick: continue
        while True:
            trials += 1; k, ch, v = rng.integers(b), rng.integers(8), fresh(); c = ball(v[k][ch]); z = np.rint(rng.standard_normal(2816)*np.sqrt(g.var)).astype(np.int64); cells = cell((g.image(z) - times(c, g.t[1])) % Q)
            if pick(hi, rule, cells, v) == (k, ch): good += g.near(1, cells, c, z[:1280]); break
    return picks/n, trials/max(picks, 1), good, picks
def two_leaves(g, count, apart, choose, leaves=2, pairs=True):
    """The simulator beside a corrupt host with no proof. The second leaf is free (apart = None), or it is the first with one place moved by apart cells. pairs = False: the loop ends when the drawn input is that of a member.
    Gives the rate of set flags on the leaf that the host chooses, whether each set flag has an answer that fits, the share of uniform trials whose leaves share an input, and the share of attempts with a shared input and a set flag."""
    mu = rng.bytes(64); ones = n = runs = shared = both = 0; fits = True; meet = lambda x: bool(set(x[0]) & set(x[1]))
    def trial(cells, hi, plant=None):
        w = [opened([cells, hi[k], hi[-1]]) for k in range(leaves)]; x = [g.inputs(mu, v) for v in w]; t = {x[plant[0]][plant[1]]: plant[2]} if plant else {}; X = []
        for k in range(leaves):
            p = g.steer(mu, w[k], [t.setdefault(y, rng.bytes(48)) for y in x[k]])
            if p and p[1] not in [m[2] for m in X]: X.append((k, *p))
        return X, x
    while n < count:
        hi = rng.integers(0, 1024, (leaves + 1, 1536))
        if apart is not None: hi[1] = hi[0]; hi[1, 0] += apart
        (X, x), armed = trial(rng.integers(0, 1024, 1536), hi), None; runs += 1; shared += meet(x)
        if rng.random() < len(X)/g.M:
            while armed not in X:
                armed = (int(rng.integers(leaves)), int(rng.integers(8)), rng.bytes(48)); c = ball(armed[2]); z = np.rint(rng.standard_normal(2816)*np.sqrt(g.var)).astype(np.int64); cells = cell((g.image(z) - times(c, g.t[1])) % Q); X, x = trial(cells, hi, armed)
                if not pairs: armed = next((m for m in X if x[m[0]][m[1]] == x[armed[0]][armed[1]]), None)
        if X:
            n += 1
            if choose(X) == armed: ones += 1; both += meet(x); fits &= bool(g.near(1, cells, ball(armed[2]), z[:1280]))
    return ones/n, fits, shared/runs, both/n
def host_labels(g, whole, count):
    """An honest host of two leaves with no proof, on a key part times 4, with a hash of the cells for steering. Its coins read j and k, and their mean is taken exactly. Its nonces read k too if whole.
    Gives the share of the shift that its responses keep. The terms that are taken off have mean zero and lower the noise."""
    t, tk, kept, shift = Tester(4*g.x[0], g.var, g.M, False, 0, 0), rng.bytes(64), 0, 0
    for j in range(count):
        y, rest, here, mean = t.draw(2, tk, lambda k: (j, k) if whole else (j,))[0], rng.bytes(32), 1, 1
        for k in (0, 1):
            v = times(ball(oracle(rest + cell(g.image(y[k])).tobytes())), t.x); n2, lin = (v*v/t.var).sum(), (y[k]*v/t.var).sum(); p = min(1, exp(-lin - n2/2 - t.lm))
            kept += here*p*(lin + n2) - mean*lin/g.M; shift += here*p*n2; here *= 1 - p; mean *= 1 - 1/g.M
    return kept/shift
def skewed(yes):
    """A rule that follows a direction of the cheater's choice and says yes with about this chance."""
    a = np.zeros(256, np.int64); a[rng.choice(256, 40, replace=False)] = rng.choice([-1, 1], 40)*2**20; cut = {1: 2**28, .5: 0, .3: -1.45*2**20, .02: -5.5*2**20, 0: -2**28}[yes]
    return np.append(a, int(cut)) % P
# ---- form B: lanes ----
def walk(groups, s, me, anchor, own, cap, challenge, said):
    """The attempt at which the piece of a signer of group s is tested, from its anchor. None if the path is stuck or too long."""
    G, (p, ct) = len(groups), anchor; p = list(p); host = groups[0][0]
    def out(t, c):
        v = [(("yes" if own else "no") if l == me else said(l, p[l], c)) for l in groups[t]]; return "no" if "no" in v else "yes" if all(x == "yes" for x in v) else None
    def move(t):
        for grp in groups[:t + 1]:
            for l in grp: p[l] += 1
    if ct is not None:
        t = s
        while t < G - 1:
            o = out(t, ct)
            if o is None: return None
            if o == "no": break
            t += 1
        move(t)
    start = p[host]
    while p[host] - start < cap:
        r = challenge(tuple(p))
        if r == "stuck": return None
        if r is None: p[host] += 1; continue
        for t in range(s):
            o = out(t, r[1])
            if o is None: return None
            if o == "no": move(t); break
        else: return tuple(p), r[1]
class Party:
    """A signer in one lane. It follows the protocol."""
    roles = whole = True      # whole: the labels of draws hold the lane
    def __init__(a, lane, i, stock):
        g = a.g = lane.g; a.lane, a.i, a.n, a.rec, a.anchor, a.closed = lane, i, 0, {}, {}, False; a.s = next(t for t, grp in enumerate(lane.groups) if i in grp)
        a.at = lambda n: (lane.no, n) if a.whole else (n,); salt = lambda kind, n: stream(g.test[i].key, kind, lane.tk[i], a.at(n)).bytes(32); a.make(stock)
        a.img = [("img", lane.sid[i], i, n, c, salt("img", n)) for n, c in enumerate(a.cells)]; a.rl = [[("rule", lane.sid[i], i, n, b, r, salt("rule", n)) for n, r in enumerate(x)] for b, x in enumerate(a.rules)]
        a.leaves = ([H(*x) for x in a.img], [[H(*x) for x in y] for y in a.rl], H("block", lane.sid[i], i, a.xi)); a.root = H("root", a.leaves)
    def make(a, stock): a.y, a.E, r = a.g.test[a.i].draw(stock, a.lane.tk[a.i], a.at); a.rules, a.cells, a.xi = [r], [cell(a.g.image(v)) for v in a.y], a.g.test[a.i].xi
    def open(a, anchor):
        if a.n >= len(a.img): raise IndexError
        a.anchor[a.n] = anchor; a.lane.sent[a.i] += 1; return a.img[a.n]
    def judge(a, ct): return a.g.test[a.i].outcome(a.y[a.n], a.E[a.n], ball(ct))
    def first(a, rest):
        assert a.s == 0
        while True:
            if a.n >= len(a.img): raise IndexError
            r = first_fit(map(oracle, a.g.inputs(a.lane.mu, opened(rest + [a.cells[a.n]])))); a.lane.met += r is not None
            if r: a.rec[a.n] = (r[1], a.judge(r[1]))
            a.n += 1
            if r and a.rec[a.n - 1][1] != "no": return a.n - 1, r
    def test(a, p, ct):
        assert (a.s or not a.roles) and not a.closed and p[a.i] == a.n and fit(ct); a.rec[a.n] = (ct, a.judge(ct)); a.n += 1; return a.rec[a.n - 1][1] != "no", a.open((p, ct))
    def restart(a, p): a.n += 1; assert (a.s or not a.roles) and p[a.i] == a.n; return a.open((p, None))
    def prove(a, want, b=0):
        a.closed = True
        if any(a.rec[n][1] == "soft" for n in want): return None
        return {n: (a.rec[n][0], "no" if a.rec[n][1] == "no" else "yes", a.rl[b][n]) for n in want}
    def replay(a, n, images, proofs, lists, claims=None, moved=None, repeats=True, wait=None):
        ln, seen = a.lane, set(); assert all(H("root", lists[l]) == ln.roots[l] for l in lists)
        def challenge(p):
            if any((l, p[l]) not in images or images[l, p[l]][1:4] != (ln.sid[l], l, p[l]) or l != a.i and H(*images[l, p[l]]) != lists[l][0][p[l]] for l in range(a.g.T)): return "stuck"
            X = a.g.inputs(ln.mu, opened([images[l, p[l]][4] for l in range(a.g.T)])); r = first_fit(map(oracle, X)); used = set(X[:r[0] + 1 if r else 8])
            if repeats and seen & used: return "stuck"
            seen.update(used); return r
        def said(l, m, ct):
            if claims is not None: return claims.get((l, m))
            x = proofs.get(l, {}).get(m)
            if x and x[0] == ct and ln.parties[l].valid(lists[l], m, x): return x[1]
        anchor = a.anchor[n] if moved is None else (moved, a.anchor[n][1])
        return walk(ln.groups, a.s, a.i, anchor, n and a.rec.get(n - 1, (0, "no"))[1] != "no", wait or ln.cap, challenge, said)
    def valid(a, lists, m, x): return H("block", a.lane.sid[a.i], a.i, a.xi) == lists[2] and x[2][1:4] == (a.lane.sid[a.i], a.i, m) and prove_ok(lists[1][x[2][4]][m], x[2], ball(x[0]), x[1], a.xi)
    def respond(a, n, *x, **k):
        a.closed = True; ct, o = a.rec[n]
        if o != "firm": return None
        if a.s:
            r = a.replay(n, *x, **k)
            if r is None or r[0][a.i] != n or r[1] != ct: return "refused"
        return a.answer(n, ball(ct))
    def answer(a, n, c): return a.y[n][:1280] + times(c, a.g.x[a.i][:1280])
class Cheat(Party):
    """It holds a key part and real nonces, commits to rules of its choice, and says what they or its plan say."""
    yes, real = .5, True
    def make(a, stock):
        if a.real: Party.make(a, stock)
        else: a.cells = list(rng.integers(0, 1024, (stock, 1536)))
        a.xi = np.zeros(128, np.int64); a.rules = a.choose(stock)
    def choose(a, stock): return [[skewed(a.yes) for _ in range(stock)]]
    def judge(a, ct): return "firm" if verdict(a.rules[0][a.n], ball(ct), a.xi) == "yes" else "no"
class Sim(Party):
    """The simulator in the place of an honest signer. It reads the image of the key part, the log of hash queries and nothing of the key."""
    def __init__(a, lane, i, stock): a.tied, a.coin = {}, {}; Party.__init__(a, lane, i, stock); a.leaves = ([rng.bytes(64) for _ in a.img], [[]], b""); a.root = H("root", a.leaves)
    def make(a, stock): a.cells, a.rules, a.xi = [None]*stock, [[]], None
    def open(a, anchor):
        if a.n >= len(a.img): raise IndexError
        ln, g, n = a.lane, a.g, a.n; a.anchor[n] = anchor; u = rng.random(); a.coin[n] = "firm" if u < 1/g.M else "soft" if u < exp(2**-12)/g.M else "no"; path = []
        lists = {l: LOG[ln.roots[l]][1] for l in range(g.T) if l != a.i}
        def challenge(p):
            if p[a.i] != n or any(p[l] >= len(lists[l][0]) for l in lists): return "stuck"
            v = [rng.bytes(48) for _ in range(8)]; path.append((p, v)); return first_fit(v)
        said = lambda l, m, ct: verdict(LOG[lists[l][1][0][m]][5], ball(ct), LOG[lists[l][2]][3]) if m < len(lists[l][0]) else None
        r = walk(ln.groups, a.s, a.i, anchor, n and a.rec.get(n - 1, (0, "no"))[1] != "no", ln.cap, challenge, said)
        if r and a.coin[n] == "firm": z = np.rint(rng.standard_normal(2816)*np.sqrt(g.var)).astype(np.int64); w = (g.image(z) - times(ball(r[1]), g.t[a.i])) % Q; a.tied[n] = (r[1], z[:1280])
        else: w = rng.integers(0, Q, 1536)
        a.cells[n] = cell(w); a.img[n] = ("img", ln.sid[a.i], a.i, n, a.cells[n], b""); seen = set()
        for p, v in path:
            X = g.inputs(ln.mu, opened([a.cells[n] if l == a.i else LOG[lists[l][0][p[l]]][4] for l in range(g.T)])); f = first_fit(v); X = X[:f[0] + 1 if f else 8]
            if seen & set(X): break
            seen.update(X); TABLE.update(zip(X, v))
        return a.img[n]
    def judge(a, ct): return a.coin[a.n]
    def prove(a, want, b=0): a.closed = True; return None if any(a.rec[n][1] == "soft" for n in want) else {n: (a.rec[n][0], "no" if a.rec[n][1] == "no" else "yes", None) for n in want}
    def valid(a, lists, m, x): return a.rec[m][0] == x[0]
    def answer(a, n, c):
        ct, z = a.tied.get(n, (None, None)); return z if ct == a.rec[n][0] and a.g.near(a.i, a.cells[n], c, z) else "stumped"
class Lane:
    """Lane number no of a session with the tokens tk, and its coordinator, who keeps the history since the last group's last test."""
    def __init__(ln, g, sizes, turn, kinds, stocks, msg, cap, sent, tk=None, no=0):
        ln.tk, ln.no = tk or [rng.bytes(64) for _ in range(g.T)], no; ln.sid = [(H("name", t), no) for t in ln.tk]
        ln.g, ln.cap, ln.sent, ln.met, ln.mu = g, cap, sent, 0, ML.message_hash(g.pk, b"", msg); order = [0] + [1 + (k + turn) % (g.T - 1) for k in range(g.T - 1)]
        cut = np.cumsum((0,) + sizes); ln.groups = [order[cut[t]:cut[t + 1]] for t in range(len(sizes))]; at = {l: t for t, grp in enumerate(ln.groups) for l in grp}
        ln.parties = [kinds[l](ln, l, stocks[at[l]]) for l in range(g.T)]; ln.roots = [a.root for a in ln.parties]; ln.p = [0]*g.T; ln.images, ln.need, ln.entry, ln.claims, ln.t = {}, [], [0]*g.T, {}, 0
        for a in ln.parties[1:]: ln.images[a.i, 0] = a.open((tuple(ln.p), None))
    def step(ln):
        """One round. Gives the pointers and the pick if all groups have accepted."""
        P_, G = ln.parties, len(ln.groups)
        if ln.t == 0:
            if any(P_[0].n - ln.entry[l] >= ln.cap - 8 for l in range(1, ln.g.T)):
                ln.p = [P_[0].n] + [x + 1 for x in ln.p[1:]]; ln.need, ln.entry = [], [ln.p[0]]*ln.g.T
                for a in P_[1:]: ln.images[a.i, a.n] = a.restart(tuple(ln.p))
                return None
            lo = P_[0].n; n, ln.pick = P_[0].first([ln.images[l, ln.p[l]][4] for l in range(1, ln.g.T)]); ln.p[0] = n; ln.t = 1
            for m in range(lo, n + 1):
                ln.images[0, m] = P_[0].img[m]
                if m in P_[0].rec: ln.need.append((0, m)); ln.claims[0, m] = "yes" if m == n else "no"
        p, ct, flags = tuple(ln.p), ln.pick[1], {}
        for l in ln.groups[ln.t]: flags[l], ln.images[l, p[l] + 1] = P_[l].test(p, ct); ln.claims[l, p[l]] = "yes" if flags[l] else "no"
        ok, t = all(flags.values()), ln.t
        if t < G - 1: ln.need += [(l, p[l]) for l in flags] if ok else [(l, p[l]) for l in flags if not flags[l]][:1]
        if ok and t < G - 1: ln.t += 1; return None
        if ok: return p
        for grp in ln.groups[:t + 1]:
            for l in grp: ln.p[l] += 1; ln.entry[l] = ln.p[0]
        if t == G - 1: ln.need = [x for x in ln.need if x[1] == p[x[0]] and x[0]]
        ln.t = 0
    def release(ln, p, only=None, **k):
        proofs = {a.i: a.prove([n for l, n in ln.need if l == a.i], getattr(a, "b", 0)) for a in ln.parties if a.s < len(ln.groups) - 1}
        if None in proofs.values(): return None
        lists = {a.i: a.leaves for a in ln.parties}
        return [a.respond(p[a.i], ln.images, proofs, lists, **k) for a in ln.parties if only in (None, a.i)]
    def signature(ln, p, zs): return ln.g.combine(opened([ln.images[l, p[l]][4] for l in range(ln.g.T)]), *ln.pick, zs)
SIZES, STOCK = (1, 2, 1, 1), (90, 34, 14, 10)
def sign_lanes(g, msg, L):
    while True:
        tk = [rng.bytes(64) for _ in range(g.T)]; lanes = [Lane(g, SIZES, k + L["turn"], [Party]*g.T, STOCK, msg, 70, L["sent"], tk, k) for k in range(2)]; L["turn"] += 2; L["rounds"] += 1
        while lanes:
            L["rounds"] += 1
            for ln in list(lanes):
                try: p = ln.step()
                except IndexError: p = False
                if p is None: continue
                lanes.remove(ln); L["met"] += ln.met
                if p is False: continue
                zs = ln.release(p); L["rounds"] += 2
                if zs is None or any(z is None for z in zs): L["soft"] += 1; continue
                assert all(isinstance(z, np.ndarray) for z in zs); L["asked"] += 1; L["proved"] += len(ln.need); sig = ln.signature(p, zs)
                if sig: L["met"] += sum(x.met for x in lanes); return sig
def play(g, me, cheat, count, stocks=(40, 20, 12, 8), plan=None, whole=False, **k):
    """Runs lanes with the simulator at party me until count requests for its response. Counts answers, refusals by replay, challenges it cannot answer, and signatures."""
    out = dict(answered=0, refused=0, stumped=0, signed=0)
    while sum(out.values()) - out["signed"] < count:
        ln = Lane(g, SIZES, 0, [Sim if l == me else cheat for l in range(g.T)], stocks, b"m", 30, [0]*g.T); sim, p, last, kw = ln.parties[me], None, -1, dict(k)
        try:
            while p is None:
                if plan and ln.t == 0 and sim.n != last: last = sim.n; plan(ln, kw)
                p = ln.step()
        except IndexError: continue
        if "claims" in kw: kw["claims"] = ln.claims
        zs = ln.release(p, None if whole else me, **kw)
        if zs is None: continue
        z = zs[me if whole else 0]
        if z is None: continue
        out["answered" if isinstance(z, np.ndarray) else z] += 1
        if whole and isinstance(z, np.ndarray):
            sig = ln.signature(p, [a.answer(p[a.i], ball(ln.pick[1])) for a in ln.parties])
            out["signed"] += bool(sig) and oracle(g.inputs(ln.mu, opened([ln.images[l, p[l]][4] for l in range(g.T)]))[ln.pick[0]]) == sig[:48]
    return out
class Yes(Cheat): yes, real = 1, False
class Liar(Yes):
    """The host refuses a number of fit challenges that it picks after the honest piece has opened."""
    skip = 0
    def judge(a, ct): a.skip -= a.i == 0; return "no" if a.i == 0 and a.skip >= 0 else "firm"
class Two(Yes):
    """Two rule leaves for each piece of the host: block b says yes on pieces of parity b."""
    b = 0
    def choose(a, stock): return [[skewed(int(a.i > 0 or n % 2 == b)) for n in range(stock)] for b in (0, 1)]
    def judge(a, ct): return "firm" if verdict(a.rules[a.b][a.n], ball(ct), a.xi) == "yes" else "no"
class Twin(Yes):
    """The host's pieces come in equal pairs, with the rules no and yes."""
    def choose(a, stock):
        if a.i == 0: a.cells = [a.cells[n - n % 2] for n in range(stock)]
        return [[skewed(int(a.i > 0 or n % 2)) for n in range(stock)]]
class Late(Yes):
    """The host's rules say no on its first 33 pieces, and the others wait for 30."""
    def choose(a, stock): return [[skewed(int(a.i > 0 or n >= 33)) for n in range(stock)]]
class Short(Party): whole = False
def lane_labels(g, kind, count, me=4):
    """An honest signer responds on its piece n in two lanes of one session. Counts the pairs of responses whose difference, divided by that of the challenges, is its key part."""
    found = pairs = 0
    while pairs < count:
        tk, got = [rng.bytes(64) for _ in range(g.T)], []
        for no in (0, 1):
            ln, p = Lane(g, SIZES, 0, [kind if l == me else Yes for l in range(g.T)], (20, 12, 10, 10), b"m", 30, [0]*g.T, tk, no), None
            try:
                while p is None: p = ln.step()
            except IndexError: break
            zs = ln.release(p, me)
            if zs and isinstance(zs[0], np.ndarray): got.append((p[me], ball(ln.pick[1]), zs[0]))
        if len(got) == 2 and got[0][0] == got[1][0]: pairs += 1; found += bool((np.rint(back(F(got[0][2] - got[1][2])/F(got[0][1] - got[1][1]))).ravel() == g.x[me][:1280]).all())
    return found
def lie(ln, kw): ln.parties[0].skip = int(rng.integers(4))
def swap(ln, kw): ln.parties[0].b = int(rng.integers(2))
def jump(ln, kw, sim=4, told=True):
    r = int(rng.integers(4)); ln.parties[0].n += r; ln.p[0] += r; p, ct = ln.parties[sim].anchor[ln.parties[sim].n]
    if told: kw["moved"] = (p[0] + r,) + tuple(p[1:])
def forge(g, roles):
    """Cheaters send restart and tests to the first signer of a lane, on challenges of a message that it never approved."""
    ln = Lane(g, SIZES, 0, [Party]*g.T, (40, 2, 2, 2), b"approved", 30, [0]*g.T); a = ln.parties[0]; a.roles = roles; mu = ML.message_hash(g.pk, b"", b"other")
    try:
        img = a.restart((1,) + (0,)*(g.T - 1))
        while True:
            y = [g.test[l].draw(1)[0][0] for l in range(1, g.T)]; w = opened([img[4]] + [cell(g.image(v)) for v in y]); r = first_fit(map(oracle, g.inputs(mu, w)))
            if not r: continue
            n = a.n; flag, img = a.test((n,) + (0,)*(g.T - 1), r[1]); z = a.respond(n) if flag else None; a.closed = False
            sig = z is not None and g.combine(w, *r, [z] + [v[:1280] + times(ball(r[1]), g.x[l + 1][:1280]) for l, v in enumerate(y)])
            if sig: return ML.stock_verify(ps, g.pk, b"", b"other", sig)
    except (AssertionError, IndexError): return False
if __name__ == "__main__":
    ok = []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    top = 1.9*49*(20/3/widths(5)).sum(); A, B = nested(False, 2**-20, top/2 + 2**-19), nested(True, 2**-12, 2**-12 + 1e-5)
    check("verdicts back each firm yes and each no, also at the edges: %d and %d misses in forms A and B; the forms err by at most %.0f and %.0f units (26 and 305 allowed)" % (A[0], B[0], A[1], B[1]), A[0] == B[0] == 0 and A[1] < 26 and B[1] < 305)
    x = nested(False, 0, 0)[0], nested(True, 0, 0)[0], nested(True, 2**-12, 2**-12 + 1e-5, 2**-14)[0]
    check("controls seen to fail: %d and %d misses with no slack, %d with a unit of 2^-14" % x, min(x) > 0)
    for name, a in (("real key part, M = 2.02", (1, 2.02, .006, .005)), ("key part times 4, M = 1.6", (4, 1.6, .02, .06))):
        lo, hi = rates(*a); print("   %s | nu %.3f, %.3f | M times rates: firm %.4f, %.4f; flag over exp(s2) %.4f, %.4f; with no levelling %.4f, %.4f; verdict with no square term %.4f, %.4f | share of the shift left %.2f, %.2f | largest t1 %.1e" % ((name,) + tuple(v for k in range(6) for v in (lo[k], hi[k])) + (max(hi[6], 0),)))
        check("firm and flag have their fixed rates on short and long shifts", max(abs(v[k] - 1) for v in (lo, hi) for k in (1, 2)) < .0012*a[0]**.5)
        check("firm responses keep little of the shift; with no test they keep %.2f and %.2f (seen to fail)" % (lo[7], hi[7]), max(abs(lo[5]), abs(hi[5])) < .15 and min(lo[7], hi[7]) > .85)
    check("controls seen to fail on the long key part: with no levelling the rate falls short, and the verdict with no square term follows the shift", 1 - hi[3] > .004 and hi[4] - lo[4] > .003)
    g = Group(3, 1.746, False)
    for b in (1, 4):
        L = dict(pieces=0, leaves=0, asked=0, other=True); good = bad = 0
        for m in range(150):
            msg, sig = b"message %d" % m, None
            while not sig: sig = host_session(g, b, msg, L)
            good += ML.stock_verify(ps, g.pk, b"", msg, sig); bad += ML.stock_verify(ps, g.pk, b"", msg + b"x", sig)
        print("   host first, 3 of 3, b = %d: a remote signer sends %.2f pieces per signature, the host tests %.2f; combined 150 of %d" % (b, L["pieces"]/150, L["leaves"]/150, L["asked"])); whole = L["pieces"]/L["asked"] if b == 1 else whole
        check("the stock verifier accepts %d of 150, and %d on another message; a challenge that is not the pick is refused" % (good, bad), good == 150 and bad == 0 and L["other"])
    want = (1 - (1 - 1/g.M)**4)*g.M; x = whole*L["asked"]/L["pieces"]; check("pieces for each attempt that all accept fall by %.2f (%.2f expected)" % (x, want), abs(x/want - 1) < .2)
    a, b = host_loop(g, 3, .02, True, 25), host_loop(g, 3, .02, False, 25)
    check("a host whose rules seldom say yes: a uniform trial has a pick in %.2f of cases, the loop takes %.0f trials (24 expected) and %d of %d answers fit; if only a yes made a pick, %.2f (seen to fail)" % (*a, b[0]), a[0] > .95 and 12 < a[1] < 40 and a[2] == a[3] and b[0] < .2)
    g = Group(3, 2.267, False); last = lambda X: X[-1]; x = [two_leaves(g, 250, e, f) for e, f in ((None, last), (None, lambda X: max(X, key=lambda m: m[2])), (0, last))]; y = two_leaves(g, 120, None, last, 4)
    check("two leaves with no proof, M = 2.27: flags are set at the rates %.2f, %.2f and %.2f (0.44 due; last leaf, larger value, equal leaves) and each has an answer; with four leaves %.2f (seen to fail)" % (*[v[0] for v in x], y[0]), all(abs(v[0] - 1/g.M) < .09 and v[1] for v in x) and y[0] < .35)
    x, y = two_leaves(g, 700, 32, last), two_leaves(g, 700, 32, last, pairs=False); due = (x[2] + y[2])/2/g.M
    check("leaves that share an input for %.2f of the images: a shared input and a set flag meet in %.2f of the attempts (%.2f due); if the loop ends on inputs in place of pairs of leaf and index, in %.2f (seen to fail)" % (due*g.M, x[3], due, y[3]), abs(x[3] - due) < .045 and x[1] and y[3] - due > .06)
    x, y = host_labels(g, True, 6000), host_labels(g, False, 6000)
    check("an honest host of two leaves: its responses keep %.2f of the shift, and %.2f if the labels of its nonces lack the leaf (0.30 expected; seen to fail)" % (x, y), abs(x) < .08 and y > .2)
    g = Group(5, 2.02, True); L = dict(turn=0, rounds=0, met=0, asked=0, soft=0, proved=0, sent=[0]*5); good = sum(ML.stock_verify(ps, g.pk, b"", b"m %d" % m, sign_lanes(g, b"m %d" % m, L)) for m in range(40))
    print("   lanes, 5 of 5 in groups of 1, 2, 1, 1: %.1f challenges, %.1f pieces sent by the busiest remote signer, %.0f rounds and %.1f proved verdicts per signature; combined 40 of %d; %d releases lost to a soft yes" % (L["met"]/40, max(L["sent"])/40, L["rounds"]/40, L["proved"]/40, L["asked"], L["soft"]))
    check("the stock verifier accepts %d of 40, and pieces sent are %.2f of whole attempts" % (good, max(L["sent"])/L["met"]), good == 40 and max(L["sent"]) < .5*L["met"])
    for me in (1, 3, 4):
        r = play(g, me, Cheat, 30, whole=True); check("the simulator in group %d beside skewed rules: %s" % ((2, 0, 3, 4)[me - 1], r), r["answered"] == 30 and r["signed"] > 4)
    r = play(g, 4, Liar, 120, plan=lie); check("false refusals under proofs: %s" % r, r["stumped"] == 0 and r["refused"] > 70 and r["answered"] > 12)
    for name, J, r in (("no proof of verdicts", 4, play(g, 4, Liar, 160, plan=lie, claims=1)), ("two rule leaves for a piece", 2, play(g, 4, Two, 160, plan=swap)), ("an anchor with no pointers", 4, play(g, 4, Yes, 160, plan=jump))):
        check("control seen to fail, %s: the simulator cannot answer %.2f of the requests (1 - 1/J = %.2f)" % (name, r["stumped"]/160, 1 - 1/J), abs(r["stumped"]/160 - 1 + 1/J) < .12)
    r = play(g, 4, Yes, 80, plan=lambda ln, kw: jump(ln, kw, told=False)); check("skipped pieces under an anchor with pointers: %s" % r, r["stumped"] == 0 and r["refused"] > 40)
    a, b = play(g, 4, Twin, 40), play(g, 4, Twin, 40, repeats=False)
    check("equal pieces that repeat a hash input: %s; with no test of repeats %s (seen to fail)" % (a, b), a["stumped"] == 0 and a["refused"] > 25 and b["stumped"] > 25)
    a, b = play(g, 4, Late, 40), play(g, 4, Late, 40, wait=99)
    check("paths longer than the wait that the count has paid, where the simulator stops: %s; with no test of the wait replay passes on them, %s (seen to fail)" % (a, b), a["stumped"] == 0 and a["refused"] > 10 and b["stumped"] > 10)
    a, b = lane_labels(g, Party, 12), lane_labels(g, Short, 12)
    check("two responses on pieces of one number in two lanes give the key part in %d of 12 pairs, and in %d of 12 if the labels of draws lack the lane (seen to fail)" % (a, b), a == 0 and b == 12)
    a, b = sum(forge(g, True) for _ in range(8)), sum(forge(g, False) for _ in range(8))
    check("tests sent to the first signer of a lane forge on another message in %d of 8 runs, and in %d of 8 with no test of roles (seen to fail)" % (a, b), a == 0 and b == 8)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
