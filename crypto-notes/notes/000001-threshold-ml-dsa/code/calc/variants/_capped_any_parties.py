"""Parties of rime_capped_any_inputs.py. Each step reads one message, the memory of its process and the disk of its host, and makes the tests of Tables A to C.
A test with no name goes through held() or base(). Rules with a name can be dropped, and some of them are the base's, such as the ledger of (C2), (C7), (C9), the filters and the charge."""
import hashlib
from collections import namedtuple
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations
from math import comb, log, sqrt

import numpy as np

from _inputs_kit import H, Net, Party, Refused, flow, rising, step, wire, xor
from _rime_capped_parts import CELL, ML, Q, Public, nonces, refine, times, weigh

MOD, FORM, UNIT, ps, Z = 2**20, "any set", 420*2**16, ML.SETS[65], ML.ZETAS
# widths: one party's deviations; grid: L, L', L'', refined places; sizes: (k, v_k); hat: the pair of widths that the row is rated at; bounds: Q_a, Q, Pi_1, Pi_2 of one party, and (P4) reads Pi as 0 in a part with upsilon = 0
# check: bound on the mean square of a rest over its variance, level over the mean of nu^2, hits, samples; words: 4-byte words in a key of the order; cut: bytes that SampleInBall reads
Row = namedtuple("Row", "T N full widths grid stock sigma gam sizes ups M K ns eta peak hat bounds check words cut")
num = lambda b: int.from_bytes(b[:8], "little")
def stream(m, n, *x): return np.frombuffer(flow(4*n, *x), np.uint32).astype(np.int64) % m
def vec(x, shape, m): return isinstance(x, np.ndarray) and x.dtype.kind == "i" and x.shape == shape and (0 <= x).all() and (x < m).all()
def strings(x, count, size): return isinstance(x, (tuple, list)) and len(x) == count and all(isinstance(y, bytes) and len(y) == size for y in x)
def numbers(x, low, top): return isinstance(x, tuple) and all(type(y) is int and low <= y <= top for y in x)
def untested(r): return r.ups == (1, 1) and r.M == 1


class World(Net):
    """The net of the kit with a true clock, and a log of honest parties. Judges read it, and two plays also take from it what the adversary holds or the game hands out (answered challenges, estimates, pieces of corrupt parties). Monotone clocks show now, and the date that is never behind shows now + ahead.
    With each_round, runs keep the specification's marks (S8)."""
    def __init__(n, seed=0, drop=()): super().__init__(seed, drop); n.now, n.ahead, n.race, n.each_round, n.log = 0, 0, False, False, []
    def part(n, rule, x): n.met.add(rule); return None if rule in n.drop else x


@lru_cache(None)
def weights(T, N, gam, sizes):
    """Least squares for the weights a(k, k') in steps of 2^-16, and the variance m_0 of a rest at these weights."""
    S, al = set(range(1, T + 1)), range(1, N + 1); G = [(g, v) for k, v in sizes for g in combinations(al, k) if 1 in g]; kinds = sorted({(len(g), len(S & set(g))) for g, _ in G})
    hit = lambda g: np.array([(len(g), len(S & set(g))) == x for x in kinds], float); Us = [U for U in combinations(al, T - 1) if 1 not in U]
    A = np.array([sqrt(gam)*sum((hit(g) for g, _ in G if not set(g) & set(U)), np.zeros(len(kinds))) for U in Us] + [sqrt(v)*hit(g) for g, v in G]).reshape(len(Us) + len(G), -1)
    b = np.array([sqrt(gam)/len(S - set(U)) for U in Us] + [0]*len(G)); w = np.rint(np.linalg.lstsq(A, b, rcond=None)[0]*2**16) if kinds else np.zeros(0)
    return {x: int(y) for x, y in zip(kinds, w)}, float(((b - A @ w/2**16)**2).sum())


class Ring:
    """Values of ML-DSA-65."""
    n1, P, deg, tau, rows = 1280, 1536, 256, 49, 6
    def __init__(s, row, rho):
        s.row, s.rho, s.K = row, rho, row.K; s.v1, s.va, s.vb = (x*x for x in row.widths); s.n, s.r, s.nd, s.nb = row.grid; s.step = CELL//s.n; s.fine = s.step//s.r
        s.dev, s.ups, s.tw = np.repeat(row.sigma, [s.n1, s.P]), np.repeat(np.array(row.ups, float), [s.n1, s.P]), np.exp(1j*np.pi*np.arange(s.deg)/s.deg); s.matrix()
    def matrix(s):
        w = np.empty(17); low = (1 - s.row.eta)*s.vb*(s.va - s.vb)/(s.va - s.row.eta*s.vb); s.J, s._pub = 4096, None
        s.most, s.most2, s.ahat = weigh(9.0*s.step, s.va, s.step, w)[1], weigh(9.0*s.fine, low, s.fine, w)[1]*sqrt(s.vb*(s.va - s.vb)/s.va/low), ML.expand_a(ps, s.rho)
    @property
    def pub(s): s._pub = s._pub or Public(s.ahat, sqrt(s.row.T*s.va), sqrt(s.row.T*s.vb), s.nb, s.n, 8); return s._pub
    @lru_cache(512)
    def draw(s, var, *label):
        g = np.random.default_rng(num(H(*label)))
        return 1024*g.integers(-4, 5, s.n1 + s.P) if s.row.stock else np.rint(1024*sqrt(var)*s.dev*g.normal(size=s.n1 + s.P)).astype(np.int64)
    def image(s, x): return (ML.mat_vec(s.ahat, x[:s.n1], Z) + x[s.n1:]) % Q
    def public(s, t): return ML.pk_encode(s.rho, ML.power2round(t)[0])
    def nonce(s, tk): y, u, k, err, _ = nonces(num(H("nonce", tk)) % 2**32, s.K, s.ahat, Z, s.v1, s.va, s.step, s.most); return dict(y=y, u=u, k=k, err=err)
    def offset(s, e): return s.pub.offset(e)
    def steer(s, low): return int(s.pub.steer((low % s.n).astype(np.uint8)))
    def places(s, low, e, ties): return s.pub.places((low % s.n).astype(np.uint8), e, ties)
    def finer(s, st, j, I): return refine(num(H("refine", st["tk"], j)) % 2**32, st["u"][j], st["k"][j], st["err"][j], I, s.va, s.vb, s.fine, s.r, s.most2)
    def hashed(s, mu, w1): return hashlib.shake_256(mu + ML.w1_encode(ps, w1)).digest(48)
    def ball(s, ct): return ML.sample_in_ball(ps, ct[:s.row.cut])
    def times(s, c, x): return times(c, x)
    def spectrum(s, c): return abs(np.fft.ifft(c*s.tw)[:s.deg//2]*s.deg)**2
    def filters(s, c): f = s.spectrum(c); return ((f*f).mean() - s.tau**2)/2 <= (2048 if s.row.full else 3.5), f.max() <= s.row.peak
    def var(s, I): v = np.repeat([s.v1, s.va], [s.n1, s.P]); v[s.n1 + I] = s.vb; return v
    def shift(s, c, rest): return (1 - s.ups)*s.times(c, rest)/(1024*UNIT)
    def energy(s, I, c, rest): return float((s.shift(c, rest)**2/s.var(I)).sum())
    def charge(s, I, c):
        """What one response on (I, c) adds to the sums and to the matrices of the ledger."""
        C = np.stack([s.times(c, e) for e in np.eye(s.deg, dtype=np.int64)], 1).astype(float); w = (1/s.var(I)[s.n1:]).reshape(s.rows, s.deg)
        return s.row.ups[0]**2*s.spectrum(c)/s.v1, s.row.ups[1]**2*np.stack([(C.T*x) @ C for x in w])
    def slot(s): r = s.row; return tuple(u*u*r.peak/(r.eta*v) if u else 0 for u, v in zip(r.ups, (s.v1, s.vb)))
    def pair(s, b):
        g = np.random.default_rng(num(b)); I = np.concatenate([np.sort(g.choice(s.deg, s.nb//s.rows, replace=False)) + s.deg*x for x in range(s.rows)])
        return I, s.ball(flow(48, b))


class Small(Ring):
    """One polynomial of degree 8 in each part, and challenges of three terms. Nonces, pieces, tests and ledger are real, and indices are strings that do not read the nonce."""
    n1, P, deg, tau, rows = 8, 8, 8, 3, 1
    def matrix(s): s.J = 4; s.o = stream(Q, s.J*s.P, "offsets", s.rho).reshape(s.J, -1); s.a = stream(Q, 8, "matrix", s.rho)
    def image(s, x): return (s.times(s.a, x[:8]) + x[8:]) % Q
    def public(s, t): return s.rho + t.tobytes()
    def nonce(s, tk): g = np.random.default_rng(num(H("nonce", tk))); y, e = (np.rint(sqrt(v)*g.normal(size=(s.K, 8))).astype(np.int64) for v in (s.v1, s.va)); return dict(y=y, err=e, k=g.integers(0, 16*s.n, (s.K, 8)))
    def offset(s, e): return 0, s.o[e]
    def steer(s, low): return 0
    def places(s, low, e, ties): return np.sort(np.argsort(abs(2*((low + (s.o[e] + s.step//2)//s.step) % s.n) - s.n)*2**32 + ties)[:s.nb])
    def finer(s, st, j, I): g = np.random.default_rng(num(H("refine", st["tk"], j))); st["err"][j][I] = np.rint(sqrt(s.vb)*g.normal(size=s.nb)); return g.random() < .9, g.integers(0, 3, s.nb)
    def hashed(s, mu, w1): return hashlib.shake_256(mu + w1.tobytes()).digest(48)
    def ball(s, ct): return BALLS[num(ct) % len(BALLS)]
    def times(s, c, x): return (x.reshape(-1, 8) @ (c[(np.arange(8)[None] - np.arange(8)[:, None]) % 8]*np.where(np.arange(8)[None] >= np.arange(8)[:, None], 1, -1))).ravel()


BALLS = [np.array([dict(zip(p, g)).get(i, 0) for i in range(8)]) for p in combinations(range(8), 3) for g in [(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)]]


# ---- values that each party and the coordinator form alike ----
@lru_cache(24)
def ring(row, rho): return (Ring if row.full else Small)(row, rho)
def layout(r, i):
    al = range(1, r.N + 1); Us = list(combinations(al, r.T - 1)); dealer = {U: min(set(al) - set(U)) for U in Us}
    return Us, dealer, [U for U in Us if i not in U], [G for k, _ in r.sizes for G in combinations(al, k) if i in G]
def rest(K, S):
    w = K["w"]; return sum(x*(UNIT//len(set(S) - set(U))) for U, x in K["x"].items()) - 420*sum(e*w.get((len(G), len(set(G) & set(S))), 0) for G, e in K["est"].items())
def answer(K, S): return sum((x + 512 >> 10 for U, x in K["x"].items() if min(set(S) - set(U)) == K["i"]), np.zeros_like(K["R"].dev, np.int64))
def checked(net, K):
    """The check on each rest of this party. It gives the verdict, the pairs, and the squared shifts on them."""
    R, r = K["R"], K["row"]; top, level, most, count = r.check; xs = [rest(K, S) for S in combinations(range(1, r.N + 1), r.T) if K["i"] in S]
    pairs = [R.pair(net.F(K["own"], "check", K["gid"], K["i"], a)) for a in range(count)]; pairs = [(I, c) for I, c in pairs if all(R.filters(c))]; nu = np.array([[R.energy(I, c, x) for I, c in pairs] for x in xs])
    mean = R.tau*K["m0"]*((1 - R.ups)**2*R.dev**2/R.var(np.arange(R.nb))).sum()
    return bool(all(((x/(1024*UNIT)/R.dev)**2).mean() <= top*K["m0"] for x in xs) and ((nu > level*mean).sum(1) <= most).all()), pairs, nu
def tag(net, key, vw, i, l): return net.F(key, "tag", vw, i, l)
def mask(net, R, key, vw, j, ct, c): return stream(MOD, R.n1, "F", key, "mask", vw, j, net.part("challenge in mask", (ct, c)))
def commitment(w, gid, i, sd): return flow(64, "commit", w, gid, i, sd)
@lru_cache(256)
def pads(R, w, gid, i, sd): return stream(R.n, R.P*R.K, "low", gid, i, sd).reshape(R.K, -1) if w == 1 else (stream(16, R.P*R.K, "top", gid, i, sd).reshape(R.K, -1), stream(R.nd, R.nb*R.K, "fine", gid, i, sd).reshape(R.K, -1))
def digest(pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)
def lows(R, gid, S, total, sds): return (total - sum(pads(R, 1, gid, l, x) for l, x in zip(S, sds))) % (16*R.n)
def order(R, vw, sds, words): return stream(2**32, R.P*R.K*words, "order", vw, sds)[::words].reshape(R.K, -1) if words else np.tile(np.arange(R.P), (R.K, 1))      # with no key the lower place wins
def challenges(R, gid, S, mu, low, sets, named, live, fine, sds):
    p, out = [pads(R, 2, gid, l, x) for l, x in zip(S, sds)], {}; index = (low - R.n*sum(x[0] for x in p)) % (16*R.n)
    for j, f in zip(live, fine):
        v = index[j]*R.step + R.offset(named[j])[1]; v[sets[j]] += ((f - sum(x[1][j] for x in p) + R.nd//2) % R.nd - R.nd//2)*R.fine
        w1 = (v + CELL//2 - 1) % (Q - 1)//CELL; ct = R.hashed(mu, w1); out[j] = w1, ct, R.ball(ct)
    return out
def names(desc, record, view): did = flow(64, "description", desc); gid = flow(64, "group", record); return did, gid, flow(64, "key identifier", did, view, record["rho"], gid)


class Host:
    """A machine: lasting seed, disk, list of rows, what its caller names and approves. With a tape its fresh bytes of key generation repeat.
    words is the length of keys that its build would take alone, and takes says that a process takes up a key by storing it."""
    def __init__(h, net, corrupt, rows):
        h.net, h.corrupt, h.rows, h.seed, h.disk, h.lock, h.named, h.approved, h.tape, h.words, h.takes = net, corrupt, dict(rows), net.rng.bytes(64), {}, {}, None, set(), None, 1, False
        (h.sk, vk), (h.dk, ek) = net.pair("sig"), net.pair("kem"); h.enrolment = vk, ek
        if corrupt: net.tell(h.seed, h.sk, h.dk)
    def kill(h, p): h.lock = {k: v for k, v in h.lock.items() if v is not p}


class Proc(Party):
    """One process of a party. A corrupt process may carry a function that changes its contribution."""
    def __init__(s, host): super().__init__(host.net, id(host), host.corrupt); s.host, s.runs, s.keys, s.taken, s.states, s.later, s.waiting, s.claim = host, {}, {}, set(), {}, [], [], None
    def held(s, x):
        if x is None or x is False or x is np.False_: raise Refused("the base, form, or a value that it does not hold")
        return x
    def base(s, x): s.corrupt or s.held(x)
    def act(s, rule, f): f() if s.keeps(rule) else s.later.append(f)
    def flush(s): [f() for f in s.later]; s.later = []
    def note(s, K, what, **x): s.corrupt or s.net.log.append(dict(x, what=what, i=K["i"], K=K))
    # ---- Table A ----
    def read(s, d, first):
        """(V1) on a description, with (P1) to (P7). It gives the row at the sizes that the party reads, and its place."""
        s.held(d.keys() == {"form", "row", "digest", "T", "N", "way", "rates", "start", "end", "list"} and d["form"] == FORM); r = s.held(s.host.rows.get(d["row"])); g, Pi = r.N - r.T + 1, [Fr(p)*bool(u) for p, u in zip(r.bounds[2:], r.ups)]
        s.base(H(d) == s.host.named); s.held(type(d["T"]) is type(d["N"]) is int and 2 <= d["T"] < d["N"] == len(d["list"]) <= 16 and r.gam > 0 and all(v > 0 for _, v in r.sizes) and rising([k for k, _ in r.sizes]))
        s.need(row_digest=H(r) == d["digest"], threshold_of_the_row=d["T"] == r.T, size_of_the_row=d["N"] == r.N,
               sum=1/Fr(r.gam) + sum(comb(g, k)/Fr(v) for k, v in r.sizes) <= 1, sizes=all(1 <= k <= r.N - r.T for k, _ in r.sizes), no_test_at_one_only=r.M > 1 or untested(r),
               stock_at_zero=not r.stock or (r.gam, r.sizes, r.ups) == (1, (), (0, 0)), budgets=r.stock or all(1/Fr(a)**2 + g*p <= 1/Fr(b)**2 for a, b, p in zip(r.sigma, r.hat, Pi)),
               sign_of_budgets=min(Pi) >= 0, keys_of_the_order=r.words >= 1)
        s.held(all(strings(x, 2, 32) for x in d["list"]) and len({y for x in d["list"] for y in x}) == 2*d["N"] and s.host.enrolment in d["list"])
        if d["way"] == "disk": s.held((d["rates"], d["start"], d["end"]) == ((), None, None))
        else:
            s.held(d["way"] == "clock" and len(d["rates"]) == 4 and all(type(x) is float and 0 <= x < 2**60 for x in d["rates"]) and numbers((d["start"], d["end"]), 0, 2**40) and d["start"] < d["end"])
            if first: s.need(rates=all(Fr(x)*(d["end"] - d["start"]) <= Fr(b) for x, b in zip(d["rates"], r.bounds)), start=d["start"] <= s.net.now)
        return r._replace(T=d["T"], N=d["N"]), d["list"].index(s.host.enrolment) + 1
    # ---- key generation: rounds 1 to 7 are the base ----
    def entry(s, g, body, view=None):
        r = len(g["views"]); out = body, s.net.sign(s.host.sk, "entry", g["did"], view or g["views"][-1], r, g["i"], body); g["own"] = body; g.setdefault("first", out)
        if s.net.each_round and not s.corrupt: at = ("round", H(g["first"][0]), r); s.held(at not in s.host.disk); s.host.disk[at] = 1
        return out
    @step("desc")
    def begin(s, desc):
        r, i = s.read(desc, True); h, did = s.host, flow(64, "description", desc); run = flow(32, "run", h.seed, did, h.tape or s.fresh()); draw = lambda *a: flow(32, "draw", run, a); Us, dealer, held, _ = layout(r, i)
        sent = {j: s.net.encaps(ek, draw("coins", j)) for j, (_, ek) in enumerate(desc["list"], 1) if j != i}; cts = {j: x[0] for j, x in sent.items()}
        g = dict(desc=desc, row=r, i=i, did=did, draw=draw, views=[did], seeds={U: draw("seed", U) for U in Us if dealer[U] == i}, sent=sent); name = s.net.rng.bytes(8); s.runs[name] = g
        return name, s.entry(g, (H("coin", did, i, cts, draw("coin")), cts))
    @step("run", "entries", "skip?")
    def go(s, run, entries, skip=False):
        g = s.held(s.runs.pop(run, None)); r, i, did, net, k = g["row"], g["i"], g["did"], s.net, len(g["views"]); al = range(1, r.N + 1); others = [j for j in al if j != i]; Us, dealer, held, _ = layout(r, i)
        s.held(k < 8 and len(entries) == r.N and all(net.valid(vk, x[1], "entry", did, g["views"][-1], k, j, x[0]) for j, (vk, _), x in zip(al, g["desc"]["list"], entries)) and H(entries[i - 1][0]) == H(g["own"]))
        g["views"].append(flow(64, "view", g["views"][-1], k, entries)); got, v1 = dict(zip(al, (x[0] for x in entries))), g["views"][1]; seal = lambda x, l, U: xor(x, flow(32, "seal", g["k"][l], U))
        if k == 1:
            g["round1"], ss = got, {j: {i: g["sent"][j][1], j: net.decaps(s.host.dk, got[j][1][i])} for j in others}; g["k"] = {j: flow(32, "pair", did, v1, sorted(x.items())) for j, x in ss.items()}
            body = {(l, U): seal(x, l, U) for U, x in g["seeds"].items() for l in others if l not in U}
        elif k == 2: g["seeds"].update({U: seal(s.held(got[dealer[U]].get((i, U))), dealer[U], U) for U in held if dealer[U] != i}); body = {U: H("seed", did, v1, U, g["seeds"][U]) for U in held}
        elif k == 3: s.base(all(got[j].get(U) == got[i][U] for U in held for j in al if j not in U)); body = g["draw"]("coin")
        elif k == 4:
            s.held(all(g["round1"][j][0] == H("coin", did, j, g["round1"][j][1], got[j]) for j in al)); both = flow(96, "salt", did, v1, got); g["salt"], g["rho"] = both[:64], both[64:]; R = ring(r, g["rho"])
            img = R.image(sum((R.draw(r.gam, "piece", g["seeds"][U], g["salt"], U) + 512 >> 10 for U in held if dealer[U] == i), np.zeros(R.n1 + R.P, np.int64)))
            g["opening"] = (img + sum((1 if i < j else -1)*stream(Q, R.P, "mask", g["k"][j], g["salt"]) for j in others)) % Q, g["draw"]("commit")
            if s.claim: g["opening"] = s.claim(g["opening"])
            body = flow(64, "contribution", did, g["views"][4], i, g["opening"])
        elif k == 5: g["bound"], body = got, b""
        elif k == 6: body = g["opening"]
        else: return s.last(g, got, skip)
        s.runs[run] = g
        return s.entry(g, body)
    # ---- Table B ----
    def last(s, g, got, skip):
        r, i, h, d, v1 = g["row"], g["i"], s.host, g["desc"], g["views"][1]; R = ring(r, g["rho"])
        s.held(all(vec(x[0], (R.P,), Q) and g["bound"][j] == flow(64, "contribution", g["did"], g["views"][4], j, x) for j, x in got.items()))
        record = dict(rho=g["rho"], t=sum(x[0] for x in got.values()) % Q, salt=g["salt"], did=g["did"], openings=[H(x) for x in got.values()]); did, gid, kid = names(d, record, v1)
        blob = b"".join(g["seeds"][U] for U in layout(r, i)[2]); K, shown = s.key(d, r, i, record, v1, blob), {}
        if not (untested(r) or skip and not s.keeps("check by the row")):
            good, pairs, nu = checked(s.net, K); s.held(good); shown = dict(pairs=pairs) if s.keeps("one verdict") else dict(pairs=pairs, shifts=nu)
        mac = flow(64, "mac", h.seed, i, did, gid, v1, blob); mark = ("mark", H(g["first"]) if s.keeps("mark on the entry") else gid); cert = s.entry(g, b"", kid)[1]
        if d["way"] == "disk": s.need(mark=mark not in h.disk); s.act("mark first", lambda: h.disk.update({mark: 1}))
        def store(p):
            if h.takes and d["way"] == "disk" and p.keeps("lock at storing"): p.held(h.lock.setdefault(gid, p) is p)
            free = ("store", gid) not in h.disk and ("counts", gid) not in h.disk; p.need(ends_at_a_filed_key=free)
            if free: h.disk["store", gid] = wire(dict(desc=d, record=record, view=v1, box=xor(blob, flow(len(blob), "box", h.seed, mac)) + mac))
            if free and d["way"] == "disk": h.disk["counts", gid] = p.zero(K)
            if h.takes: p.take(p.key(d, r, i, record, v1, blob), True)
        h.copy = store; store(s); s.note(K, "certify")      # a play may run the rest of this step again in a copy of the process
        reply = dict(cert=cert, record=record, view=v1, **shown)
        if s.keeps("certification last") and s.later: s.waiting.append(reply); return "waits"      # a reply waits for a write that is still open
        return reply
    def key(s, d, r, i, record, view, blob):
        R, (_, gid, kid), (_, _, held, groups) = ring(r, record["rho"]), names(d, record, view), layout(r, i); seeds = dict(zip(held, (blob[a:a + 32] for a in range(0, len(blob), 32)))); salt = record["salt"]
        common = lambda G: [x for U, x in seeds.items() if not set(U) & set(G)]; x = {U: R.draw(r.gam, "piece", k, salt, U) for U, k in seeds.items()}; o = s.host.rows[d["row"]]; (w, m0), v = weights(o.T, o.N, o.gam, o.sizes), dict(r.sizes)
        est = {} if untested(r) else {G: R.draw(v[len(G)], "noise", H("noise key", G, common(G)), salt, G) + sum(y for U, y in x.items() if not set(U) & set(G)) for G in groups}
        return dict(desc=d, row=r, R=R, i=i, gid=gid, kid=kid, record=record, pk=R.public(record["t"]), seeds=seeds, x=x, est=est, w=w, m0=m0, rests={}, book=None, sure=False,
                    own=H("own", gid, i, common((i,))), pair={l: H("pair", gid, sorted((i, l)), common((i, l))) for l in range(1, r.N + 1) if l != i})
    def zero(s, K): R = K["R"]; return dict(att=0, res=0, U1=np.zeros(R.deg//2), U2=np.zeros((R.rows, R.deg, R.deg)), top=0.0)
    def take(s, K, stored=False, name=None):
        gid, d = name or K["gid"], K["desc"]; s.need(once=gid not in s.taken); s.taken.add(gid); old = s.keys.get(gid, K)
        book = wire(s.host.disk.get(("counts", gid))) if d["way"] == "disk" and (not stored or s.keeps("counts from the disk")) else s.zero(K)
        if book: old["book"] = dict(book, open=0, amounts=[0]*4, since=s.clock() if s.keeps("from the take-up") else d["start"])      # a state keeps the book on which it opened
        s.keys[gid] = old
    @step("gid")
    def load(s, gid):
        h = s.host; x = wire(s.held(h.disk.get(("store", gid)))); r, i = s.read(x["desc"], False); did, formed, _ = names(x["desc"], x["record"], x["view"]); mac = x["box"][-64:]
        blob = xor(x["box"][:-64], flow(len(x["box"]) - 64, "box", h.seed, mac)); s.need(gid_formed=formed == gid); s.held(mac == flow(64, "mac", h.seed, i, did, formed, x["view"], blob))
        if x["desc"]["way"] == "disk": s.held(h.lock.setdefault(gid, s) is s)
        s.take(s.key(x["desc"], r, i, x["record"], x["view"], blob), name=gid); return True
    @step("gid", "certs")
    def certified(s, gid, certs):
        K = s.held(s.keys.get(gid)); L = K["desc"]["list"]; s.held(strings(certs, len(L), 32))
        s.need(certifications=all(s.net.valid(vk, x, "entry", K["record"]["did"], K["kid"], 8, j, b"") for j, ((vk, _), x) in enumerate(zip(L, certs), 1))); K["sure"] = True; return True
    @step("gid")
    def erase(s, gid):
        d = s.host.disk; s.keys.pop(gid, None); [d.pop((x, gid), None) for x in ("store", "counts")]
        if not s.keeps("marks for good"): [d.pop(k) for k in list(d) if k[0] == "mark"]
        return True
    def amounts(s, K, b):
        d = K["desc"]
        if d["way"] == "disk": return K["row"].bounds
        if s.net.now + s.net.ahead <= d["end"] or not s.keeps("end date"): b["amounts"] = [max(a, x*(s.clock() - b["since"])) for a, x in zip(b["amounts"], d["rates"])]
        return b["amounts"]
    def clock(s): return s.net.now + (0 if s.keeps("monotone clock") else s.net.ahead)
    def write(s, K, b):
        if K["desc"]["way"] == "disk": s.host.disk["counts", K["gid"]] = wire({k: b[k] for k in ("att", "res", "U1", "U2", "top")})
    # ---- Table C ----
    @step("gid")
    def commit(s, gid):
        K = s.held(s.keys.get(gid)); s.held(K["sure"]); R, i, name, gid = K["R"], K["i"], gid, K["gid"]; tk = flow(64, "token", K["own"], gid, i, s.fresh(48)); sd = flow(48, "seed", 1, tk), flow(48, "seed", 2, tk)
        st = dict(R.nonce(tk), gid=name, tk=tk, sd=sd, pair=(commitment(1, gid, i, sd[0]), commitment(2, gid, i, sd[1])), at="open", slots=set(), sent=0, gone=set()); s.states[st["pair"][0]] = st
        return dict(pair=st["pair"], sw=(st["k"] + pads(R, 1, gid, i, sd[0]) + R.n*pads(R, 2, gid, i, sd[1])[0]) % (16*R.n))
    def on(s, cm, at, f, *a):
        """A step uses its state up. A refusal erases it and closes its slots."""
        st = s.held(s.states.pop(cm, None))
        try: s.held(st["at"] == at); K = s.held(s.keys.get(st["gid"])); out = f(st, K, K["R"], K["row"], *a)
        except Refused: s.close(st); raise
        s.states[cm] = st; return out
    def close(s, st):
        if "book" in st: st["book"]["open"] -= len(st["slots"]); st["slots"] = set()
    @step("cm")
    def expire(s, cm): s.close(s.states.pop(cm, {})); return True
    @step("cm", "S", "pairs", "total")
    def open(s, cm, S, pairs, total): return s.on(cm, "open", s._open, S, pairs, total)
    def _open(s, st, K, R, r, S, pairs, total):
        i, (p1, p2) = K["i"], R.slot(); s.held(numbers(S, 1, r.N) and len(S) == r.T == len(pairs) and rising(S) and i in S and all(strings(x, 2, 64) for x in pairs) and tuple(pairs[S.index(i)]) == st["pair"] and vec(total, (r.K, R.P), 16*R.n))
        b = s.held(K["book"]); a = s.amounts(K, b); s.base(b["att"] + r.K <= a[0]); s.need(ledger=(b["U1"] + (b["open"] + r.ns)*p1 <= a[2]).all() and b["top"] + (b["open"] + r.ns)*p2 <= a[3])
        b["att"] += r.K; b["open"] += r.ns; s.write(K, b); st.update(book=b, slots=set(range(r.ns)), S=S, pairs=pairs, total=total, vw=flow(64, "view", K["gid"], S, pairs, total), at="refine"); s.note(K, "open")
        return st["sd"][0]
    @step("cm", "sds", "named")
    def refine(s, cm, sds, named): return s.on(cm, "refine", s._refine, sds, named)
    def _refine(s, st, K, R, r, sds, named):
        S, gid = st["S"], K["gid"]; s.held(strings(sds, r.T, 48) and len(named) == r.K and all(e is None or numbers((e,), 0, R.J - 1) for e in named) and all(commitment(1, gid, l, x) == p[0] for l, x, p in zip(S, sds, st["pairs"])))
        low, pad, out = lows(R, gid, S, st["total"], sds), pads(R, 2, gid, K["i"], st["sd"][1])[1], {}; ties = order(R, st["vw"], sds, s.host.words if s.net.part("order from the row", 1) is None else r.words)
        sets = [None if e is None else R.places(low[j], e, ties[j]) for j, e in enumerate(named)]
        for j, I in enumerate(sets):
            keep, x = (False, 0) if I is None else R.finer(st, j, I)
            if keep or s.corrupt and I is not None: out[j] = (x + pad[j]) % R.nd
        st.update(low=low, sets=sets, named=named, kept=set(out), vw=flow(64, "view2", st["vw"], sds, named), at="reveal"); s.note(K, "refine", sets=sets)
        return out
    @step("cm", "ctx", "msg", "live", "fine")
    def reveal(s, cm, ctx, msg, live, fine): return s.on(cm, "reveal", s._reveal, ctx, msg, live, fine)
    def _reveal(s, st, K, R, r, ctx, msg, live, fine):
        s.held(type(ctx) is type(msg) is bytes and len(ctx) < 256 and numbers(live, 0, r.K - 1) and rising(live) and set(live) <= st["kept"] and vec(fine, (len(live), R.nb), R.nd)); s.base((K["gid"], ctx, msg) in s.host.approved)
        mu = digest(K["pk"], ctx, msg); st.update(mu=mu, live=live, fine=fine, vw=flow(64, "view3", st["vw"], mu, live, fine), at="sign"); s.note(K, "reveal", msg=(ctx, msg), vw=st["vw"])
        return dict(sd=st["sd"][1], tags={l: tag(s.net, K["pair"][l], st["vw"], K["i"], l) for l in st["S"] if l != K["i"]})
    @step("cm", "sds", "tags", "form?")
    def sign(s, cm, sds, tags, form=None): return s.on(cm, "sign", s._sign, sds, tags, form)
    def _sign(s, st, K, R, r, sds, tags, form=None):
        S, vw, i = st["S"], st["vw"], K["i"]; others = [l for l in S if l != i]; s.held(strings(sds, r.T, 48) and strings(tags, r.T - 1, 32))
        s.need(high_seeds=all(commitment(2, K["gid"], l, x) == p[1] for l, x, p in zip(S, sds, st["pairs"])), tags=all(x == tag(s.net, K["pair"][l], vw, l, i) for l, x in zip(others, tags)))
        ch, flags = challenges(R, K["gid"], S, st["mu"], st["low"], st["sets"], st["named"], st["live"], st["fine"], sds), set(); bare = untested(r) or form == "no test" and not s.keeps("form from the row") or s.corrupt
        if not bare and S not in K["rests"]: K["rests"][S] = rest(K, S)
        for j, (_, _, c) in ch.items():
            first, peak = R.filters(c)
            if not (first or not s.keeps("first filter")) or not (peak or not s.keeps("peak")): continue
            v, var, y = (0, 1, 0) if bare else (R.shift(c, K["rests"][S]), R.var(st["sets"][j]), np.concatenate([st["y"][j], st["err"][j]]))
            if bare or log(np.random.default_rng(num(H("coin", st["tk"], j))).random()) <= -(y*v/var).sum() - (v*v/var).sum()/2 - log(r.M): flags.add(j)
        st.update(ch=ch, flags=flags, at="respond"); s.note(K, "sign", vw=vw, S=S)
        return tuple(sorted(flags))
    @step("cm", "js")
    def respond(s, cm, js): return s.on(cm, "respond", s._respond, js)
    def _respond(s, st, K, R, r, js):
        b, i, S, out = st["book"], K["i"], st["S"], []; s.held(numbers(js, 0, r.K - 1) and len(js) > 0 and rising(js) and set(js) <= st["flags"] - st["gone"]); used = {j % r.ns for j in js}
        s.need(slots=len(used) == len(js) and used <= st["slots"], four=st["sent"] + len(js) <= 4); s.base(b["res"] + len(js) <= s.amounts(K, b)[1])
        b["res"] += len(js); b["open"] -= len(used & st["slots"]); st["slots"] -= used; st["sent"] += len(js); st["gone"] |= {j for j in range(r.K) if j % r.ns in used} if s.keeps("erase attempts") else set()
        for j in js:
            (_, ct, c), I = st["ch"][j], st["sets"][j]
            if any(r.ups) and s.keeps("charge"): (u1, u2), (a1, a2) = R.charge(I, c), (1, 1) if s.keeps("one unit") else r.ups; b["U1"] += a1*a1*u1; b["U2"] += a2*a2*u2; b["top"] = float(np.linalg.eigvalsh(b["U2"])[:, -1].max())
            out.append((st["y"][j] + R.times(c, answer(K, S)[:R.n1]) + sum((1 if i < l else -1)*mask(s.net, R, K["pair"][l], st["vw"], j, ct, c) for l in S if l != i)) % MOD)
            s.note(K, "respond", I=I, c=c, ct=ct, state=st["pair"][0], S=S)
        s.write(K, b)
        return out
    @step("cm", "sds", "tags", "js")
    def both(s, cm, sds, tags, js):
        """Sign and a first Respond in one request, on a row with no test."""
        return s.on(cm, "sign", lambda st, K, R, r: (s.held(untested(r)), s._sign(st, K, R, r, sds, tags), s._respond(st, K, R, r, js))[2])
