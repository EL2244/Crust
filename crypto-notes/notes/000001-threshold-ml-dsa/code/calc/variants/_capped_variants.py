"""Parties and a coordinator for the variants of Rime under two counts. Steps take messages and make the tests of the tables in proofs/rime-capped.md (section 6) and proofs/rime-capped-levers.md.

Named rules can be dropped. The tests (C0) to (C8) of the base, and tests of form, length and range, have no name here and always run, but for four named parts: the four responses of (C8), the ledger of (C2) at M = 1,
and the bound and the places of (C4) on a basis. The bounds k <= G and k (M - 1) > 1 have no name either. A state holds the counts of its key, and only Respond tests that they list its slots. Key generation is ideal but for the key check, (V1) and the counts at zero.
"""
from copy import deepcopy
from math import floor

from _capped_variants_ring import *
from _inputs_kit import H, Net, Party, Refused, rising, step

ROWS, DATA = {}, {}
def on(net, rule): net.met.add(rule); return rule not in net.drop
def must(x):
    if not x: raise Refused("base")
def ints(x, shape, lo, hi): return isinstance(x, np.ndarray) and x.dtype == np.int64 and x.shape == shape and (x.size == 0 or lo <= x.min() and x.max() < hi)


class World(Net):
    """now is the true time. shown holds what timing shows, and truth what only a judge reads."""
    def __init__(n, seed=0, drop=()): super().__init__(seed, drop); n.now, n.shown, n.truth = 0, [], []


@lru_cache(256)
def _pads(name, gid, l, sd, high, closed):
    r = ROWS[name]; K, n2 = r.K, r.R.n2
    if high: top = digits(16, K*n2, "top", gid, l, sd).reshape(K, n2); top[:, r.W] *= closed; return H("high", gid, l, sd), r.L*top, digits(r.Lpp, K*r.count, "fine", gid, l, sd).reshape(K, -1)
    p = digits(r.L, K*n2, "low", gid, l, sd).reshape(K, n2); p[:, r.W] = 0 if closed else r.L*digits(16, K*len(r.W), "open", gid, l, sd).reshape(K, -1); return H("low", gid, l, sd), p
def pads(net, r, gid, l, sd, high): return _pads(r.name, gid, l, sd, high, not r.basis or on(net, "closed on W"))


class Public:
    """What parties and the coordinator compute from the record, the row and a file."""
    def __init__(v, net, rec, r, file=None): v.net, v.rec, v.r, v.file, v.A = net, rec, r, file, r.R.matrix(rec["rho"]); v.less = (sum(rec["ts"]) % r.R.q if r.less == "t" else rec["t1"] << r.R.d)*r.fixed
    def offset(v, e, less=None):
        r, n = v.r, v.r.R.n
        if r.basis: h = 2*r.half; a, b, w = e % h, e//h, v.file["u"]; u = v.file["u0"] + (-1)**(a % 2)*w[a//2] + (-1)**(b % 2)*w[r.half + b//2]
        else:
            u = np.zeros(r.R.n1, np.int64); u[e % n] += 1 - 2*(e//n % 2); b = e//(2*n); u[(n if r.R.l > 1 else 0) + b % n] += 1 - 2*(b//n % 2)
        return u, (v.A.mul(u) - (v.less if less is None else less)) % r.R.q
    def table(v):
        key = ("table", v.r.name, v.rec["pk"], v.file and H(v.file["u0"], v.file["u"]))
        if key not in DATA: DATA[key] = np.stack([((v.offset(e)[1][v.r.free] + v.r.dA//2)//v.r.dA % v.r.L).astype(np.uint8) for e in range(v.r.J)])
        return DATA[key]
    def steer(v, low): return int(best((low[v.r.free] % v.r.L).astype(np.uint8), v.table(), np.tile(v.r.score, 2).astype(np.int32))[0])
    def places(v, low, e, vw, sds, j, bits=None):
        """None if the attempt is dropped, else its set."""
        r = v.r; b = (low + (v.offset(e)[1] + r.dA//2)//r.dA) % r.L; scored = r.free if not r.basis or on(v.net, "scores off W") else np.arange(r.R.n2)
        if r.score[b[scored]].sum() > (r.S0 if not r.basis or on(v.net, "bound for the other places") else r.S0all): return None
        bits = r.bits if bits is None else bits; key = r.far[b] + np.floor(uni(r.R.n2, "order", vw, sds, j)*2.0**min(bits, 44))/2.0**min(bits, 44)
        if r.basis and on(v.net, "sets off W"): key[r.W] = 1 << 20
        key = key.reshape(r.R.k, -1); o = np.argsort(key, 1, kind="stable")
        if any(y[x[m - 1]] == y[x[m]] for x, y, m in zip(o, key, r.ms) if m) and (r.bits == 128 or on(v.net, "tie drops")): return None
        return np.sort(np.concatenate([r.R.n*a + x[:m] for a, (x, m) in enumerate(zip(o, r.ms))]))
    def point(v, index, fine, I, o): r = v.r; a = index*r.dA + o; a[I] += r.dB*centre(fine, r.Lpp)[:len(I)]; return a % (r.R.q - 1)
    def short(v, c): c = c.copy(); c[0] -= v.r.fixed; return c
    def passes(v, c):
        r = v.r
        if r.M == 1 and not on(v.net, "filters stay"): return True
        return r.passes(v.short(c) if not r.fixed or on(v.net, "filters read c - 1") else c)
    def candidates(v, a, I, mu, handed=None):
        """The first g fit candidates as (score, number, w1, value, challenge), or fewer."""
        r, G, out = v.r, v.r.R.cell, []; w0, x = (a + G//2 - 1)//G % 16, (a + G//2 - 1) % G - (G//2 - 1); near = I[np.argsort(-abs(2*x[I] - 1), kind="stable")[:r.nf]]; up = np.where(x > 0, 1, -1)
        for n in range(len(handed) if handed is not None else 1 << len(near)):
            w1, at = w0.copy(), near[[b for b in range(len(near)) if n >> b & 1]] if handed is None else near[:0]; w1[at] = (w1[at] + up[at]) % 16; w1 = w1 if handed is None else handed[n]
            ct = r.R.hashed(mu, w1); c = r.R.ball(ct); first = (0, n, w1, ct, c) if n == 0 else first
            if r.fixed and c[0] != 1 or not v.passes(c): continue
            y, s = x + r.R.times(v.short(c) if r.less == "t1" else c, v.rec["t0"]), np.sqrt(r.T*r.sigma(I)[r.R.n1:]); y[at] -= G*up[at]
            out.append(((ndtr((y - G/2)/s) + ndtr((-y - G/2)/s)).sum() if r.pick[0] > 1 else 0, n, w1, ct, c))
            if len(out) == r.pick[0]: break
        if r.nf and len(out) < r.pick[0] and not on(v.net, "too few fit") and v.passes(first[4]): out = [first]*r.pick[0]
        return out
    def rank(v, vw, mu, sds, j): part = lambda rule, x: x if on(v.net, rule) else 0; return int(uni(1, "pick", part("view in the pick", vw), part("mu in the pick", mu), part("seeds in the pick", sds), part("j in the pick", j))[0]*v.r.pick[1]) if v.r.pick[1] > 1 else 0
    def choose(v, got, u): return sorted(got, key=lambda y: y[:2])[u] if len(got) == v.r.pick[0] else None
    def admits(v, I, c):
        r = v.r
        if r.every and not on(v.net, "admission stays"): return True
        return r.omega(I, v.short(c) if not r.fixed or on(v.net, "Omega reads c - 1") else c) <= r.Om0


class Host:
    def __init__(h, net, i, corrupt=False): h.net, h.i, h.corrupt, h.box, h.counts, h.marks, h.approved = net, i, corrupt, {}, {}, set(), set()


class Proc(Party):
    def __init__(s, h): super().__init__(h.net, h.i, h.corrupt); s.h, s.i, s.keys, s.files, s.states = h, h.i, {}, {}, {}
    def draw(s, r, key, a): return piece(r, [flow(32, "F", key, "piece", a, x) for x in range(r.R.n1 + r.R.n2)])
    def check(s, r, key, a, x):
        if r.M == 1: return True
        if (np.repeat(r.th, [r.R.n1, r.R.n2])*(x/1024.)**2).sum() > r.norms: return False
        hits = np.zeros(len(r.nu2), int)
        for t in range(r.nc):
            b = flow(32, "F", key, "check" if not r.every or s.keeps("purpose of the check") else "piece", a, t); r.every and s.net.shown.append(("pair", a, t, b))
            I, c = r.pair(b, None if not r.fixed or s.keeps("check reads c - 1") else 0, not r.basis or s.keeps("check draws off W"), r.fixed or r.pick[0] == 1 or s.keeps("check draws fit"))
            if c is None: hits += s.keeps("short sample counts"); continue
            if not r.passes(c) or not r.every and r.omega(I, c, None if not r.basis or s.keeps("one Omega") else r.va) > r.Om0: continue
            e = r.energy(x, I, c); hits += e > np.array(r.nu2); r.every and not s.keeps("shifts hidden") and s.net.shown.append(("shift", a, t, e))
        last = r.counts.index(0) + s.keeps("level of count 0") if r.every else len(hits)
        return all(h <= c for h, c in zip(hits[:last], r.counts))
    def make(s, r):
        key = s.fresh()
        for a in range(64):
            x = s.draw(r, key, a)
            if s.check(r, key, a, x): return key, a, x
    @step("rec", "key", "a")
    def certify(s, rec, key, a):
        r = ROWS[rec["row"]]
        s.need(start_has_passed=rec["way"] == "disk" or rec["start"] <= s.net.now, start_before_end=rec["way"] == "disk" or rec["start"] < rec["end"], ratio=r.pick[0]/r.pick[1] <= r.M)
        must(r.pick[1] == r.pick[0] or r.pick[1] < r.pick[0] and r.pick[1]*(r.M - 1) > 1); gid = H("gid", rec); s.h.box[gid] = deepcopy((rec, key, a)); at = gid if s.keeps("counts for each key") else None
        if rec["way"] == "disk" and at not in s.h.counts: s.h.counts[at] = s.zero(r)
        return gid
    def zero(s, r): return dict(att=0, res=0, U=np.zeros(r.R.n//2), top=0.0, mark=0, mats=0.0, terms=0, folded=0, pairs=[])
    def loads(s, r, c):
        """The tests of a load that tie the ledger to the count of responses."""
        if not r.ups[1] and s.keeps("load at zero"): return not (c["pairs"] or c["folded"] or c["top"] or c["mark"]) and (r.ups[0] or not c["U"].any())
        n, terms, sizes = c["res"] - len(c["pairs"]), r.R.tau - (r.fixed and s.keeps("load reads c - 1")), r.ms if not r.basis or s.keeps("load reads m_rho") else [r.m]*r.R.k
        return n >= 0 and (c["folded"] == 0) == (n == 0) and c["terms"] == terms*n and all((np.bincount(I[I < r.R.n2]//r.R.n, minlength=r.R.k) == sizes).all() for I, _ in c["pairs"])
    def fold(s, K): n, r = K.n, K.row; n["mats"] = n["mats"] + sum(r.charge(*x)[1] for x in n["pairs"]); n["terms"] += sum(int(c @ c) for _, c in n["pairs"]); n["folded"] += len(n["pairs"]); n["pairs"] = []
    @step("gid")
    def recover(s, gid):
        must(gid in s.h.box and gid not in s.keys); rec, key, a = s.h.box[gid]; r = ROWS[rec["row"]]; at = gid if s.keeps("counts for each key") else None
        s.keys[gid] = SimpleNamespace(rec=rec, row=r, x=s.draw(r, key, a), at=at, n=deepcopy(s.h.counts.get(at)) if rec["way"] == "disk" else s.zero(r), open={}, since=s.net.now, most=[0]*4)
        K = s.keys[gid]; K.n = K.n if K.n and s.loads(r, K.n) else None; return True
    def amounts(s, K):
        r, rec = K.row, K.rec; bounds = [r.Qa, r.Q, *r.Pi]
        if rec["way"] == "disk": return bounds
        span, part = rec["end"] - rec["start"], s.net.now - K.since
        if s.net.now <= rec["end"] and span > 0:
            f = (lambda b: b//span*part) if not s.keeps("the amount is rounded") else (lambda b: b*part//span) if s.keeps("rounded down") else lambda b: -(-b*part//span)
            unit = 2.0**-40 if not r.eta or s.keeps("unit of the budgets") else 1
            K.most = [max(a, f(b) if type(b) is int else floor(b/unit*part/span)*unit) for a, b in zip(K.most, bounds)]
        return K.most
    def holds(s, K, more):
        r, n, (_, _, P1, P2) = K.row, K.n, s.amounts(K); o = sum(map(len, K.open.values())) + more
        if not r.eta or r.M == 1 and not s.keeps("ledger stays"): return True
        if n["top"] + o*r.p[1] > P2 and n["mark"] < n["res"] and r.ups[1]: s.fold(K); n["top"], n["mark"] = max(np.linalg.eigvalsh(x)[-1] for x in n["mats"])*(1 + 1e-9), n["res"]
        return n["U"].max() + o*r.p[0] <= P1 and n["top"] + o*r.p[1] <= P2
    def write(s, K): K.rec["way"] == "disk" and s.h.counts.__setitem__(K.at, deepcopy(K.n))
    def unpack(s, K, file):
        r, Y = K.row, file.get("Y"); must(file.keys() == {"Y", "B", "u0", "u"} and isinstance(Y, np.ndarray) and ints(Y, (len(Y),), 0, r.R.n1) and len(Y) + len(r.W) <= 512); d = len(Y) + len(r.W)
        must(ints(file["B"], (d, d), -2**31, 2**31) and ints(file["u0"], (r.R.n1,), -2**31, 2**31) and ints(file["u"], (2*r.half, r.R.n1), -2**31, 2**31)); at = (r.name, K.rec["rho"], H(Y, file["B"]))
        if at not in DATA: DATA[at] = Lattice(r, r.R.matrix(K.rec["rho"]), Y).data(file["B"])
        return SimpleNamespace(**vars(DATA[at]), file=file)
    @step("gid", "file", "fd?", "data?")
    def install(s, gid, file, fd=None, data=None):
        K = s.keys.get(gid); must(K and K.row.basis); F = s.unpack(K, file)
        if s.keeps("install again") or gid not in s.h.marks:
            lo, hi = (F.lo, F.hi) if s.keeps("outward rounding") else (F.size, F.size)
            s.need(Y_rises=rising(file["Y"]), rows_in_the_lattice=F.member, determinant_above=lo > log(.5), determinant_below=hi < log(1.5), floor=F.keep >= log(.06), lowered_floor=F.low >= -8*log(2),
                   columns=F.cols <= 2**36, coefficients=F.mu <= 2**8, least_length=F.least >= 2.0**-20, greatest_length=F.most <= 4)
        if not s.keeps("own data") and data: vars(F).update(data)
        F.fd = H("file", gid, file) if s.keeps("name formed") or fd is None else fd; s.files[gid, F.fd] = F; s.h.marks.add(gid); return F.fd
    def filed(s, gid, fd): return s.files.get((gid, fd)) or not s.keeps("file of this key") and next((F for (_, x), F in s.files.items() if x == fd), None)
    def nonce(s, K, r, F, tk, j):
        R, A = r.R, r.R.matrix(K.rec["rho"]); k, g, n = np.zeros(R.n2, np.int64), np.zeros(len(r.free), np.int64), np.zeros(R.n2)
        for a in range(1024):
            y, keep = np.rint(r.s1*ndtri(uni(R.n1, "draw", tk, "first", j, a))).astype(np.int64), 1.0
            if r.basis:
                Y, B = F.file["Y"], F.file["B"]; y[Y] = 0; p = centre(-16*A.mul(y)[r.W], R.q); u = uni(len(B), "draw", tk, "basis", j, a) if s.keeps("purpose of the sampler") else uni(len(B), "draw", tk, "first", j, a)
                x, keep = klein(F.L, along(p.astype(float), F.to), F.top, u, ndtri(u)); v = mix(x, B); np.add.at(y, Y, v[:len(Y)]); E = v[len(Y):] + p; keep = keep if s.keeps("normalisers in the chance") else 1.0
                k[r.W], n[r.W] = r.L*(E % 16), E/16 if s.keeps("E over 16") else E >> 4; s.keeps("centres hidden") or s.net.shown.append(("centre", j, p))
            im = A.mul(y); kf = k[r.free]; out = rounded(im[r.free].astype(float), r.va, r.dA, R.q, r.mostA, uni(len(r.free), "draw", tk, "coarse", j, a), r.whole, kf, g)
            if r.whole and not s.keeps("a failed place ends the draw"): out = 1.0
            if uni(1, "draw", tk, "coin", j, a)[0] < keep*out: k[r.free], n[r.free] = kf, g - im[r.free]; s.net.shown.append(("draws", j, a + 1)); return y, im, k, n
        raise Refused("draws")
    @step("gid", "fd?", "file?", "form?")
    def commit(s, gid, fd=None, file=None, form=None):
        K = s.keys.get(gid); must(K); r = K.row if s.keeps("form from the row") or form is None else ROWS[form]; F = None
        if r.basis:
            F = s.filed(gid, fd)
            if not s.keeps("file installed") and file: F = s.unpack(K, file); F.fd = fd
            s.need(file_installed=F)
        tk = H("token", gid, s.i, s.fresh(48)); sd = flow(96, "seeds", tk); sd = sd[:48], sd[48:]; y, im, k, n = map(np.stack, zip(*[s.nonce(K, r, F, tk, j) for j in range(r.K)]))
        (cm, p), (cm2, top, _) = pads(s.net, r, gid, s.i, sd[0], 0), pads(s.net, r, gid, s.i, sd[1], 1)
        s.states[cm] = SimpleNamespace(gid=gid, K=K, r=r, F=F, tk=tk, sd=sd, pair=(cm, cm2), y=y, im=im, k=k, n=n, stage="open", left=4)
        return dict(pair=(cm, cm2), v=(k + p + top) % (16*r.L))
    def take(s, cm, stage):
        S = s.states.pop(cm, None)
        if S and S.stage != stage: S.K.open.pop(cm, None)
        must(S and S.stage == stage); return S
    def guard(f):
        def run(s, cm, **m):
            S = s.take(cm, f.__name__)
            try: out = f(s, S, **m)
            except Refused: S.K.open.pop(cm, None); raise
            s.states[cm] = S; return out
        run.__name__ = f.__name__; return run
    def later(s, S, fd, rule):
        F = S.F
        if S.r.basis and not s.keeps(rule) and fd: F = s.filed(S.gid, fd); must(F)
        elif S.r.basis and not s.keeps("the state keeps the file"): F = s.filed(S.gid, F.fd); must(F)
        return Public(s.net, S.K.rec, S.r, F and F.file)
    @step("cm", "pairs", "sums")
    @guard
    def open(s, S, pairs, sums):
        r, K = S.r, S.K; must(len(pairs) == r.T and pairs[s.i] == S.pair and ints(sums, (r.K, r.R.n2), 0, 16*r.L) and not (sums[:, r.W] % r.L).any())
        must(K.n and K.n["att"] + r.K <= s.amounts(K)[0] and s.holds(K, r.ns)); K.n["att"] += r.K; K.open[S.pair[0]] = set(range(r.ns)) if r.eta or s.keeps("slots at zero") else set(); s.write(K)
        S.pairs, S.sums, S.vw, S.stage = pairs, sums, H("view", S.gid, pairs, sums, S.F.fd if r.basis and s.keeps("file in the view") else 0), "refine"; s.net.truth.append(("open", s.i, S.gid, r.K)); return S.sd[0]
    @step("cm", "sds", "named", "fd?", "bits?")
    @guard
    def refine(s, S, sds, named, fd=None, bits=None):
        r = S.r; must(len(sds) == r.T and len(named) == r.K and all(e is None or type(e) is int and 0 <= e < r.J for e in named)); got = [pads(s.net, r, S.gid, l, x, 0) for l, x in enumerate(sds)]
        must(all(x[0] == y[0] for x, y in zip(got, S.pairs))); v = s.later(S, fd, "file of the state at Refine"); S.low, S.named, S.sets, out = (S.sums - sum(x[1] for x in got)) % (16*r.L), named, {}, {}
        for j, e in enumerate(named):
            I = v.places(S.low[j], e, S.vw, sds, j, None if r.bits == 128 or s.keeps("length of keys from the row") else bits) if e is not None else None if s.keeps("none is dropped") else np.zeros(0, np.int64)
            if I is None: continue
            k, g = np.zeros(len(I), np.int64), np.zeros(len(I), np.int64); at = S.im[j][I] + S.n[j][I]*r.vb/r.va
            res = rounded(at, r.fine(0), r.dB, r.R.q, r.mostB, uni(len(I), "draw", S.tk, *(("fine", j) if s.keeps("purpose of the fine draw") else ("coarse", j, 0))), r.whole, k, g)
            if uni(1, "draw", S.tk, "keep", j)[0] < res or r.whole and not s.keeps("a failed place drops the attempt"):
                d = np.zeros(r.count, np.int64); d[:len(I)] = np.rint((g - S.im[j][I] - S.n[j][I])/r.dB); S.n[j][I], S.sets[j], out[j] = g - S.im[j][I], I, (d + pads(s.net, r, S.gid, s.i, S.sd[1], 1)[2][j]) % r.Lpp
        S.stage = "reveal"; return out
    @step("cm", "ctx", "msg", "live")
    @guard
    def reveal(s, S, ctx, msg, live):
        must(live.keys() <= S.sets.keys() and all(ints(x, (S.r.count,), 0, S.r.Lpp) for x in live.values()) and (S.gid, ctx, msg) in s.h.approved and len(ctx) < 256)
        S.mu, S.live, S.stage = ML.message_hash(S.K.rec["pk"], ctx, msg), live, "sign"; return S.sd[1]
    @step("cm", "sds", "fd?", "t?", "cands?", "picks?")
    @guard
    def sign(s, S, sds, fd=None, t=None, cands=None, picks=None):
        r = S.r; must(len(sds) == r.T); got = [pads(s.net, r, S.gid, l, x, 1) for l, x in enumerate(sds)]; must(all(x[0] == y[1] for x, y in zip(got, S.pairs))); v = s.later(S, fd, "file of the state at Sign"); S.fit, S.ch, S.flags = {}, {}, set()
        for j in sorted(S.live):
            I, t_ = S.sets[j], None if not r.fixed or s.keeps("t from the record") or t is None else t[j]; o = v.offset(S.named[j], t_)[1] if S.named[j] is not None else -v.less % r.R.q
            a = v.point((S.low[j] - sum(x[1][j] for x in got)) % (16*r.L), S.live[j] - sum(x[2][j] for x in got), I, o); S.fit[j] = v.candidates(a, I, S.mu, None if not r.nf or s.keeps("candidates formed") or cands is None else cands[j])
            u = v.rank(S.vw, S.mu, sds, j) if r.pick[1] == 1 or s.keeps("pick formed") or picks is None else picks[j] % r.pick[1]; x = v.choose(S.fit[j], u); s.net.truth.append(("pick", s.i, S.gid, u, x and x[3]))
            if not x or not v.admits(I, x[4]): continue
            c = v.short(x[4]) if not r.fixed or s.keeps("test reads c - 1") else x[4]; w = 1/r.sigma(I, None if not r.basis or s.keeps("test reads V_W") else r.va); sh = (1 - r.u)*r.R.times(c, S.K.x)/1024
            coin = uni(1, "draw", S.tk, *(("flag", j) if s.keeps("purpose of the flag") else ("coin", j, 0)))[0]; S.ch[j] = x
            if log(coin) <= -(np.concatenate([S.y[j], S.n[j]])*sh*w).sum() - (sh*sh*w).sum()/2 - log(r.M): S.flags.add(j)
        S.v, S.stage = v, "respond"; return set(S.flags)
    @step("cm", "js", "form?", "cand?")
    @guard
    def respond(s, S, js, form=None, cand=None):
        r, K = S.r, S.K; slots, o = [j % r.ns for j in js], K.open.get(S.pair[0], set()); out = []
        must(js and rising(js) and set(js) <= S.flags and len(set(slots)) == len(js) and set(slots) <= o and K.n and K.n["res"] + len(js) <= s.amounts(K)[1])
        r.ns > 4 and s.need(four_responses=len(js) <= S.left); K.n["res"] += len(js); S.left -= len(js)
        for j in js:
            x = S.ch[j] if r.pick[0] == 1 or s.keeps("pick kept") or cand is None else S.fit[j][cand % len(S.fit[j])]; c = S.v.short(x[4]) if not r.fixed or s.keeps("form kept to Respond") or form is None else x[4]
            paid = S.v.short(x[4]) if not r.fixed or s.keeps("ledger reads c - 1") else x[4]
            if r.eta: K.n["U"] = K.n["U"] + r.ups[0]**2*r.R.spectrum(paid)/r.v1
            if r.ups[1]: len(K.n["pairs"]) < 3 or s.fold(K); K.n["top"] += r.eta*r.p[1]; K.n["pairs"].append((S.sets[j], paid))
            out.append(S.y[j] + r.R.times(c, K.x[:r.R.n1] >> 10)); s.net.truth.append(("release", s.i, S.gid, S.sets[j], c, x[3], S.n[j].copy(), x[4]))
        o -= set(slots); S.flags = {j for j in S.flags if j % r.ns not in slots}; s.write(K); return out
    @step("cm")
    def expire(s, cm): S = s.states.pop(cm, None); S and S.K.open.pop(cm, None); return True


def born(net, name, lone=False, way="disk", start=0, end=1000, hosts=None, procs=None):
    """Ideal key generation. If lone, party 0 is honest and the others are corrupt, with key parts at zero."""
    r = ROWS[name]; R = r.R; hosts = hosts or [Host(net, i) for i in range(1 if lone else r.T)]; P = procs or [Proc(h) for h in hosts]; rho = net.rng.bytes(32) if not R.full or procs else r.rho; A = R.matrix(rho); made = [p.make(r) for p in P]
    if None in made: return None
    ts = [(A.mul(x[:R.n1] >> 10) + (x[R.n1:] >> 10)) % R.q for _, _, x in made]; t = sum(ts) % R.q; t1, t0, pk = R.public(rho, t); rec = dict(row=name, way=way, start=start, end=end, rho=rho, ts=ts, t=t, t1=t1, t0=t0, pk=pk, salt=net.rng.bytes(8))
    gid = [p.certify(rec=rec, key=k, a=a) for p, (k, a, _) in zip(P, made)][0]
    if gid: [p.recover(gid=gid) for p in P]; return SimpleNamespace(net=net, r=r, rec=rec, gid=gid, hosts=hosts, P=P, A=A, x=[x for _, _, x in made], made=made)
def restart(W, i=0): W.P[i] = Proc(W.hosts[i]); return W.P[i].recover(gid=W.gid)
def approve(W, msg, ctx=b""): [h.approved.add((W.gid, ctx, msg)) for h in W.hosts]


class Run:
    """A session as a coordinator drives it. Places with no process are corrupt parties with points at zero. more maps a step to further fields of its requests."""
    def __init__(u, W, file=None, fd=None, row=None, **more):
        r = u.r = row or W.r; u.W, u.more, u.v, u.ok = W, more, Public(W.net, W.rec, r, file), True; u.fd = fd or file and H("file", W.gid, file); u.real = len(W.P); u.own = [(W.net.rng.bytes(48), W.net.rng.bytes(48)) for _ in range(u.real, r.T)]
        u.com = u.ask("commit", gid=W.gid, **({"fd": u.fd} if r.basis else {}))
        if u.ok:
            for l, (a, b) in enumerate(u.own, u.real): x, y = u.pad(l, a, 0), u.pad(l, b, 1); u.com.append(dict(pair=(x[0], y[0]), v=(x[1] + y[1]) % (16*r.L)))
            u.pairs, u.sums = tuple(x["pair"] for x in u.com), sum(x["v"] for x in u.com) % (16*r.L)
    def pad(u, l, sd, high): return pads(u.W.net, u.r, u.W.gid, l, sd, high)
    def ask(u, what, **m):
        out = [getattr(p, what)(**({} if what == "commit" else {"cm": u.pairs[p.i][0]}), **m, **u.more.get(what, {})) for p in u.W.P] if u.ok else []; u.ok = u.ok and all(x is not None for x in out); return out
    def open(u):
        u.sds = tuple(u.ask("open", pairs=u.pairs, sums=u.sums)) + tuple(x[0] for x in u.own) if u.ok else ()
        if u.ok: u.vw, u.low = H("view", u.W.gid, u.pairs, u.sums, u.fd if u.r.basis and on(u.W.net, "file in the view") else 0), (u.sums - sum(u.pad(l, x, 0)[1] for l, x in enumerate(u.sds))) % (16*u.r.L)
        return u
    def places(u, j, e): return u.v.places(u.low[j], e, u.vw, u.sds, j, u.more.get("refine", {}).get("bits") if "length of keys from the row" in u.W.net.drop else None)
    def refine(u, named=None):
        if not u.ok: return u
        u.named = named or [u.v.steer(x) for x in u.low]; u.sets = {j: u.places(j, e) if e is not None else np.zeros(0, np.int64) for j, e in enumerate(u.named)}; u.fine = u.ask("refine", sds=u.sds, named=u.named)
        if u.ok: u.live = {j: (sum(f[j] for f in u.fine) + sum(u.pad(l, b, 1)[2][j] for l, (_, b) in enumerate(u.own, u.real))) % u.r.Lpp for j in sorted(set.intersection(*map(set, u.fine)))}
        return u
    def reveal(u, msg, ctx=b""):
        if not u.ok: return u
        u.ctx, u.msg, u.mu = ctx, msg, ML.message_hash(u.W.rec["pk"], ctx, msg); u.sd2 = tuple(u.ask("reveal", ctx=ctx, msg=msg, live=u.live)) + tuple(x[1] for x in u.own)
        if u.ok: u.high = [u.pad(l, x, 1) for l, x in enumerate(u.sd2)]
        return u
    def a(u, j, o=None): r = u.r; return u.v.point((u.low[j] - sum(x[1][j] for x in u.high)) % (16*r.L), u.live[j] - sum(x[2][j] for x in u.high), u.sets[j], (u.v.offset(u.named[j])[1] if u.named[j] is not None else -u.v.less % r.R.q) if o is None else o)
    def fit(u, j): return u.v.candidates(u.a(j), u.sets[j], u.mu)
    def pick(u, j): return u.v.choose(u.fit(j), u.v.rank(u.vw, u.mu, u.sd2, j))
    def sign(u):
        f = u.ask("sign", sds=u.sd2) if u.ok else []; u.good = sorted(set.intersection(*f)) if u.ok else []; return u
    def respond(u, j): z = u.ask("respond", js=[j]); return [x[0] for x in z] if u.ok else None
    def slots(u): return sorted({j % u.r.ns: j for j in reversed(u.good)}.values())[:4]
    def end(u): [p.expire(cm=x["pair"][0]) for p, x in zip(u.W.P, u.com) if x]
    def own_point(u, l, j, fine=True):
        """The point of party l, coarse or refined, as an integer modulo q."""
        r = u.r; g = (u.com[l]["v"][j] - u.pad(l, u.sds[l], 0)[1][j] - u.high[l][1][j]) % (16*r.L)*r.dA
        if fine: I = u.sets[j]; g[I] += r.dB*centre(u.fine[l][j] - u.high[l][2][j], r.Lpp)[:len(I)]; g[I] += g[I]//(r.R.q - 1)
        return g
    def rest(u, l, j, z, c, fine=True): return centre(u.own_point(l, j, fine) + u.r.R.times(c, u.W.rec["ts"][l]) - u.W.A.mul(z), u.r.R.q)      # the noise plus c s_2
    def names(u, l, j, z, c):
        """The coordinator's test of one response."""
        r, net = u.r, u.W.net; v = r.sigma(u.sets[j][:0] if r.coarse and on(net, "bound of the point") else u.sets[j], None if not r.basis or on(net, "bound on W") else r.va)[r.R.n1:]
        return far_off(u.rest(l, j, z, u.v.short(c) if not r.fixed or on(net, "near reads c - 1") else c, not r.coarse), v + r.R.tau*(r.var[-1] + 1))


def signs(W, msg, file=None, tries=400):
    """An honest coordinator. The signature, or None, and whether it named a party."""
    approve(W, msg)
    for _ in range(tries):
        u = Run(W, file).open().refine().reveal(msg).sign()
        for j in u.slots():
            zs, x = u.respond(j), u.pick(j)
            if zs is None: break
            if any(u.names(l, j, z, x[4]) for l, z in enumerate(zs)): u.end(); return None, True
            sig = W.r.R.combine(W.A, W.rec["t1"], x[2], x[3], sum(zs) + u.v.offset(u.named[j])[0])
            if sig and W.r.R.verify(W.rec, b"", msg, sig): u.end(); return sig, False
        u.end()
    return None, False
def responses(W, count, file=None, want=None, limit=None, **more):
    """Responses of party 0, as the coordinator sees them: (set, candidate, z, run, j). want picks among flagged attempts."""
    approve(W, b"m"); out, idle = [], 0
    while len(out) < count and idle < (limit or 50):
        u = Run(W, file, **more).open().refine().reveal(b"m").sign(); idle += 1
        for j in (want(u) if want else u.slots()) if u.ok else []:
            z = u.respond(j)
            if z: out.append((u.sets[j], u.pick(j), z[0], u, j)); idle = idle if limit else 0
        u.end()
    return out[:count]
