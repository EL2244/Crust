"""The dealt wrap (ideas/test-opened/dealt-wrap.md): a one-process toy at full size.

A dealer with no key writes corrections, T parties expand shares from seeds and load a Shamir-shared key, a coordinator sums,
and OpenSSL's verifier judges the signatures. Each lie runs against the protocol, where it must fail, and against a form
without the rule that stops it, where it must succeed. In the lies party 0 is honest, and party 1 too where views split.
The filter runs on the same attempts, with the nonce left free, since no attempt of a run has more near coefficients than slots.
The toy keeps no marks or records, and its filter is that of a dealer with no key.
Run: python3 dealt_wrap_toy.py            (two short runs)
     python3 dealt_wrap_toy.py SIGNATURES T N
"""
import sys, hashlib, subprocess, numpy as np
from _fips204 import *
from cryptography.hazmat.primitives.asymmetric import mldsa
if len(sys.argv) == 1:
    for a in ("60 3 5", "40 17 25"):
        print(subprocess.run([sys.executable, __file__] + a.split(), capture_output=True, text=True, check=True).stdout, end="")
    sys.exit()
n, T, N = map(int, sys.argv[1:4])
M, Y0, V0, LN, LQ, J, p = 1047997, G1 - 288, 261880, 11, 9, 28, 397
rng = np.random.default_rng(2026)
G = lambda *a, n=64: hashlib.shake_256(b"|".join(a)).digest(n)
gen = lambda *a: np.random.default_rng(list(G(*a, n=32)))
limbs = lambda b: np.array([int.from_bytes(b, "little") >> (19 * i) & (2**19 - 1) for i in range(27)])
conj = lambda a: np.concatenate([a[..., :1], -a[..., :0:-1]], axis=-1)
def nmul(a, b):
    c = np.convolve(a, b); return c[:256] - np.append(c[256:], 0)
def shift(v, j): return np.concatenate([-v[..., 256 - j:], v[..., :256 - j]], axis=-1)
def cmul(c, v):
    o = np.zeros_like(v)
    for i in np.nonzero(c)[0]: o += c[i] * shift(v, i)
    return o
star = lambda D, v: np.array([sum(nmul(D[l, i], conj(v[i])) % M for i in range(5)) % M for l in range(LN)])   # <D, c v> = <star, c>
dot = lambda D, v: (D.reshape(LN, -1) @ (v.reshape(-1) % M)) % M
mask = lambda a, k: gen(b"m", a, k.tobytes()).integers(-288, 288, (5, 256))

s1, s2 = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
rho = rng.bytes(32); A = expand_a(rho); Av = lambda v: intt(mat(A, ntt(v)))
t = (Av(s1) + s2) % Q; t1, t0 = power2round(t); pk = pk_encode(rho, t1); ver = mldsa.MLDSA65PublicKey.from_public_bytes(pk)
ct_ = lambda c, v: intt(ntt(c) * ntt(v) % Q)
co = [s1 % Q] + [rng.integers(0, Q, (5, 256)) for _ in range(T - 1)]
pts = sorted(int(x) + 1 for x in rng.choice(N, T, replace=False))
def point(x):
    y = np.zeros_like(s1)
    for a in reversed(co): y = (y * x + a) % Q
    return y
def lag(i):
    w = 1
    for j in pts:
        if j != pts[i]: w = w * j * pow(j - pts[i], -1, Q) % Q
    return w
KEY = [lag(i) * point(pts[i]) % Q for i in range(T)]

def taylor(E):   # the coefficients in r of the product over a in [-4, 4] of (E - a - r), modulo q
    c = np.zeros((10, len(E)), dtype=np.int64); c[0] = 1
    for a in range(-4, 5):
        c = (c * ((E - a) % Q) - np.vstack([0 * c[:1], c[:-1]])) % Q
    return c
class Set:   # Y: the parties' lasting shares; C: the corrections. The dealer's code reads no key.
    def __init__(o, name):
        o.name = name; o.seeds = [rng.bytes(32) for _ in range(T)]; o.Y = Y = [o.lasting(i) for i in range(T)]
        Sm = lambda k, m: sum(y[k] for y in Y) % m
        o.D, o.Dh, o.r, o.kS = Sm("D", M), Sm("Dh", M), Sm("r", Q), Sm("kS", Q); o.r2 = -Av(o.r) % Q
        rr = np.concatenate([o.r.ravel(), o.r2[:2].ravel()]); g = Sm("g", Q); pw = [np.ones_like(rr)]
        for i in range(9): pw.append(pw[-1] * rr % Q)
        gp = np.stack([g[0] * pw[i] % Q for i in range(10)])
        o.C = dict(D=0 * o.D, Dh=0 * o.Dh, O=-Sm("O", M) % M, rM=(o.r - Sm("rM", M)) % M, Dr=(star(o.D, o.r % M) - Sm("Dr", M)) % M,
                   g=(gp - g) % Q, kS=0 * o.kS, r2=(o.r2 - Sm("r2", Q)) % Q); o.dS = G(b"set", name, o.kS.tobytes())
    def lasting(o, i):
        r = gen(o.seeds[i], o.name); f = lambda m, *s: r.integers(0, m, s)
        return dict(D=f(M, LN, 5, 256), Dh=f(M, LN, 27), O=f(M, LN, 27), r=f(Q, 5, 256), rM=f(M, 5, 256), Dr=f(M, LN, 256), kS=f(Q, LQ), g=f(Q, 10, LQ, 1792), r2=f(Q, 6, 256))
    def opened(o): return (sum(KEY[i] + o.Y[i]["r"] for i in range(T)) + 4) % Q
    def check(o, D, off=False):   # the sum of the second message of loading, on a reported D
        E2 = (t - Av(D - 4)) % Q; c = taylor(np.concatenate([(D - 4).ravel(), E2[:2].ravel()]))
        one = lambda y: (y["kS"] + (0 if off else sum((y["g"][i] * c[i] % Q).sum(1) for i in range(10)))) % Q
        return G(b"set", o.name, (sum(one(y) for y in o.Y + [o.C]) % Q).tobytes()) == o.dS
    def load(o, D):   # shares of the key modulo M and of its MAC; the public part goes with the corrections
        o.F1, o.F2 = D - 4, (t - Av(D - 4) + 4) % Q - 4
        for y in o.Y + [o.C]:
            y["s"] = -y["rM"] % M; y["U"] = (star(y["D"], o.F1 % M) - y["Dr"]) % M; y["s2"] = -y["r2"] % Q
        o.C["s"] = (o.C["s"] + o.F1) % M; o.C["s2"] = (o.C["s2"] + o.F2) % Q
        return D.min() >= 8 and o.F2.min() >= 4
    def ex(o, i, a):
        r = gen(o.seeds[i], o.name, a); f = lambda m, *s: r.integers(0, m, s)
        return dict(kw=r.integers(0, 256, 32, dtype=np.uint8), xi=f(M, 5, 256), R=f(M, LN), k2=f(M, LN), x=f(Q, 6, 256),
                    a=f(p, J, 256), e=f(p, J, 2816), rr=f(p, J), T=f(p, J, p), d=f(p, J), u=f(p, 256), ue=f(p, 2816), u0=f(p, 1))
    def deal(o, a, digit=True, low=False):   # low: the low part opens first, and V lies under kap, beside a second key k2
        X = [o.ex(i, a) for i in range(T)]; Sm = lambda k, m: sum(x[k] for x in X) % m
        xi = Sm("xi", M); kap = rng.integers(0, M, LN); k2 = Sm("k2", M); m = mask(a, np.append(kap, k2) if low is True else k2 if low else kap); m2 = rng.integers(-9, 9, (6, 256)); u = rng.integers(0, 16, (6, 256)) * digit
        x = (16 * (Av(xi - Y0 - m) + m2 + V0) + u) % Q; w1 = (u - x) % 16; V = (16 * (m2 - Av(m)) + u) % Q; Vh = V >> 4
        kw = np.bitwise_xor.reduce([z["kw"] for z in X]).tobytes()
        cw = w1 ^ gen(b"w", a, kw).integers(0, 16, (6, 256)); kv = kap.tobytes() if low else kw; cV = Vh ^ gen(b"V", a, kv).integers(0, 2**19, (6, 256))
        dV = G(b"dV", a, kv * bool(low), cV.tobytes()); dg = G(b"dg", a, kw, cw.tobytes(), dV)
        st = dict(cw=cw, cV=cV, dg=dg, xi=0 * xi, R=(kap + dot(o.D, xi) + o.Dh @ limbs(dg) - Sm("R", M)) % M, x=(x - Sm("x", Q)) % Q)
        # the filter: near coefficients go to slots in random order, with one-hot places against the loaded key
        d = np.arange(-BETA, BETA + 1); xh = (x - V % 16) % Q
        okz = lambda v: ((v + d) % M >= BETA) & ((v + d) % M < M - BETA)
        def okw(v, h): w = (((v - 16 * d) % Q + h) >> 4) - V0; return (w >= -261683) & (w <= 261681)
        near = [(j, okz(v)) for j, v in enumerate(xi.ravel()) if v < 2 * BETA or v >= M - 2 * BETA]
        near += [(1280 + j, okw(v, h)) for j, (v, h) in enumerate(zip(xh.ravel(), w1.ravel())) if v < 6288 or v >= 8373841]
        assert len(near) <= J
        rho_ = np.concatenate([o.r, o.r2]) % p; aa = np.zeros((J, 256), dtype=np.int64); ee = np.zeros((J, 2816), dtype=np.int64)
        rr, dd = Sm("rr", p), Sm("d", p); Tab = np.zeros((J, p), dtype=np.int64)
        for j, (pl, ok) in zip(rng.permutation(J), near):
            ee[j, pl] = 1; aa[j] = -shift(conj(rho_[pl // 256]), pl % 256) % p; Tab[j] = rng.integers(0, p, p); Tab[j, (d[ok] + rr[j]) % p] = 0
        st.update(a=(aa - Sm("a", p)) % p, e=(ee - Sm("e", p)) % p, rr=0 * rr, T=(Tab - Sm("T", p)) % p, d=0 * dd,
                  u=(dd @ aa - Sm("u", p)) % p, ue=(dd @ ee - Sm("ue", p)) % p, u0=(dd @ rr - Sm("u0", p)) % p)
        return dict(a=a, X=X, st=st, xi=xi, kap=kap, m=m, x=x, w1=w1, V=V, Vh=Vh, kw=kw, near=near, k2=k2, dV=dV)

def view(S, at, msg, w1=None, dg=None):
    w1 = at["w1"] if w1 is None else w1; dg = dg or at["st"]["dg"]; ct = challenge(message_rep(pk, msg), w1); c = sample_in_ball(ct)
    return dict(w1=w1, ct=ct, c=c, dg=dg, rq=G(b"rq", msg, S.name, at["a"], dg), base=(V0 - ct_(c, t)) % Q, e=centre(ct_(c, t0 % Q)))
parts = lambda S, at: list(zip(at["X"] + [at["st"]], S.Y + [S.C]))
psi = lambda S, at, w: sum(x["xi"] + cmul(w["c"], y["s"]) for x, y in parts(S, at)) % M
def tests(w, Vh, ps):   # (a), (b) and (c) on a reported response
    v = ((16 * (Av(ps - Y0) + w["base"] + Vh) % Q + w["w1"]) >> 4) - V0
    return (ps.min() >= BETA and ps.max() < M - BETA, v.min() >= -261683 and v.max() <= 261681,
            ((v + 10 + w["e"] > G2) | (v - 8 + w["e"] <= -G2)).sum() <= OMEGA)
def lock1(x, y, w, ps, off=""):
    o = x["R"] + y["U"] @ w["c"] - dot(y["D"], ps) - y["Dh"] @ limbs(w["dg"])
    return (o + (0 if off == "rq" else y["O"] @ limbs(w["rq"]))) % M
def lock(S, at, w, ps, w1=None, off=""):   # w1: the view of party 1, where it differs
    return sum(lock1(x, y, w1 if w1 and i == 1 else w, ps, off) for i, (x, y) in enumerate(parts(S, at))) % M
opens = lambda at, k: bool((k == at["kap"]).all())
def slots(S, at, w):
    cF = cmul(w["c"], np.concatenate([S.F1, S.F2])).ravel() % p
    return cF, sum(x["e"] @ cF + x["a"] @ w["c"] + x["rr"] for x, y in parts(S, at)) % p
def verdict(S, at, w, cF, v, mac=True):
    return int(sum(x["T"][np.arange(J), v].sum() + mac * (x["ue"] @ cF + x["u"] @ w["c"] + x["u0"][0] - x["d"] @ v) for x, y in parts(S, at)) % p)
def forge(w, Vh, f):   # a false response that passes the public tests, from a family f
    while True:
        ps = f()
        if all(tests(w, Vh, ps)): return ps

while True:
    S = Set(rng.bytes(8)); D = S.opened(); ok = S.check(D)
    if S.load(D): break
Z = dict.fromkeys("att sig a ab abc off foff fpass lie lie_o lie_c fw fw_o fw_c sp sp_o sp_c fs fs_o fs_c fs_v mix mix_o mix_c mixw dig dig_o dig_c".split(), 0)
while Z["sig"] < n:
    Z["att"] += 1; k = Z["att"]; msg = b"m%d" % Z["sig"]; at = S.deal(b"%d" % k); st = at["st"]
    assert G(b"dg", at["a"], at["kw"], st["cw"].tobytes(), G(b"dV", at["a"], b"", st["cV"].tobytes())) == st["dg"]
    w = view(S, at, msg, st["cw"] ^ gen(b"w", at["a"], at["kw"]).integers(0, 16, (6, 256))); Vh = st["cV"] ^ gen(b"V", at["a"], at["kw"]).integers(0, 2**19, (6, 256))
    cF, v = slots(S, at, w); b = verdict(S, at, w, cF, v); ps = psi(S, at, w); ta, tb, tc = tests(w, Vh, ps)
    Z["a"] += ta; Z["ab"] += ta and tb; Z["foff"] += (ta and tb and b != 0); Z["fpass"] += (not (ta and tb) and b == 0)
    if ta:   # the filter on shifts that are false by 150, up or down
        for e in (150 - 300 * (k % 2),):
            Z["fs"] += 1; Z["fs_o"] += verdict(S, at, w, cF, (v + e) % p) == 0; Z["fs_c"] += verdict(S, at, w, cF, (v + e) % p, False) == 0
    if not (ta and tb and tc):
        if k % 3 == 0:
            fake = forge(w, Vh, lambda: (ps + rng.integers(1, M)) % M); Z["lie"] += 1; Z["lie_o"] += opens(at, lock(S, at, w, fake))
            Z["lie_c"] += opens(at, (lock(S, at, w, fake) - dot(S.D, ps - fake)) % M)
        if not ta:   # a wrap in the response: can it be told from V, with and without the top 8 bits of the low part?
            c = w["c"]; true = at["xi"] + cmul(c, s1); idx = np.argwhere((ps < BETA) | (ps >= M - BETA))
            if len(idx) == 1:
                i = tuple(idx[0]); other = true.copy(); other[i] = ps[i] if true[i] != ps[i] else ps[i] + (M if ps[i] < BETA else -M)
                lo = lambda z: (16 * (Av(z - Y0) + w["base"]) + at["V"]) % Q
                top = sum(x["x"] - 16 * cmul(c, y["s2"]) for x, y in parts(S, at)) % Q >> 15
                Z["mix"] += 1; Z["mixw"] += true[i] != ps[i]; Z["mix_c"] += ((lo(true) >> 15) == top).mean() > 0.9 > ((lo(other) >> 15) == top).mean()
                fit = lambda z: np.bincount(((lo(z) + w["w1"]) % 16).ravel(), minlength=16).max() > 300
                Z["mix_o"] += fit(true) != fit(other)
        continue
    Z["abc"] += 1; c = w["c"]
    wf = view(S, at, msg, w["w1"] ^ 1, b"f" * 64); pf = psi(S, at, wf)   # false high bits under a digest of the coordinator's own
    Z["fw"] += 1; Z["fw_o"] += opens(at, lock(S, at, wf, pf)); Z["fw_c"] += opens(at, lock(S, at, dict(wf, dg=w["dg"]), pf))
    w2 = dict(w, rq=G(b"rq", b"other", S.name, at["a"], w["dg"]))   # another message with the same challenge at party 1
    Z["sp"] += 1; Z["sp_o"] += opens(at, lock(S, at, w, ps, w2)); Z["sp_c"] += opens(at, lock(S, at, w, ps, w2, "rq"))
    z = ps - Y0 - mask(at["a"], lock(S, at, w, ps)); h = high_bits((Av(z) - ct_(c, t1 << 13)) % Q) != w["w1"]
    y = z - cmul(c, s1); r0 = centre((Av(y) - cmul(c, s2) - 2 * G2 * w["w1"]) % Q)
    Z["off"] += not ((high_bits(Av(y)) == w["w1"]).all() and np.abs(z).max() < G1 - BETA and np.abs(r0).max() < G2 - BETA and h.sum() <= OMEGA and y.min() > -G1 and y.max() <= G1)
    ver.verify(sig_encode(w["ct"], z, h), msg); Z["sig"] += 1
print("T = %d of N = %d; the true key loads: %s" % (T, N, ok))
print("  %(sig)d signatures in %(att)d attempts; %(a)d passed (a), %(ab)d also (b), %(abc)d also (c); %(off)d were no pass of the stock loop" % Z)
print("  filter: refused a passing attempt %(foff)d times, let a failing one through %(fpass)d times" % Z)
print("  release key shown by a false response: %(lie_o)d of %(lie)d (control, no MAC term: %(lie_c)d)" % Z)
print("  by false high bits: %(fw_o)d of %(fw)d (control, digest not compared: %(fw_c)d); by two messages on one challenge: %(sp_o)d of %(sp)d (control, no term on requests: %(sp_c)d)" % Z)
print("  filter on false shifts gave zero: %(fs_o)d of %(fs)d, where chance gives one in 397 (control, no MAC term: %(fs_c)d)" % Z)
print("  a value in the refused arc (%(mix)d cases, %(mixw)d wrapped): told from V and the high bits %(mix_o)d times (control, with top bits of the low part: %(mix_c)d)" % Z)
got = tot = 0   # with no digit the same question is answered
while tot < 20:
    at = S.deal(rng.bytes(8), digit=False); w = view(S, at, b"x"); ps = psi(S, at, w); true = at["xi"] + cmul(w["c"], s1); idx = np.argwhere((ps < BETA) | (ps >= M - BETA))
    if len(idx) == 1:
        i = tuple(idx[0]); other = true.copy(); other[i] = ps[i] if true[i] != ps[i] else ps[i] + (M if ps[i] < BETA else -M)
        fit = lambda z: (((16 * (Av(z - Y0) + w["base"]) + at["V"]) % Q + w["w1"]) % 16 == 0).mean() > 0.9
        tot += 1; got += fit(true) and not fit(other)
print("  control, no digit: told %d times of %d" % (got, tot))
won = 0   # two answers of the lock on one attempt
for rep in range(5):
    at = S.deal(rng.bytes(8)); w = view(S, at, b"y"); ps = psi(S, at, w); f = lambda: (ps + rng.integers(1, M)) % M
    flat = lambda: np.clip(ps // 2 + 1000 + rng.integers(0, M // 3), 0, M)   # responses on one line with no wrap
    p1, p2 = forge(w, at["Vh"], flat), forge(w, at["Vh"], flat); lam = int((p2 - p1)[0, 0])
    D1 = (lock(S, at, w, p1) - lock(S, at, w, p2)) * pow(lam, -1, M) % M   # the MAC key on the all-ones vector
    while True:
        at = S.deal(rng.bytes(8)); w = view(S, at, b"y"); ps = psi(S, at, w)
        if not all(tests(w, at["Vh"], ps)): break
    fake = forge(w, at["Vh"], lambda: (ps + rng.integers(1, M)) % M); won += opens(at, (lock(S, at, w, fake) + D1 * int((fake - ps)[0, 0] % M)) % M)
print("  control, the lock answered twice: a rejected attempt opened %d times of 5" % won)
def staged(sh, ring, centre_, arc, stages, k, exact):   # top bits of shares in stages: bits sent by one party, and a refusal
    live = np.ones(sh[0].shape, bool); bits = 0; last = 0; no = False
    for j, bb in enumerate(stages):
        bits += live.sum() * (bb - last); last = bb; end = j == len(stages) - 1
        cut = lambda s, n_: s if exact and end else ((s * 2**n_ // ring) + 0.5) * ring / 2**n_
        y = np.abs((sum(cut(s, bb) for s in sh[:-1]) + cut(sh[-1], 18) * (not exact) + sh[-1] * exact - centre_ + ring / 2) % ring - ring / 2); mg = 0 if end else k * (T / 12) ** 0.5 * ring / 2**bb
        no |= bool((live & (y <= arc / 2 - mg)).any()); live &= (y > arc / 2 - mg) & (y <= arc / 2 + mg)
    return bits / 8, no
ws, kw_, zs = ((3, 6, 16), 2.5, (5, 20)) if T < 9 else ((4, 7, 18), 2.0, (6, 20)); L = dict.fromkeys("att sig by ro lie lie_o fw fw_r fw_o fw_c".split(), 0)
while L["sig"] < n:   # the low part first: three stages, top bits of the response, two locks
    L["att"] += 1; msg = b"l%d" % L["sig"]; at = S.deal(rng.bytes(8), low=True); w = view(S, at, msg); c = w["c"]; pp = parts(S, at)
    by, no = staged([(x["x"] - 16 * cmul(c, y["s2"])) % Q for x, y in pp], Q, -136, 6577, ws, kw_, False); L["by"] += 32 + by; L["ro"] += 4
    if no: continue
    by, no = staged([(x["xi"] + cmul(c, y["s"])) % M for x, y in pp], M, -0.5, 2 * BETA, zs, 2.5, True); ps = psi(S, at, w); L["ro"] += 2
    if no:
        L["by"] += by; fake = (ps + M // 3) % M
        if fake.min() >= BETA and fake.max() < M - BETA: L["lie"] += 1; L["lie_o"] += opens(at, lock(S, at, w, fake))
        continue
    L["by"] += 3200; L["ro"] += 1
    if not tests(w, 0, ps)[0]: continue
    kv = lock(S, at, w, ps); L["by"] += 28; L["ro"] += 1; assert G(b"dV", at["a"], kv.tobytes(), at["st"]["cV"].tobytes()) == at["dV"]
    if not all(tests(w, at["st"]["cV"] ^ gen(b"V", at["a"], kv.tobytes()).integers(0, 2**19, (6, 256)), ps)): continue
    L["by"] += 28; L["ro"] += 1; z = ps - Y0 - mask(at["a"], np.append(kv, at["k2"]))
    ver.verify(sig_encode(w["ct"], z, high_bits((Av(z) - ct_(c, t1 << 13)) % Q) != w["w1"]), msg); L["sig"] += 1
pad = lambda tag, at, k, top: gen(tag, at["a"], k).integers(0, top, (6, 256))
def step4(at, w, ps, dV, k, cV):   # the shares of the second key leave only if the shown pair fits the digest and the whole test passes
    if G(b"dV", at["a"], k, cV.tobytes()) == dV and all(tests(w, cV ^ pad(b"V", at, k, 2**19), ps)): return sum(x["k2"] for x in at["X"]) % M
for rep in range(10):   # a false digest lets the coordinator show high bits, a response, a key and a V of its own
    for form, tag in ((True, "fw_o"), ("second key alone", "fw_c")):
        at = S.deal(rng.bytes(8), low=form); w1f = rng.integers(0, 16, (6, 256)); pf = rng.integers(BETA, M - BETA, (5, 256)); kf = rng.integers(0, M, LN)
        fit = (16 * (V0 - Av(pf - Y0) - view(S, at, b"q", w1f, b"?")["base"])) % Q >> 4   # a V that passes beside this response
        for Vf, left in ((rng.integers(0, 2**19, (6, 256)), "fw_r"), (fit, "fw")):
            cV = Vf ^ pad(b"V", at, kf.tobytes(), 2**19); dV = G(b"dV", at["a"], kf.tobytes(), cV.tobytes()); kw = rng.bytes(32)
            wf = view(S, at, b"q", w1f, G(b"dg", at["a"], kw, (w1f ^ pad(b"w", at, kw, 16)).tobytes(), dV))
            kv = lock(S, at, wf, pf); k2 = step4(at, wf, pf, dV, kf.tobytes(), cV); L[left] += k2 is not None
        tries = () if k2 is None else (np.append(kv, k2), np.append(kf, k2)) if form is True else (k2,)
        L[tag] += any(bool((mask(at["a"], k) == at["m"]).all()) for k in tries)
print("  low part first: %d signatures in %d attempts, %.1f kB and %.1f rounds each" % (L["sig"], L["att"], L["by"] / n / 1e3, L["ro"] / n))
print("    first key shown by a false response: %(lie_o)d of %(lie)d; mask shown under a false digest: %(fw_o)d of 10 (control, mask from the second key alone: %(fw_c)d)" % L)
print("    the second key left under a false digest: %(fw)d of 20 on a V fitted to the test (control, a random V: %(fw_r)d of 20)" % L)
F = dict.fromkeys("att hit zero zero_neg rest rest_neg mac mac_neg".split(), 0)
while F["att"] < (3000 if T < 9 else 1000):   # a filter with no MAC term: ask on shifts lowered by 196, then read the response
    F["att"] += 1; at = S.deal(rng.bytes(8)); w = view(S, at, b"f"); ps = psi(S, at, w); hit = ps < 2 * BETA
    if ps.min() < BETA or ps.max() >= M - BETA or not hit.any(): continue
    cF, v = slots(S, at, w); neg = bool((cmul(w["c"], s1)[hit] < 0).all()); F["hit"] += 1   # the guess: c s1 is negative at each such place
    tag = "zero" if verdict(S, at, w, cF, (v - BETA) % p, False) == 0 else "rest"; F[tag] += 1; F[tag + "_neg"] += neg
    if verdict(S, at, w, cF, (v - BETA) % p) == 0: F["mac"] += 1; F["mac_neg"] += neg
print("  filter on shifts lowered by 196: %(hit)d of %(att)d attempts pass (a) with a value under 392; with no MAC term %(zero)d gave zero, and c s1 was negative there in %(zero_neg)d" % F)
print("    (control, no zero: negative in %(rest_neg)d of %(rest)d; with the MAC term %(mac)d gave zero, negative in %(mac_neg)d)" % F)
acc = acc_c = 0
for rep in range(6):   # a false load: one coefficient by one, all coefficients by 1,000, and one polynomial by random amounts
    Df = D.copy()
    if rep % 3 == 0: Df[0, rep] += 1
    elif rep % 3 == 1: Df += 1000
    else: Df[rep % 5] = (Df[rep % 5] + rng.integers(1, Q, 256))
    acc += S.check(Df % Q); acc_c += S.check(Df % Q, True)
Df = np.where(D + 1000 < Q, D + 1000, D); S.load(Df); eps = Df - D; rel = bad = 0
while rel < 10:
    at = S.deal(rng.bytes(8)); w = view(S, at, b"z"); ps = psi(S, at, w)
    if all(tests(w, at["Vh"], ps)) and opens(at, lock(S, at, w, ps)): rel += 1; bad += not all(tests(w, at["Vh"], (ps - cmul(w["c"], eps)) % M))
print("  a false load accepted: %d of 6 (control, no check: %d; then %d of %d releases were on attempts that fail)" % (acc, acc_c, bad, rel))
