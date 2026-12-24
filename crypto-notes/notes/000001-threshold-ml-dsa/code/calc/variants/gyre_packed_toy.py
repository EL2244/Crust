"""A model of encrypted Gyre with packed points: real shares of noisy LWE phases, gates, tags and checks.
The evaluation runs in the clear, with errors at the thresholds and the true error of scale. OpenSSL's verifier judges the signatures.
Each guard then meets its attack, whole and cut. Run: python3 gyre_packed_toy.py"""
import itertools, sys
import numpy as np
import _fips204 as F
import _gyre_packed as K
from _gyre_packed import lll, QQ, P, P11, rng, xof, uniform
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

q, M, NU0, NUMAX = F.Q, 2**20 - 2**10 - 1, F.G2 - 4, 261687
jm = lambda m: pow(P11, -1, m)
km = lambda m: (jm(m) * P11 - 1) // m
obj = lambda a: np.array(a, dtype=object)
cen = lambda a, m: (a + m // 2) % m - m // 2
def conv(a, b):  # exact product in Z[X]/(X^256 + 1)
    r = np.convolve(a, b); r = np.concatenate([r, [0]]); return r[:256] - r[256:]
def matint(A, y): return np.array([sum(conv(A[r, s], y[s]) for s in range(5)) for r in range(6)])

class Setup:
    def __init__(s, o, N, f, n, drop, g, Wc, tau, M_=M):
        s.k = K.Key(o, N, f, n, drop); s.g, s.Wc, s.tau, s.M = g, Wc, tau, M_
        s.rho = rng.bytes(32); s.Ah = F.expand_a(s.rho); s.A = F.intt(s.Ah)
        s.s1 = rng.integers(-4, 5, (5, 256)); s.s2 = rng.integers(-4, 5, (6, 256))
        s.t = (F.intt(F.mat(s.Ah, F.ntt(s.s1))) + s.s2) % q
        s.t1, s.t0 = F.power2round(s.t); s.pk = F.pk_encode(s.rho, s.t1)
        a = cen(16 * s.A, q); s.A16 = a.copy(); s.dig = []
        for _ in range(3): d = cen(a, 64); s.dig.append(d); a = (a - d) // 64
        s.dig.append(a)
    def prf(s, i, j, *lab, n=32): return xof(s.k.pair[min(i, j), max(i, j)], *lab, n=n)

def group(s):
    r = rng.integers(0, P, (6, 15360)); ok = (r[:5] >= 17) & (r[:5] <= 752); d = (r[:5] - 17) // 23
    d5 = (r[5] - 25) // 20; use = ok.all(0) & (r[5] >= 25) & (r[5] <= 744)
    V = (d[0] << 15) + (d[1] << 10) + (d[2] << 5) + d[3]; k = d[4] // 4; u = 4 * (d[4] % 4) + d5 % 4; k2 = d5 // 4 - 4
    nonce = np.arange(15360) < 27 * 256
    good = use & np.where(nonce, V < s.M, 8 * V + k < q)
    junk = rng.integers(0, 2**20, 15360)                      # what a bad slot holds
    return dict(V=np.where(good, V, junk), k=k, u=u, k2=k2, good=good.astype(np.int64), nonce=nonce)

def route(G, fh):
    a, b = np.nonzero(fh & G["nonce"])[0], np.nonzero(fh & ~G["nonce"])[0]; out = []
    for j in range(min(4, len(a) // 1280, len(b) // 1536)):
        x, y = a[1280*j:1280*j+1280], b[1536*j:1536*j+1536]
        out.append(dict(y0=G["V"][x], m=G["k2"][x] + 9*G["u"][x] + 125*G["k"][x] - 505, R=8*G["V"][y] + G["k"][y], u=G["u"][y], m2=G["k2"][y]))
    return out

def ct_flags(s, G):
    x = np.concatenate([G["good"], np.zeros(11, np.int64)]).reshape(809, 19) @ (1 << np.arange(19))
    return K.encrypt(s.k, K.phase(x, P*P, K.error(809, -112)))
def ct_D(s, a):
    y = (a["y0"] - s.M // 2 - a["m"]).reshape(5, 256)
    a["xD"] = matint(s.A16, y).reshape(-1) + 16*(a["m2"] + NU0) + a["u"] - a["R"]
    e = sum(np.array([sum(conv(d[r, c].astype(float), ed[c]) for c in range(5)) for r in range(6)]).reshape(-1)
            for d, ed in ((d, K.error(1280, -91).reshape(5, 256)) for d in s.dig)) + K.error(1536, -91)
    a["D"] = a["xD"] % q
    return K.encrypt(s.k, K.phase(obj(a["xD"]) * km(q), P11, e))
def digits(a, Dh): return (a["u"] - a["R"] + (a["R"] // 128 >= (q - Dh) // 128)) % 16
def ct_w(s, a, Dh):
    w = digits(a, Dh); return K.encrypt(s.k, K.phase(w[0::2] + 16*w[1::2], P, K.error(768, -126)))
def cs(s, c): return np.concatenate([conv(c, p) for p in s.s1]), np.concatenate([conv(c, p) for p in s.s2])
def ct_resp(s, a, c, cache={}):
    c1, c2 = cs(s, c)
    p1 = (K.phase(obj(a["y0"]) * km(s.M), P11, K.error(1280, -92)) + K.phase(obj(c1) * jm(s.M), s.M, [0]*1280)) % QQ
    p2 = (K.phase(obj(a["R"]) * km(q), P11, K.error(1536, -92)) + K.phase(obj(-16*c2) * jm(q), q, [0]*1536)) % QQ
    return K.encrypt(s.k, p1), K.encrypt(s.k, p2)
def ct_m(s, a):
    x = a["m"] + 509; return K.encrypt(s.k, K.phase(obj(x[0::2] + 1019*x[1::2]) * km(s.M), P11, K.error(640, -90)))
def test(s, Dh, w1, psi, chi, c):
    nu = ((Dh + chi) % q + w1) // 16 - NU0; e = np.concatenate([conv(c, p) for p in s.t0])
    return bool((psi >= 196).all() and (psi < s.M - 196).all() and (abs(nu) <= NUMAX).all() and ((nu+4+e > F.G2) | (nu-4+e <= -F.G2)).sum() <= 55)

def ct_check_flags(s, G, fh, view, sums=32):
    x = [int(uniform(xof("weights-P", view, n_), P, 15360) @ (G["good"] - fh)) for n_ in range(sums)]
    return K.encrypt(s.k, K.phase(x, P, K.error(sums, -97)))
def weights(s, view, n_):
    sd = lambda lab: xof(lab, view, n_)
    return cen(uniform(sd("D"), q, 1536), q), cen(uniform(sd("chi"), q, 1536), q), cen(uniform(sd("psi"), s.M, 1280), s.M), cen(uniform(sd("w"), P, 1536), P)
def ct_check(s, a, Dh, w1o, psi, chi, c, view, sums=32, wfun=weights, whole=False):
    c1, c2 = cs(s, c); y = obj(a["y0"] - s.M // 2 - a["m"]); ph = 0; out = []
    At = s.A.transpose(1, 0, 2); At = np.concatenate([At[..., :1], -At[..., :0:-1]], axis=-1); Ath = F.ntt(At)
    for n_ in range(sums):
        aD, ac, ap, aw = wfun(s, view, n_)
        ell = cen(16 * F.intt((Ath * F.ntt(aD.reshape(6, 256)) % q).sum(1) % q), q).reshape(-1)
        aR = cen(ac - aD, q)
        xq = obj(ell).dot(y) + obj(aD).dot(obj(16*a["m2"] + a["u"] - 8)) + obj(aR).dot(obj(a["R"] - 2**22))       # slots, centred
        pq = obj(aD).dot(obj(16*NU0 + 8 - Dh)) + int(aR.sum()) * 2**22 - obj(ac).dot(obj(chi + 16*c2))         # public part and key row
        mm = q if whole else s.M                                                                          # whole: the response over the integers
        xm = obj(ap).dot(obj(a["y0"] - s.M // 2)); pm = obj(ap).dot(obj(s.M // 2 + c1 - psi))
        xw = int(aw @ (digits(a, Dh) - w1o))
        out.append(K.phase([xq*km(q) + xm*km(mm)], P11, [0])[0] + K.phase([pq*jm(q)], q, [0])[0] + K.phase([pm*jm(mm)], mm, [0])[0] + K.phase([xw], P, [0])[0])
    return K.encrypt(s.k, (obj(out) + obj([int(e) for e in K.error(sums, -89)])) % QQ)

def gate_send(s, S, i, stage, view, bodies, named=True):
    key = bytes(32); val = lambda a, b: s.prf(a, b, "gate", stage, *((a, b) if named else ()), view)
    for j in S:
        if j != i: key = bytes(x ^ y for x, y in zip(key, val(j, i)))
    out = [(b + uniform(xof("mask", stage, view, i, key, n_), W, b.size).reshape(b.shape)) % W for n_, (b, W) in enumerate(bodies)]
    return out, {j: val(i, j) for j in S if j != i}, key
def gate_open(s, S, i, stage, view, msg, vals, Ws):
    key = bytes(32)
    for j in S:
        if j != i: key = bytes(x ^ y for x, y in zip(key, vals[j][i]))
    return [(b - uniform(xof("mask", stage, view, i, key, n_), W, b.size).reshape(b.shape)) % W for n_, (b, W) in enumerate(zip(msg, Ws))], key
def tag(s, i, j, stage, view, pts, names=True): return s.prf(i, j, "tag", stage, *((i, j) if names else ()), view, pts, n=24)
def check(s, S, i, stage, view, pts, tags, names=True):
    return all(tags[j][i] == tag(s, j, i, stage, view, pts[j], names) for j in S if j != i) and bool((K.residual(s.k, S, [pts[j] for j in S], s.Wc) <= s.tau).all())
def tagged(s, S, stage, view, ct, names=True):
    pts = {i: K.points(s.k, i, ct, s.Wc, 1) for i in S}
    return pts, {i: {j: tag(s, i, j, stage, view, pts[i], names) for j in S if j != i} for i in S}
def opened(s, S, ct, m, j, p=None):
    return K.decode(s.k, S, [K.points(s.k, i, ct, s.g*m) for i in S], s.g*m, m, j, len(ct), p)

def batch(s, S):
    G = group(s); bid = rng.bytes(32)
    x = opened(s, S, ct_flags(s, G), P*P, 1, P); fh = ((x[:, None] >> np.arange(19)) & 1).reshape(-1)[:15360]
    va = xof("flags", bid, fh); pts, tags = tagged(s, S, "P4", va, ct_check_flags(s, G, fh, va))
    if not all(check(s, S, i, "P4", va, pts, tags) for i in S): return None
    at = route(G, fh.astype(bool))
    for a in at: a["Dh"] = opened(s, S, ct_D(s, a), q, jm(q))
    v0 = xof("D", va, *[a["Dh"] for a in at])
    for n_, a in enumerate(at): a["v0"], a["n"] = v0, n_
    return at
def gated(s, S, stage, view, cts):
    ms = {i: gate_send(s, S, i, stage, view, [(K.points(s.k, i, ct, s.g*m), s.g*m) for ct, m, _ in cts]) for i in S}
    vals = {i: ms[i][1] for i in S}; op = {i: gate_open(s, S, i, stage, view, ms[i][0], vals, [s.g*m for _, m, _ in cts]) for i in S}
    return [K.decode(s.k, S, [op[i][0][n_] for i in S], s.g*m, m, j, len(ct)) for n_, (ct, m, j) in enumerate(cts)], all(op[i][1] == ms[i][2] for i in S)
def front(s, S, a, msg):
    v1 = xof("message", a["v0"], a["n"], msg)
    (x,), _ = gated(s, S, "R1", v1, [(ct_w(s, a, a["Dh"]), P, 1)])
    w1o = np.stack([x % 16, x // 16 % 16], 1).reshape(-1); w1 = (w1o - a["Dh"]) % 16
    ct = F.challenge(F.message_rep(s.pk, msg), w1); c = F.sample_in_ball(ct); v2 = xof("c", xof("w1", v1, w1o), c)   # c stands for the digest of ct_c
    r1, r2 = ct_resp(s, a, c); (psi, chi), echo = gated(s, S, "R2", v2, [(r1, s.M, jm(s.M)), (r2, q, jm(q))])
    return w1o, w1, ct, c, psi, chi, v2, echo
def sign(s, S, msg, st):
    while True:
        at = batch(s, S); st["batches"] += 1
        for a in at or []:
            st["attempts"] += 1; st["wrongD"] += int((a["Dh"] != a["D"]).sum())
            w1o, w1, ct, c, psi, chi, v2, echo = front(s, S, a, msg)
            if not test(s, a["Dh"], w1, psi, chi, c): continue
            v3 = xof("claims", v2, psi, chi); pts, tags = tagged(s, S, "R3", v3, ct_check(s, a, a["Dh"], w1o, psi, chi, c, v3))
            if not (echo and all(check(s, S, i, "R3", v3, pts, tags) for i in S)): st["refused"] += 1; break
            x = opened(s, S, ct_m(s, a), s.M, jm(s.M)); m = np.stack([x % 1019, x // 1019], 1).reshape(-1) - 509
            z = (psi - s.M // 2 - m).reshape(5, 256)
            wv = F.intt((F.mat(s.Ah, F.ntt(z)) - F.ntt(c) * F.ntt(s.t1 << 13)) % q)
            return F.sig_encode(ct, z, (F.high_bits(wv) != w1.reshape(6, 256)).astype(int))
        if st["batches"] > st.get("cap", 99): return None
def verify(s, msg, sig):
    try: MLDSA65PublicKey.from_public_bytes(s.pk).verify(sig, msg); return True
    except Exception: return False
ROWS = {"5 of 7": (8, 7, 2, 5, 0, 44, 82497, 18.47), "9 of 13": (14, 13, 4, 9, 0, 68, 289835, 22.06), "17 of 25": (30, 25, 8, 17, 6, 152, 4597803, 27.66), "13 of 25, all online": (30, 25, 12, 25, 6, 96, 10683162, 30.91)}
for name, cnt in (("5 of 7", 20), ("9 of 13", 10), ("17 of 25", 10), ("13 of 25, all online", 5)):
    s = Setup(*ROWS[name]); st = dict(batches=0, attempts=0, wrongD=0, refused=0, cap=999); good = bad = 0
    for n_ in range(cnt):
        S = sorted(rng.choice(s.k.N, s.k.n, replace=False).tolist()); msg = b"message %d" % n_
        sig = sign(s, S, msg, st); good += verify(s, msg, sig); bad += verify(s, msg + b"!", sig)
    print(f"{name}: {good} of {cnt} valid, {bad} on a changed message; {st['attempts']} attempts, {st['wrongD']} wrong values of D, {st['refused']} checks refused"); sys.stdout.flush()
    if s.k.N == 25:   # D on fewer forms, with a guard of its own
        l, g = (4, 34) if s.k.f == 8 else (7, 48); G = group(s); res = [0, 0, 0]
        for a in route(G, G["good"].astype(bool)):
            ct = ct_D(s, a)
            for n_, (w, plane) in enumerate(((g, True), (g // 3, True), (g, False))):
                res[n_] += int((K.decode(s.k, S, [K.points(s.k, i, ct, w*q, l) for i in S], w*q, q, jm(q), 1536, l=l, plane=plane) != a["D"]).sum())
        print(f"   D on {l} forms, four attempts: {res[0]} wrong values at guard {g}, {res[1]} at a third of it, {res[2]} if rows are rounded apart")
def solve_mod(A, b, m):
    A = np.concatenate([A % m, (b % m)[:, None]], 1); r = 0; n = A.shape[1] - 1
    for c in range(n):
        z = np.nonzero(A[r:, c])[0]
        if not len(z): return None
        A[[r, r+z[0]]] = A[[r+z[0], r]]; A[r] = A[r] * pow(int(A[r, c]), -1, m) % m
        f_ = A[:, c].copy(); f_[r] = 0; A[:, c:] = (A[:, c:] - np.outer(f_, A[r, c:])) % m; r += 1
    return A[:n, -1]
def fresh(s, S):
    while True:
        at = batch(s, S)
        if at: return at
s = Setup(*ROWS["5 of 7"]); k = s.k; S = [0, 1, 2, 3, 4]
# 1. a narrow wire
a = fresh(s, S)[0]; g = s.g; ct = ct_D(s, a); whole = int((opened(s, S, ct, q, jm(q)) != a["D"]).sum()); s.g = g // 2
print("wire: wrong values of D", whole, "whole;", int((opened(s, S, ct, q, jm(q)) != a["D"]).sum()), "at half the guard"); s.g = 56   # the attacks below round rows apart
# 2. split challenges, the two corrupt holders outside S
def eqs(gate):
    C = [5, 6]; rows, rhs = [], []
    for a in fresh(s, S)[:2]:
        cc = [F.sample_in_ball(rng.bytes(48)) for _ in range(2)]; cts = [ct_resp(s, a, c)[0] for c in cc]; W = s.g * s.M; y = {}; Ti = {}
        views = [rng.bytes(32), rng.bytes(32)]; views = views[:1] * 2 if gate == "no src" else views; side = {0: 0, 1: 0, 2: 0, 3: 1, 4: 1}
        ms = {i: gate_send(s, S, i, "R2", views[side[i]], [(K.points(k, i, cts[side[i]], W), W)]) for i in S} if gate else None
        for i in S:
            c_ = cts[side[i]]; p = gate_open(s, S, i, "R2", views[side[i]], ms[i][0], {j: ms[j][1] for j in S}, [W])[0][0] if gate else K.points(k, i, c_, W)
            Wd, T, _, _ = k.dual([i] + C); own = [np.array(K.centres(k, j, c_, k.l) * W // QQ, dtype=np.int64) for j in C]
            r = np.concatenate([p] + own, 1) @ Wd.T % W; y[i] = np.array((r.astype(object) * 2 * s.M + W) // (2 * W) * pow(jm(s.M), -1, s.M) % s.M, dtype=np.int64); Ti[i] = T % s.M
        x = np.concatenate([y[0], y[1], y[2]], 1) @ K.inv_mod(np.concatenate([Ti[0], Ti[1], Ti[2]]), s.M).astype(np.int64).T % s.M
        d = cc[1] - cc[0]; N1 = np.array([conv(d, e) for e in np.eye(256, dtype=np.int64)]).T; t = len(x); L = np.zeros((k.l * t * k.ph, 1280), np.int64)
        for b in range(5): L[256*b:256*b+256, 256*b:256*b+256] = N1
        L = L.reshape(k.l, t, k.ph, 1280).transpose(1, 0, 2, 3).reshape(t, -1, 1280)
        for i in (3, 4): rows.append((Ti[i] @ L % s.M).reshape(-1, 1280)); rhs.append(((y[i] - x @ Ti[i].T) % s.M).reshape(-1))
    z = solve_mod(np.concatenate(rows), np.concatenate(rhs), s.M)
    return int((cen(z, s.M) == s.s1.reshape(-1)).sum())
print("gate on R2: coefficients of s1 read from two attempts:", eqs(True), "whole;", eqs(False), "cut, of 1280;", eqs("no src"), "if two builds differ on c and the view omits the digest of ct_c")
v = rng.bytes(32); res = []
for named in (True, False):
    W = s.g * s.M; hit = 0
    for i in S:
        body = uniform(xof("body", v, i), W, 64); msg, vals, _ = gate_send(s, S, i, "R2", v, [(body, W)], named)
        hit += bool((gate_open(s, S, i, "R2", v, msg, {j: {i: x} for j, x in vals.items()}, [W])[0][0] == body).all())
    res.append(hit)
print("gate values: a party's own message opens its gate at", res[0], "of 5 with names,", res[1], "of 5 without")
# 3. the best lie of f corrupt points against a false sum
def lies(s, S, H, W, trials):
    k = s.k; C = [i for i in S if i not in H]; U = k.dual(H)[0]; Up = np.linalg.pinv(U.astype(float)); n = U.shape[1]
    B = lll(np.hstack([np.eye(n, dtype=np.int64), 4096 * U.T])); ker = B[~B[:, n:].any(1), :n]; rest = B[B[:, n:].any(1)]
    Ri = rest[:, :n].T @ np.rint(np.linalg.inv(rest[:, n:].T / 4096)).astype(np.int64); assert (U @ Ri == np.eye(k.ph)).all()
    cH = k.R.code([k.nodes[i] for i in H], range(k.f)); cC = k.R.code([k.nodes[i] for i in C], range(k.f)); d = k.f * k.ph
    iv = K.inv_mod(cH[:d], W); kp = np.linalg.pinv(ker.T.astype(float)); hit = 0
    for _ in range(trials):
        ct = K.encrypt(k, K.phase(rng.integers(1, q, k.ph), q, K.error(k.ph, -89)))
        p = np.concatenate([K.points(k, i, ct, W, 1)[0] for i in H]); y = cen(U @ p, W)
        y = min((y + W * np.array(z) for z in itertools.product((-1, 0, 1), repeat=k.ph)), key=lambda v: np.linalg.norm(Up @ v))
        v = Ri @ y; v = v - ker.T @ np.rint(kp @ (v - Up @ y)).astype(np.int64)
        c = iv.dot((p - v)[:d].astype(object)) % W; pc = np.array(cC.astype(object).dot(c) % W, dtype=np.int64)
        pts = {i: p[n_*k.ph:(n_+1)*k.ph][None] for n_, i in enumerate(H)}; pts.update({i: pc[n_*k.ph:(n_+1)*k.ph][None] for n_, i in enumerate(C)})
        hit += K.residual(k, S, [pts[i] for i in S], W)[0] <= 18.47
    return hit
for W in (211, 401, 809, 82499): print(f"lies at W_c = {W}: passed {lies(s, S, [0, 1, 4], W, 2000)} of 2000; bound {min(1, 2*161/W + 1/q)**4*2000:.2g}")
# 4. the identity over the integers shows wraps
def wraps(whole):
    right = both = 0; s.Wc, s.tau = 82497, 18.47
    for _ in range(40):
        a = dict(A0); c = F.sample_in_ball(rng.bytes(48)); c1, c2 = cs(s, c); n_ = int(np.argmin(c1)); wrap = int(rng.integers(2))
        psi0 = s.M + int(c1[n_]) // 2 if wrap else s.M + 2 * int(c1[n_]); a["y0"] = a["y0"].copy(); a["y0"][n_] = psi0 - c1[n_] - wrap * s.M
        ct_D(s, a); psi = (a["y0"] + c1) % s.M; chi = (a["R"] - 16*c2) % q; claim = psi.copy(); claim[n_] = 1000; v = rng.bytes(32)
        ct = ct_check(s, a, a["D"], digits(a, a["D"]), claim, chi, c, v, sums=4, whole=whole); pts = [K.points(k, i, ct, s.Wc, 1) for i in S]
        fit = []
        for mm, h in itertools.product((s.M, q), (0, 1)):   # one attack for both forms: each guess in each modulus
            x = [int(weights(s, v, t)[2][n_]) * (int(psi[n_]) - h*s.M - 1000) * jm(mm) for t in range(4)]
            pub = np.concatenate([K.phase(x, mm, [0]*4)[:, None], np.zeros((4, K.DIM), object)], 1)
            fit.append(K.residual(k, S, [(p - np.array(K.centres(k, i, pub, 1) * s.Wc // QQ, dtype=np.int64)) % s.Wc for i, p in zip(S, pts)], s.Wc)[0] <= s.tau)
        right += [not wrap, bool(wrap)] in (fit[:2], fit[2:]); both += fit[:2] == [True, True]
    return f"{right} of 40 (both guesses fit modulo M in {both})"
A0 = fresh(s, S)[0]
print("wrap of a rejected response told from the check:", wraps(False), "modulo M;", wraps(True), "over the integers")
# 5. tags with no names; 6. weights known ahead; 7. a composite M
a = A0; ct_D(s, a); c = F.sample_in_ball(rng.bytes(48)); c1, c2 = cs(s, c); psi = (a["y0"] + c1) % s.M; chi = (a["R"] - 16*c2) % q; w = digits(a, a["D"])
bad = psi.copy(); bad[3] = (bad[3] + 1) % s.M; res = []
for names in (True, False):
    v = rng.bytes(32); pts, tags = tagged(s, S, "R3", v, ct_check(s, a, a["D"], w, bad, chi, c, v), names)
    res.append(sum(check(s, S, i, "R3", v, {j: pts[i] for j in S}, {j: {i: tags[i][j]} for j in S if j != i}, names) for i in S))
print("own points and tags reflected, on a false claim: passed at", res[0], "of 5 with names,", res[1], "of 5 without")
v = rng.bytes(32); Wm = np.array([weights(s, v, t)[2][:33] for t in range(32)]); d = np.append(solve_mod(Wm[:, :32], -Wm[:, 32], s.M), 1); bad = psi.copy(); bad[:33] = (bad[:33] - d) % s.M; res = []
for view in (xof("claims", v, bad, chi), v):
    pts, tags = tagged(s, S, "R3", view, ct_check(s, a, a["D"], w, bad, chi, c, view)); res.append(sum(check(s, S, i, "R3", view, pts, tags) for i in S))
print("33 false values: passed at", res[0], "of 5 if weights hash the claims,", res[1], "of 5 if known ahead")
for name, x in (("D", 0), ("w1", 1), ("psi", 2), ("chi", 3)):
    cl = [a["D"].copy(), w.copy(), psi.copy(), chi.copy()]; cl[x][5] += 1
    if x == 0: cl[1] = digits(a, cl[0])
    v = rng.bytes(32); pts, tags = tagged(s, S, "R3", v, ct_check(s, a, *cl, c, v)); print("   one false value of", name, "passed at", sum(check(s, S, i, "R3", v, pts, tags) for i in S), "of 5")
res = []
for m in (M, 2**20 - 2**10):
    s.M = m; a = dict(A0); a["y0"] = a["y0"] % m; ct_D(s, a); psi = (a["y0"] + c1) % m; bad = psi.copy(); bad[3] = (bad[3] + m // 2) % m; hit = 0
    for _ in range(160):
        v = rng.bytes(32); ct = ct_check(s, a, a["D"], digits(a, a["D"]), bad, chi, c, v, sums=4); hit += K.residual(k, S, [K.points(k, i, ct, s.Wc, 1) for i in S], s.Wc)[0] <= s.tau
    res.append(hit)
s.M = M
print("a claim off by M/2, four sums: passed", res[0], "of 160 at the prime,", res[1], "at 2^20 - 2^10; T has an inverse modulo 2:", K.inv_mod(k.dual(S)[1], 2) is not None)
# 8. the simulator's identity: two keys with equal shares on C give points that differ by G times the phases
def identity(C):
    R = k.R; out = []
    ok2 = np.array([1, -k.ok[1] if k.ok[1] else 1], dtype=object); V = K.inv_mod(R.code([k.nodes[i] for i in C], range(k.f)), QQ)
    G = lambda i: (R.code([k.nodes[i]], k.exps).astype(object) - R.code([k.nodes[i]], range(k.f)).astype(object).dot(V).dot(R.code([k.nodes[j] for j in C], k.exps).astype(object))) % QQ
    ct = K.encrypt(k, K.big(k.l * k.ph)); d = ct[:, 1:].dot(ok2 - k.ok) % QQ; keep = k.share; a = {i: K.centres(k, i, ct, k.l)[0] for i in range(k.N)}
    k.share = [[[(keep[i][j][x] + (ok2[x] - k.ok[x]) * G(i)[:, j * k.ph]) % QQ for x in range(K.DIM)] for j in range(k.l)] for i in range(k.N)]; k._m = {}
    b = {i: K.centres(k, i, ct, k.l)[0] for i in range(k.N)}; same = [i for i in range(k.N) if all((k.share[i][j][x] == keep[i][j][x]).all() for j in range(k.l) for x in range(K.DIM))]
    k.share = keep; k._m = {}
    return same, all(((b[i] - a[i] - G(i).dot(d)) % QQ == 0).all() for i in range(k.N)), max(abs(int(cen(v, QQ))) for i in range(k.N) for v in G(i).reshape(-1))
print("shares that stay, identity, largest entry of G:", identity([1, 4]))
