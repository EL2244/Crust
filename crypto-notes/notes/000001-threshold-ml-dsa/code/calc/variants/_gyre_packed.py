"""Packed decryption points over Z[zeta_o]: the ring, reduced decoding rows, sharing, points, decoding and the check."""
import ctypes, hashlib, os, subprocess, tempfile
from math import gcd
import numpy as np
_so = os.path.join(tempfile.mkdtemp(), "k.so")
subprocess.check_call(["cc", "-O2", "-fcx-limited-range", "-shared", "-fPIC", "-o", _so, os.path.join(os.path.dirname(os.path.abspath(__file__)), "_gyre_packed.c"), "-lm"])
_l = ctypes.CDLL(_so); _l.hmax.restype = _l.simub.restype = ctypes.c_double
def lll(B,delta=0.99):
    B=np.ascontiguousarray(B,dtype=np.int64); _l.lll(B.ctypes.data_as(ctypes.c_void_p),B.shape[0],B.shape[1],ctypes.c_double(delta)); return B
_sb = os.path.join(os.path.dirname(_so), "b.so")
subprocess.check_call(["cc", "-O2", "-shared", "-fPIC", "-o", _sb, os.path.join(os.path.dirname(os.path.abspath(__file__)), "_gyre_bkz.c"), "-lm"])
_b = ctypes.CDLL(_sb)
def bkz(W):
    """a BKZ-20 basis and its Gram-Schmidt lengths"""
    W=np.array(W,dtype=np.int64,order="C"); gs=np.zeros(len(W))
    _b.bkz(W.ctypes.data_as(ctypes.c_void_p),W.shape[0],W.shape[1],20,16,gs.ctypes.data_as(ctypes.c_void_p)); return W,gs
def quotient(W,code):
    """the same lattice with the rows that kill the given forms first; also their count and the lengths of the other rows"""
    n=W.shape[1]; B=lll(np.hstack([W,(1<<14)*(W@code)])); z=~B[:,n:].any(1); K0,rest=B[z,:n],B[~z,:n]
    Q=np.linalg.qr(K0.T.astype(float))[0]; Rm=np.linalg.qr((rest-(rest@Q)@Q.T).T)[1].T; d=len(rest)
    rest=bkz(np.hstack([np.rint(Rm*2**14).astype(np.int64),np.eye(d,dtype=np.int64)]))[0][:,d:]@rest
    rest=rest-np.rint(rest@np.linalg.pinv(K0.astype(float))).astype(np.int64)@K0; full=np.vstack([K0,rest])
    return full,len(K0),np.abs(np.diag(np.linalg.qr(full.T.astype(float))[1]))[len(K0):]
def pf(o):
    out=[];p=2
    while o>1:
        if o%p==0:
            e=1
            while o%p==0: o//=p;e*=p
            out.append((p,e))
        p+=1
    return out
class Ring:
    """Z[zeta_o] in the tensor of power bases of its prime-power parts."""
    def __init__(s,o):
        s.o=o; parts=[(p,e) for p,e in pf(o) if e>2]
        s.bexp=[0]
        for p,e in parts:
            ph=e-e//p; s.bexp=[b+(o//e)*k for b in s.bexp for k in range(ph)]
        s.ph=len(s.bexp); s.emb=[t for t in range(1,o) if gcd(t,o)==1]
        s.V=np.array([[np.exp(2j*np.pi*t*b/o) for b in s.bexp] for t in s.emb]); s.Vi=np.linalg.inv(s.V)
        s.mz=[np.rint((s.Vi@np.diag([np.exp(2j*np.pi*t*k/o) for t in s.emb])@s.V).real).astype(np.int64) for k in range(o)]  # column b = coefficients of zeta^k * basis b
    def kappa(s):
        out={}
        for a,t in enumerate(s.emb):
            if t<s.o/2:
                b=s.emb.index(s.o-t); P=np.zeros(s.ph);P[a]=P[b]=1
                out[t]=np.linalg.norm(s.Vi@np.diag(P)@s.V,2)
        return out
    def cond(s):
        v=np.linalg.svd(s.V,compute_uv=False); return v[0]/v[-1]
    def code(s,S,degs):
        """matrix (n*ph) x (len(degs)*ph): coefficients of sum_d c_d a_i^d"""
        return np.block([[s.mz[(i*d)%s.o] for d in degs] for i in S])
    def dual_basis(s,S,f,K=1<<12):
        G=s.code(S,range(f)); n=G.shape[0]
        B=lll(np.hstack([np.eye(n,dtype=np.int64),K*G]))
        W=B[~B[:,n:].any(axis=1),:n]
        assert W.shape[0]==n-f*s.ph, W.shape
        return lll(W)
def secret_exps(f,l):
    """f, -1, f + 1, -2, ..."""
    return [f+j//2 if j%2==0 else -(j//2)-1 for j in range(l)]

QQ = 232798721 * 234572801 * 232207361 * 231024641 * 236346881 * 236938241
P, SIG, DIM = 769, 2.00172, 2
P11 = P ** 11
rng = np.random.default_rng(7)


def big(n):
    return np.array([int.from_bytes(rng.bytes(24), "little") % QQ for _ in range(n)], dtype=object)


def inv_mod(A, m, p=None):
    """Inverse of an integer matrix modulo m, a prime or a power of the prime p; None if there is none."""
    p = p or m
    n = len(A)
    B = np.concatenate([np.array(A, dtype=object) % m, np.eye(n, dtype=object)], axis=1)
    for c in range(n):
        r = next((r for r in range(c, n) if B[r, c] % p), None)
        if r is None:
            return None
        B[[c, r]] = B[[r, c]]
        B[c] = B[c] * pow(int(B[c, c]), -1, m) % m
        for k in range(n):
            if k != c and B[k, c]:
                B[k] = (B[k] - B[k, c] * B[c]) % m
    return B[:, n:]


class Key:
    def __init__(s, o, N, f, n, drop=0):
        s.R = R = Ring(o); s.N, s.f, s.n, s.l, s.ph = N, f, n, n - f, R.ph
        s.nodes = [e for e in range(o) if not drop or e % drop][:N]
        s.exps = secret_exps(f, s.l)
        s.ok = np.array([int(x) for x in rng.integers(-1, 2, DIM)], dtype=object); s.ok[0] = 1
        s.mb = [R.mz[b % o].astype(object) for b in R.bexp]            # times a basis element
        pw = lambda i, e: R.mz[(s.nodes[i] * e) % o].astype(object)
        s.pw = pw
        low = [[[big(s.ph) for _ in range(f)] for _ in range(DIM)] for _ in s.exps]
        s.share = [[[(s.ok[d] * pw(i, e)[:, 0] + sum(pw(i, k).dot(low[j][d][k]) for k in range(f))) % QQ for d in range(DIM)]
                    for j, e in enumerate(s.exps)] for i in range(N)]
        s.pair = {(i, j): rng.bytes(32) for i in range(N) for j in range(i + 1, N)}
        s._w, s._m = {}, {}

    def maps(s, i, l):
        """rows (j, b, d): what one entry of a ciphertext adds to party i's point"""
        if (i, l) not in s._m:
            s._m[i, l] = np.array([s.mb[b].dot(v) % QQ for j in range(l) for b in range(s.ph)
                                   for v in [s.pw(i, s.exps[j])[:, 0]] + s.share[i][j]], dtype=object)
        return s._m[i, l]

    def dual(s, S):
        S = tuple(S)
        if S not in s._w:
            W = bkz(s.R.dual_basis([s.nodes[i] for i in S], s.f))[0]
            T = W @ s.R.code([s.nodes[i] for i in S], s.exps)
            s._w[S] = (W, T, np.linalg.pinv(W.astype(float)), {})
        return s._w[S]


def encrypt(key, phase):
    """one LWE ciphertext (b, a) for each phase modulo Q: b + <a, ok> = phase"""
    a = big(len(phase) * DIM).reshape(len(phase), DIM)
    return np.concatenate([((phase - a.dot(key.ok)) % QQ)[:, None], a], axis=1)


def phase(num, den, err):
    return np.array([(QQ * (int(x) % den) + den // 2) // den + int(e) for x, e in zip(num, err)], dtype=object) % QQ


def error(n, log_norm_256):
    e = rng.normal(size=n); return e / np.linalg.norm(e) * (n / 256) ** .5 * 2.0 ** log_norm_256 * QQ


def centres(key, i, ct, l):
    t = -(-len(ct) // (l * key.ph))
    pad = np.zeros((l * key.ph * t - len(ct), DIM + 1), dtype=object)
    x = np.concatenate([ct, pad]).reshape(l, t, key.ph, DIM + 1).transpose(1, 0, 2, 3).reshape(t, -1)
    return x.dot(key.maps(i, l)) % QQ                                    # (t, phi)


def noisy(y, W):
    c = np.array((y * (W << 20)) // QQ, dtype=np.int64)
    return ((c + np.rint(rng.normal(size=c.shape) * SIG * 2 ** 20).astype(np.int64) + 2 ** 19) >> 20) % W


def points(key, i, ct, W, l=None):
    return noisy(centres(key, i, ct, l or key.l), W)


def decode(key, S, pts, W, m, j, count, p=None, l=None, plane=True):
    """Babai's nearest plane on the rows in order. With l forms in use, the rows that kill them come first and show noise alone."""
    Wd, T, _, memo = key.dual(S); l = l or key.l; g = W // m
    if l not in memo:
        code = key.R.code([key.nodes[i] for i in S], key.exps[:l]); full, d0 = (Wd, 0) if l == key.l else quotient(Wd, code)[:2]
        memo[l] = full, d0, full[d0:] @ code, np.linalg.qr(full.T.astype(float))[1]
    full, d0, Tl, Rm = memo[l]
    if (l, m) not in memo: memo[l, m] = inv_mod(Tl, m, p).astype(np.int64)
    r = np.concatenate(pts, axis=1) @ full.T % W; u = np.zeros(r.shape); y = np.zeros(r.shape, np.int64)
    for i in range(r.shape[1]):
        back = u[:, :i] @ Rm[:i, i] if plane else 0
        if i < d0: u[:, i] = ((r[:, i] + W // 2) % W - W // 2 - back) / Rm[i, i]; continue
        hi = r[:, i] // g; rest = r[:, i] - hi * g - back; k = np.rint(rest / g)
        y[:, i] = (hi + k.astype(np.int64)) % m; u[:, i] = (rest - g * k) / Rm[i, i]
    x = (y[:, d0:] @ memo[l, m].T % m).astype(object) * pow(j, -1, m) % m
    return np.array(x.reshape(-1, l, key.ph).transpose(1, 0, 2).reshape(-1)[:count], dtype=np.int64)


def residual(key, S, pts, W):
    Wd, _, pinv, _ = key.dual(S)
    r = (np.concatenate(pts, axis=1) @ Wd.T + W // 2) % W - W // 2
    return np.linalg.norm(r @ pinv.T, axis=1)


def xof(*parts, n=32):
    h = hashlib.shake_256()
    for p in parts:
        p = p if isinstance(p, bytes) else (np.ascontiguousarray(p).tobytes() if isinstance(p, np.ndarray) else repr(p).encode())
        h.update(len(p).to_bytes(8, "little") + p)
    return h.digest(n)


def uniform(seed, m, n):
    return np.random.default_rng(list(seed)).integers(0, m, n)
