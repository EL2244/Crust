"""SPEC section 9."""
from types import SimpleNamespace as NS
import numpy as np
from . import client, keyproof
from .arith import Compress, Decompress, embed, norm2, slots, unslots, zmul
from .client import matvec, tr_
from .core import Reject, Restart, digest
from .hashing import *
from .params import BATCH, PLAIN, VERIFIABLE
from .samplers import CBD2, Bits, Coset, Gauss, Shuffle

I64 = np.int64


class InvalidKey(Exception):
    pass


class InvalidInput(Exception):
    pass


class InvalidRequest(Exception):
    pass


class VerifyError(Exception):
    pass


class BlindError(Exception):
    pass


class KeyGenError(Exception):
    pass


# ---- 9.1, 9.2

def expand_A(P, rho):
    return np.array([[Unif(Stream(P.tg(X_A), rho, i * P.n + j), P.q, P.N) for j in range(P.n)] for i in range(P.n)])


def key_material(P, seed, a):
    """Steps 1-3."""
    F, N, n, m, tm = P.F, P.N, P.n, P.m, P.tau * P.m
    sigma = H(P.tg(KEYGEN_SEED, a), seed + P.pd)
    rho = H(P.tg(RHO), sigma)
    A = expand_A(P, rho)
    S, E, Pr, Pu, Pv = (CBD2(Stream(P.tg(X_KEY), sigma, sid), r * c * N).reshape(r, c, N)
                        for sid, (r, c) in enumerate([(n, m), (n, m), (n, tm), (n, tm), (m, tm)]))
    k = [WideP(Stream(P.tg(X_PRF_KEY), sigma, b), P.p) for b in range(P.tau)]
    kt = np.array([embed(P.prf.lift(x), N) for x in k])
    Kt = np.zeros((m, tm, N), I64)
    for i in range(m):
        Kt[i, i::m] = kt
    hat = lambda x: F.ntt(F.of(x))
    matmul = lambda X, Y: tr_(matvec(F, X, tr_(Y)))
    B = F.add(matmul(A, hat(S)), hat(E))
    U = F.add(matmul(tr_(A), hat(Pr)), hat(Pu))
    V = F.add(F.add(matmul(tr_(B), hat(Pr)), hat(Pv)), F.mul(P.tinv, hat(Kt)))
    body = rho + Pack(B, P.qb) + Pack(U, P.qb) + Pack(V, P.qb)
    return NS(sigma=sigma, rho=rho, A=A, B=B, U=U, V=V, body=body, S=S, E=E, Pr=Pr, Pu=Pu, Pv=Pv, k=k, kt=kt, Kt=Kt,
              elements=np.concatenate([x.reshape(-1, N) for x in (Pr, Pu, Pv, kt)]))


def k2_values(P, key):
    out = []
    for i in range(P.m):
        v = P.L**2 * sum(norm2(zmul(P.t, x[a, i])) for x in (key.E, key.S) for a in range(P.n))
        for j in range(P.tau * P.m):
            inner = key.Pv[i, j] + sum(zmul(key.E[a, i], key.Pr[a, j]) - zmul(key.S[a, i], key.Pu[a, j])
                                       for a in range(P.n))
            v += norm2(zmul(P.t, inner) + key.Kt[i, j])
        out.append(v)
    return out


def key_id(P, body, d_proof):
    return H(P.tg(KID), H(P.tg(KID, 1), body) + d_proof)


def KeyGen(P, seed, trace=None):
    if len(seed) != NH:
        raise InvalidInput
    trace = {} if trace is None else trace
    trace["restarts"] = []
    for a in range(256):
        t = {}
        try:
            key = key_material(P, seed, a)
            cert = keyproof.certificate(P, key.elements)
            if cert is None:
                raise Restart("K1")
            if max(k2_values(P, key)) > P.CL2:
                raise Restart("K2")
            y = Gauss(P.key.lad_g, Stream(P.tg(X_GUARD), key.sigma, 0), P.key.Jg)
            proof = keyproof.prove(P, key, key.elements, cert, P.F.of(y), key.sigma, t)
        except (Restart, SampleFail) as ex:
            trace["restarts"].append(str(ex))
            continue
        d_proof = H(P.tg(KID, 2), proof)
        kid = key_id(P, key.body, d_proof)
        trace.update(t, attempt=a, sigma=key.sigma.hex(), rho=key.rho.hex(), k=[enc(x).hex() for x in key.k],
                     k2_values=[str(v) for v in k2_values(P, key)], g_0=[int(c[0][0]) for c in cert], y_0=digest(y),
                     **{x: digest(getattr(key, x)) for x in "A S E Pr Pu Pv kt B U V body".split()})
        head = bytes([1, P.id])
        return head + key.body + proof, head + seed + bytes([a]) + d_proof + kid
    raise KeyGenError


def check_head(P, b, length=None):
    if len(b) < 2 or b[0] != 1 or b[1] != P.id or (length and len(b) != length):
        raise DeserializeError("header")


def load_sk(P, sk):
    check_head(P, sk, 3 + 3 * NH)
    try:
        key = key_material(P, sk[2:2 + NH], sk[2 + NH])
    except SampleFail:
        raise DeserializeError("sk")
    key.kid = sk[3 + 2 * NH:]
    if key_id(P, key.body, sk[3 + NH:3 + 2 * NH]) != key.kid or max(k2_values(P, key)) > P.CL2:
        raise DeserializeError("sk")
    return key


def export_ek(P, key):
    return bytes([1, P.id]) + key.kid + b"".join(enc(x) for x in key.k)


def load_ek(P, ek):
    check_head(P, ek, 2 + NH + NP * P.tau)
    return NS(kid=ek[2:2 + NH], k=[dec(P.p, ek[2 + NH + NP * b:2 + NH + NP + NP * b]) for b in range(P.tau)])


def parse_pk(P, pk, rd=None):
    """The key without its proof checked; rd is left at the start of the proof."""
    N, n, m, tm = P.N, P.n, P.m, P.tau * P.m
    check_head(P, pk)
    if (len(pk) - 2) % 8:
        raise DeserializeError("not words")
    rd = rd or Reader(pk)
    rd.take(2, "header")
    rho = rd.take(NH, "rho")
    B, U, V = (rd.unpack(r * c * N, P.qb, name, P.q)[0].reshape(r, c, N)
               for name, r, c in (("B", n, m), ("U", n, tm), ("V", m, tm)))
    body = pk[2:rd.pos]
    return NS(A=expand_A(P, rho), B=B, U=U, V=V, body=body, kid=key_id(P, body, H(P.tg(KID, 2), pk[rd.pos:])))


def ValidateKey(P, pk, rd=None):
    rd = rd or Reader(pk)
    try:
        key = parse_pk(P, pk, rd)
        keyproof.verify(P, key, rd)
    except (DeserializeError, SampleFail, Reject) as ex:
        raise InvalidKey(str(ex))
    return key


def shorten(P, pk):
    """The short key of 11.1 for a pk that passed ValidateKey."""
    body = parse_pk(P, pk).body
    return pk[:2] + body + H(P.tg(KID, 2), pk[2 + len(body):])


def load_short(P, short, kid):
    """Loading under 9.2(b): steps 1 and 2, and kid recomputed and compared with the trusted one."""
    try:
        key = parse_pk(P, short)
    except (DeserializeError, SampleFail) as ex:
        raise InvalidKey(str(ex))
    d_proof = short[2 + len(key.body):]
    if len(d_proof) != NH:
        raise InvalidKey("length")
    key.kid = key_id(P, key.body, d_proof)
    if key.kid != kid:
        raise InvalidKey("kid")
    return key


# ---- 9.3

def check_tag(P, tag):
    if len(tag) >= 65535 or (P.tau == 1 and tag):
        raise InvalidInput("tag")


def TagLift(P, kid, tag, trace=None):
    for c in range(64):
        h = HP(P.p, P.tg(TAG_HASH, c), kid, tag)
        ht = P.prf.lift(h)
        if norm2(ht) <= P.Fh2:
            if trace is not None:
                trace.update(tag_try=c, tag_h=enc(h).hex(), tag_lift=digest(ht))
            return h, embed(ht, P.N)
    raise InvalidInput("TagLift")


def hash_input(P, kid, tag, inp):
    if len(inp) >= 65535:
        raise InvalidInput("input length")
    x = HP(P.p, P.tg(H1), kid, tag, inp)
    if x == 0:
        raise InvalidInput("x = 0")
    return x


def fold(P, u, z):
    out = 1
    for i in range(P.f):
        j = P.n_main + u * P.f + i
        if j < P.S:
            out = out * pow(z[j], 1 << i, P.p) % P.p
    return out


def slot_values(P, a):
    """pi of every slot of G vectors of m integer ring elements."""
    return [P.prf.pi(x) for x in slots(a, P.d).reshape(P.S, P.d)]


def statement(P, key, tag, ct, cu, cv, lifted):
    h, ht = lifted
    return NS(A=key.A, B=key.B, U=key.U, V=key.V, kid=key.kid, tag=tag, h=h, ht=ht, ct=ct,
              u=Decompress(cu, P.du, P.q).reshape(P.G, P.n, P.N), v=Decompress(cv, P.dv, P.q).reshape(P.G, P.m, P.N))


# ---- 9.4

def sources(P, st):
    src = list(range(P.n_main))
    if P.mode == VERIFIABLE:
        src += [0 if b else None for b in Bits(st, P.S - 1)]
    elif P.mode == BATCH:
        v = [i for i in range(P.n_main) for _ in range(P.reps)]
        src += Shuffle(st, v + [None] * (P.S - P.n_main - len(v)))
    assert len(src) == P.S
    return src


def blind_attempt(P, key, tag, x, lifted, sigma, t, cheat=None, tamper=None):
    F, G, N, n, m, d, p, pr = P.F, P.G, P.N, P.n, P.m, P.d, P.p, P.prf
    st = lambda kind, sid: Stream(P.tg(kind), sigma, sid)
    src = sources(P, st(X_SLOTS, 0))
    w = np.array([Gauss(P.lad_w, st(X_W, g), m * N) for g in range(G)]).reshape(G, m, N)
    gamma = slot_values(P, w)
    if 0 in gamma:
        raise Restart("gamma = 0")
    mu = [0 if s is None else c * pow(x[s], -1, p) % p for s, c in zip(src, gamma)]
    blind = [c if s is None else u for s, c, u in zip(src, gamma, mu)]
    beta = np.zeros((G, P.tau, m, N), I64)
    for g in range(G):
        for b in range(P.tau):
            vals = [(lifted[0] if b else 1) * u % p for u in mu[g * m * P.s:(g + 1) * m * P.s]]
            kv = Coset(P.lad_beta, P.kappa_beta, [c for u in vals for c in pr.frac(u)], st(X_BETA, g * P.tau + b))
            sl = kv.reshape(-1, d) @ pr.T.T + np.array([pr.lift(u) for u in vals])
            beta[g, b] = unslots(sl.reshape(m, P.s, d))
    beta = beta.reshape(G, P.tau * m, N)
    r = np.array([Gauss(P.lad_r, st(X_R, g), n * N) for g in range(G)]).reshape(G, n, N)
    e0 = np.array([Gauss(P.lad_r, st(X_E, g), n * N) for g in range(G)]).reshape(G, n, N)
    if cheat:
        cheat(NS(w=w, beta=beta, r=r, e0=e0))
    rh, bh = F.ntt(F.of(r)), F.ntt(F.of(beta))
    cu = Compress(F.add(F.intt(F.add(matvec(F, tr_(key.A), rh), matvec(F, key.U, bh))), F.of(e0)), P.du, P.q)
    cv = Compress(F.intt(F.add(F.add(matvec(F, tr_(key.B), rh), matvec(F, key.V, bh)),
                               F.mul(P.tinv, F.ntt(F.of(w))))), P.dv, P.q)
    ct = Pack(cu, P.du) + Pack(cv, P.dv)
    y = [Gauss(P.lad_y1, st(X_Y, 0), P.J[0]), Gauss(P.lad_y2, st(X_Y, 1), P.J[1])]
    pub = statement(P, key, tag, ct, cu, cv, lifted)
    s0, s1 = (F.cent(s) for s in client.projected(P, pub, F.of(r), F.of(beta)))
    t.update(src=src, w=digest(w), gamma=digest(b"".join(map(enc, gamma))), blind=digest(b"".join(map(enc, blind))),
             beta=digest(beta), r=digest(r), e0=digest(e0), ct=digest(ct), y_0=digest(y[0]), y_1=digest(y[1]),
             s_0=digest(s0), s_1=digest(s1), s_0_norm2=str(norm2(s0)), s_1_norm2=str(norm2(s1)))
    proof = client.prove(P, pub, F.of(r), F.of(beta), [F.of(v) for v in y], sigma, t, tamper)
    if not cheat and (norm2(s0) > P.Bd2 or norm2(s1) > P.Wd2):
        raise Restart("step 6")
    return ct + proof, src, blind, ct


def Blind(P, key, tag, inputs, rnd, trace=None):
    trace = {} if trace is None else trace
    check_tag(P, tag)
    if len(inputs) != P.n_main or len(rnd) != NH:
        raise InvalidInput
    lifted = TagLift(P, key.kid, tag, trace) if P.tau == 2 else (None, None)
    x = [hash_input(P, key.kid, tag, i) for i in inputs]
    hedge = HF(P.tg(BLIND_HEDGE), rnd, key.kid, tag, *inputs)
    trace.update(x=[enc(v).hex() for v in x], hedge=hedge.hex(), attempts=[])
    for a in range(32):
        sigma = H(P.tg(BLIND_SEED, a), hedge)
        t = {"sigma": sigma.hex()}
        trace["attempts"].append(t)
        try:
            request, src, blind, ct = blind_attempt(P, key, tag, x, lifted, sigma, t)
        except (Restart, SampleFail) as ex:
            t["restart"] = str(ex)
            continue
        return request, NS(kid=key.kid, tag=tag, inputs=inputs, src=src, blind=blind, ct=ct)
    raise BlindError


# ---- 9.5 - 9.7

def check_request(P, key, tag, request, rd=None):
    rd = rd or Reader(request)
    try:
        check_tag(P, tag)
        cu, a = rd.unpack(P.G * P.n * P.N, P.du, "cu")
        cv, b = rd.unpack(P.G * P.m * P.N, P.dv, "cv")
        lifted = TagLift(P, key.kid, tag) if P.tau == 2 else (None, None)
        pub = statement(P, key, tag, a + b, cu, cv, lifted)
        client.verify(P, pub, rd)
    except (DeserializeError, SampleFail, Reject, InvalidInput) as ex:
        raise InvalidRequest(str(ex))
    return pub


def BlindEvaluate(P, key, tag, request, trace=None):
    F, pub = P.F, check_request(P, key, tag, request)
    Su = matvec(F, tr_(F.ntt(F.of(key.S))), F.ntt(pub.u))
    phi = F.cent(F.intt(F.mul(P.that, F.sub(F.ntt(pub.v), Su))))
    z = slot_values(P, phi)
    Y = b"".join(enc(P.prf.chi(v)) for v in z[:P.n_main])
    Z = b"".join(enc(P.prf.chi(fold(P, u, z))) for u in range(P.n_c))
    if trace is not None:
        trace.update(phi=digest(phi), slot_z=digest(b"".join(map(enc, z))), Z=digest(Z),
                     phi_max=int(np.abs(phi).max()))
    return Y if P.mode == PLAIN else Y + HF(P.tg(CHECK), key.kid, tag, pub.ct, Y + Z)


def Finalize(P, state, response):
    p, chi, ny = P.p, P.prf.chi, NP * P.n_main
    if len(response) != ny + (0 if P.mode == PLAIN else NH):
        raise VerifyError("length")
    try:
        y = [dec(p, response[o:o + NP]) for o in range(0, ny, NP)]
    except DeserializeError:
        raise VerifyError("encoding")
    if any(pow(v, P.prf.l, p) != 1 for v in y):
        raise VerifyError("order")
    Fv = [v * pow(chi(b), -1, p) % p for v, b in zip(y, state.blind)]
    if P.mode != PLAIN:
        sel = [1 if s is None else Fv[s] for s in state.src]
        Z = b"".join(enc(chi(fold(P, u, state.blind)) * fold(P, u, sel) % p) for u in range(P.n_c))
        if response[ny:] != HF(P.tg(CHECK), state.kid, state.tag, state.ct, response[:ny] + Z):
            raise VerifyError("check")
    return [HF(P.tg(H2), state.kid, state.tag, i, enc(v)) for i, v in zip(state.inputs, Fv)]


def Evaluate(P, key, tag, inp):
    check_tag(P, tag)
    z = key.k[0] + hash_input(P, key.kid, tag, inp)
    if P.tau == 2:
        z += TagLift(P, key.kid, tag)[0] * key.k[1]
    if z % P.p == 0:
        raise InvalidInput("z = 0")
    return HF(P.tg(H2), key.kid, tag, inp, enc(P.prf.chi(z % P.p)))


def Verify(P, key, tag, inp, output):
    """The test of an output of 9.7."""
    try:
        return Evaluate(P, key, tag, inp) == output
    except InvalidInput:
        return False


def derive_seed(P, master, info):
    """The derived seeds of 9.1."""
    if len(master) < NH:
        raise InvalidInput("master")
    return hashlib.shake_256(b"Sylvanite-v1-DeriveKey\0" + bytes([P.id]) + le64(len(master)) + master + info).digest(NH)
