"""Self-tests: python3 test_ref.py [SUITE ..]. Checks the fast code against the literal text, round trips and rejection."""
import random
import sys
import numpy as np
from sylv import arith, client, core, keyproof, params, protocol as pr
from sylv.hashing import *

rng = np.random.default_rng(1)
rand = lambda P, *shape: rng.integers(0, P.q, shape).astype(U64)


def test_arith(P):
    F, q = P.F, P.q
    a, b = rand(P, 2000), rand(P, 2000)
    a[:3], b[:3] = [q - 1, 0, 1], [q - 1, q - 1, q - 1]
    assert [int(x) * int(y) % q for x, y in zip(a, b)] == F.mul(a, b).tolist()
    A, B = rand(P, 3, 70000), rand(P, 70000, 2)
    assert (A.astype(object).dot(B.astype(object)) % q == F.mm(A, B)).all()
    for M in (1, 2, 32, P.N):
        a = rand(P, M)
        want = [sum(int(c) * pow(F.pt(M, i), j, q) for j, c in enumerate(a)) % q for i in range(min(M, 40))]
        assert F.ntt(a)[:40].tolist() == want and (F.intt(F.ntt(a)) == a).all()
    a = rand(P, 64)
    assert (np.concatenate([F.ntt_block(a, 1024, b) for b in range(16)]) == F.ntt(a, 1024)).all()
    v = [random.getrandbits(P.qb) for _ in range(77)]
    n = sum(x << (i * P.qb) for i, x in enumerate(v))
    assert Pack(v, P.qb) == n.to_bytes(packed_len(77, P.qb), "little")
    mu = random.randrange(P.p)
    assert P.prf.pi(P.prf.lift(mu)) == mu
    k = tuple(rand(P, P.e))
    assert F.kmul(k, F.kinv(k)) == F.kconst(1)


def test_client_form(P, key):
    """7.2 step 2 holds for a random W."""
    F, C = P.F, P.client
    r, beta = rand(P, P.G, P.n, P.N), rand(P, P.G, P.tau * P.m, P.N)
    y = [rand(P, J) for J in P.J]
    key.u, key.v = rand(P, P.G, P.n, P.N), rand(P, P.G, P.m, P.N)
    key.ht = arith.embed(P.prf.lift(12345), P.N)
    s = client.projected(P, key, r, beta)
    R = [rng.integers(-1, 2, (P.J[a], len(s[a]))).astype(np.int8) for a in range(2)]
    z = [rng.integers(-99, 99, J) for J in P.J]
    gamma = rand(P, P.e, sum(P.J))
    a, tv = client.linear_form(P, key, R, z, gamma)
    W = np.concatenate([r.reshape(-1), beta.reshape(-1)] + y)
    res = np.concatenate([F.sub(F.add(F.small_mm(R[i], s[i][:, None])[:, 0], y[i]), F.of(z[i])) for i in range(2)])
    assert (F.sub(F.mm(a[:, :len(W)], W[:, None])[:, 0], np.array(tv, U64)) == F.mm(gamma, res[:, None])[:, 0]).all()
    assert not a[:, len(W):].any()


def literal_constraints(P, pub, R, z, W):
    """lhs - rhs of every constraint of 8.2, in order."""
    F, K, N, n, m, tm, Hf, q = P.F, P.key, P.N, P.n, P.m, P.tau * P.m, P.key.Hf, P.q
    p1 = W[:K.ne * N].reshape(K.ne, N)
    Eh = np.concatenate([p1[:, :Hf], p1[:, Hf:][:, ::-1]], axis=1)
    coef = F.intt(Eh)
    out = [F.sub(F.add(F.small_mm(R, coef.reshape(-1, 1))[:, 0], W[K.y_off:K.y_off + K.Jg]), F.of(z))]
    out += [np.array([coef[K.ne - P.tau + b, j] for j in range(N) if j % P.s], U64) for b in range(P.tau)]
    Pr, Pu = Eh[:n * tm].reshape(n, tm, N), Eh[n * tm:2 * n * tm].reshape(n, tm, N)
    Pv, kt = Eh[2 * n * tm:2 * n * tm + m * tm].reshape(m, tm, N), Eh[K.ne - P.tau:]
    for i in range(n):
        for j in range(tm):
            out.append(F.sub(F.add(F.sum(F.mul(pub.A[:, i], Pr[:, j]), 0), Pu[i, j]), pub.U[i, j]))
    for i in range(m):
        for j in range(tm):
            v = F.add(F.sum(F.mul(pub.B[:, i], Pr[:, j]), 0), Pv[i, j])
            out.append(F.sub(F.add(v, F.mul(P.tinv, kt[j // m])) if j % m == i else v, pub.V[i, j]))
    go, bo = K.g_off, K.bo

    def bits(w):
        nonlocal bo
        bo += w
        return sum(int(x) << u for u, x in enumerate(W[bo - w:bo]))

    for gr in K.groups:
        S = [sum(int(Eh[el, c]) * int(Eh[el, N - 1 - c]) for el in range(gr.lo, gr.hi)) for c in range(Hf)]
        if gr.spectral:
            g = [int(x) for x in W[go:go + Hf]]
            go += Hf
            vals = []
            for c in range(Hf):
                x = F.pt(N, c)
                xi, a, b, acc = pow(x, -1, q), 1, 1, 0
                for j in range(1, Hf):
                    a, b = a * x % q, b * xi % q
                    acc += (a + b) * g[j]
                vals.append(S[c] - g[0] - acc)
            vals.append(g[0] + bits(gr.fb) - gr.F2)
            for i in range(Hf):
                vals.append(256 * g[0] + sum(arith.T(params.COS, N, j * (2 * i + 1)) * g[j] for j in range(1, Hf))
                            + bits(gr.nb) - gr.bd[keyproof.cls(P.d, i)])
        else:
            vals = [pow(Hf, -1, q) * sum(S) + bits(gr.fb) - gr.F2]
        out.append(np.array([v % q for v in vals], U64))
    out.append(F.sub(F.mul(W[K.bo:], W[K.bo:]), W[K.bo:]))
    return np.concatenate(out)


def test_key_form(P, key):
    F, K = P.F, P.key
    R = rng.integers(-1, 2, (K.Jg, K.ne * P.N)).astype(np.int8)
    z, W, x = rng.integers(-99, 99, K.Jg), rand(P, K.nr * K.k), rand(P, 2, keyproof.count(P))
    a, delta, tv = keyproof.combine(P, key, R, z, x)
    rows, (i0, i1) = W.reshape(K.nr, K.k), np.array(keyproof.pairs(P)).T
    got = F.add(F.mm(a.reshape(2, -1), W[:, None]), F.mm(delta.reshape(2, -1), F.mul(rows[i0], rows[i1]).reshape(-1, 1)))
    assert (F.sub(got[:, 0], tv) == F.mm(x, literal_constraints(P, key, R, z, W)[:, None])[:, 0]).all()


def mutations(P, data, sections):
    """(name, offset, xor mask as bytes) for every section: first bit, a middle bit, last bit; one sibling in eight."""
    out, sib = [], 0
    for name, off, n in sections:
        if name == "sibling":
            sib += 1
            if sib % 8 != 1:
                continue
        out += [(name + ":first", off, b"\x01"), (name + ":middle", off + n // 2, b"\x10"), (name + ":last", off + n - 1, b"\x80")]
        if name in "B U V C Q Vp columns".split() or name.startswith("sumcheck"):
            w = int.from_bytes(data[off:off + 8], "little")
            out.append((name + ":value=q", off, ((w ^ P.q) % (1 << P.qb)).to_bytes(8, "little")))
    return out


def apply(data, off, mask):
    return data[:off] + bytes(a ^ b for a, b in zip(data[off:], mask)) + data[off + len(mask):]


def resized(data):
    return [data[:-1], data[:-8], data[:-NH], data + b"\0", data + bytes(8), data + data[-NH:], b"", data[:2]]


def raises(exc, f, *args):
    try:
        f(*args)
    except exc as ex:
        return str(ex) or exc.__name__
    raise AssertionError("accepted")


_ctx = None


def _bad_key(d):
    return raises(pr.InvalidKey, pr.ValidateKey, _ctx[0], d)


def _bad_request(d):
    return raises(pr.InvalidRequest, pr.BlindEvaluate, *_ctx, d)


def test_suite(name):
    global _ctx
    P = params.load(name)
    test_arith(P)
    raises(pr.InvalidInput, pr.KeyGen, P, bytes(NH - 1))
    pk, sk = pr.KeyGen(P, bytes(range(NH)))
    rd = Reader(pk)
    key, sec = pr.ValidateKey(P, pk, rd), pr.load_sk(P, sk)
    ek = pr.load_ek(P, pr.export_ek(P, sec))
    test_client_form(P, pr.parse_pk(P, pk))
    test_key_form(P, key)
    tag = b"tag" if P.tau == 2 else b""
    _ctx = (P, sec, tag)
    why = core.pool_map(_bad_key, [apply(pk, o, x) for _, o, x in mutations(P, pk, rd.sections)] + resized(pk))
    print(name, "key mutations", len(why), sorted(set(why)))
    for o in range(3 + 3 * NH):
        raises(DeserializeError, pr.load_sk, P, apply(sk, o, b"\x04")) if o % 7 == 0 or o in (1, 2 + NH) else None
    for i in range(4):
        ins = [b"%d-%d" % (i, j % 7) * i for j in range(P.n_main)]
        req, st = pr.Blind(P, key, tag, ins, bytes([i]) * NH)
        resp = pr.BlindEvaluate(P, sec, tag, req)
        assert pr.Finalize(P, st, resp) == [pr.Evaluate(P, ek, tag, x) for x in ins]
    rd = Reader(req)
    pr.check_request(P, sec, tag, req, rd)
    why = core.pool_map(_bad_request, [apply(req, o, x) for _, o, x in mutations(P, req, rd.sections)] + resized(req))
    print(name, "request mutations", len(why), sorted(set(why)))
    raises(pr.InvalidRequest, pr.BlindEvaluate, P, sec, tag + b"x", req)
    for o in range(0, len(resp), 5 if P.n_main == 1 else 71):
        raises(pr.VerifyError, pr.Finalize, P, st, apply(resp, o, b"\x02"))
    for d in resized(resp)[:4] + [enc(P.p + 1) + resp[NP:], enc(0) + resp[NP:]]:
        raises(pr.VerifyError, pr.Finalize, P, st, d)
    shifted = enc(dec(P.p, resp[:NP]) * P.prf.chi(2) % P.p) + resp[NP:]
    if P.mode == params.PLAIN:
        assert pr.Finalize(P, st, shifted) != pr.Finalize(P, st, resp)
    else:
        raises(pr.VerifyError, pr.Finalize, P, st, shifted)
    raises(pr.InvalidInput, pr.Evaluate, P, ek, tag, bytes(65535))

    # honest transcripts of false statements
    lifted = pr.TagLift(P, key.kid, tag) if P.tau == 2 else (None, None)
    x = [pr.hash_input(P, key.kid, tag, i) for i in ins]
    for at in (0, P.G * P.N * P.n, P.G * P.N * (P.n + P.tau * P.m) + 1):
        def tamper(W):
            W.reshape(-1)[at] = (W.reshape(-1)[at] + U64(1)) % P.F.Q
        for seed in range(99):
            try:
                bad = pr.blind_attempt(P, key, tag, x, lifted, bytes([seed]) * NH, {}, tamper=tamper)[0]
                break
            except core.Restart:
                pass
        else:
            raise AssertionError("no seed passes")
        assert _bad_request(bad) == "sumcheck"
    cert = keyproof.certificate(P, sec.elements)
    for at in (0, P.key.g_off, P.key.y_off, P.key.bo, P.key.nr * P.key.k - 1):
        def tamper(W):
            W[at] = (W[at] + U64(1)) % P.F.Q
        proof = keyproof.prove(P, sec, sec.elements, cert, np.zeros(P.key.Jg, U64), sec.sigma, {}, tamper)
        last_pad = at == P.key.nr * P.key.k - 1 and (sum(sum(c[2]) for c in cert) % P.key.k)
        if last_pad:  # padding after the bits only has to be a bit
            pr.ValidateKey(P, pk[:2] + sec.body + proof)
        else:
            assert _bad_key(pk[:2] + sec.body + proof) == "hs(Q)"
    print(name, "ok", flush=True)


if __name__ == "__main__":
    for name in sys.argv[1:] or params.NAMES:
        test_suite(name)
