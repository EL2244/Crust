# Reference model of the cut KEM and of masked openings. Keys have the distribution of FIPS 203 keys, not their bytes; not constant time.
# The model has no bundles or address strings: the note commitment stands for the descriptor, and the fingerprint for the string.
import numpy as np, hashlib

q = 3329
N = 256


def X(tag, *a, n):
    return hashlib.shake_256(tag.encode() + b"|" + b"".join(len(x).to_bytes(2, "little") + x for x in a)).digest(n)


def bits(b):
    return np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").astype(np.int64)


def unif(tag, *a, n):
    w = np.frombuffer(X(tag, *a, n=2 * (2 * n + 200)), "<u2") & 4095
    w = w[w < q]
    return w[:n].astype(np.int64)


def cbd(b):
    x = bits(b).reshape(-1, 4)
    return x[:, 0] + x[:, 1] - x[:, 2] - x[:, 3]


def words(b, w, n):
    return bits(b)[: w * n].reshape(n, w) @ (1 << np.arange(w))


def pack(v, w):
    return np.packbits(((v[:, None] >> np.arange(w)) & 1).astype(np.uint8).ravel(), bitorder="little").tobytes()


def mul(a, b):
    c = np.convolve(a, b)
    c = np.append(c, 0)
    return c[:N] - c[N:]


def enc_code(m, n=256):
    if n == 4:
        return np.full(4, m[0])
    h = n // 2
    b = np.append(m[: h - 1], m[: h - 1].sum() & 1)
    a = enc_code(m[h - 1 :], h)
    return np.concatenate([a ^ b, b])


def dec_code(L):
    n = len(L)
    if n == 4:
        x = int(L.sum() < 0)
        return np.array([x]), np.full(4, x)
    h = n // 2
    l, r = L[:h], L[h:]
    ma, a = dec_code(np.where((l < 0) ^ (r < 0), -1, 1) * np.minimum(abs(l), abs(r)))
    y = r + (1 - 2 * a) * l
    b = (y < 0).astype(np.int64)
    if b.sum() & 1:
        b[np.argmin(abs(y))] ^= 1
    return np.concatenate([b[: h - 1], ma]), np.concatenate([a ^ b, b])


class K:
    def __init__(s, k, bu, bv):
        s.k, s.bu, s.bv = k, bu, bv
        s.par = bytes([k, bu, bv])
        s.clen = 32 * (k * bu + bv)

    def A(s, rho):
        return unif("A", rho, n=s.k * s.k * N).reshape(s.k, s.k, N)

    def gen(s, d):
        k = s.k
        rho = X("rho", d, s.par, n=32)
        se = cbd(X("se", d, s.par, n=2 * k * 128)).reshape(2, k, N)
        A = s.A(rho)
        t = np.array([sum(mul(A[i][j], se[0][j]) for j in range(k)) + se[1][i] for i in range(k)]) % q
        return pack(t.ravel(), 12) + rho, se[0]

    def T(s, ek):  # public dither from 32-bit words: below Pq on u, below q on v
        n = s.k * N
        w = np.frombuffer(X("T", s.par, ek, n=4 * (n + N)), "<u4").astype(np.int64)
        return np.concatenate([w[:n] % (q << s.bu), w[n:] % q])

    def enc(s, ek, mu):
        k = s.k
        n = k * N
        g = X("G", s.par, X("H", ek, n=32), pack(mu, 1), n=32 + (2 * k + 1) * 128 + s.clen)
        key = g[:32]
        c = cbd(g[32 : 32 + (2 * k + 1) * 128]).reshape(-1, N)
        jb = g[32 + (2 * k + 1) * 128 :]
        ju = words(jb, s.bu, n)
        jv = words(jb[32 * k * s.bu :], s.bv, N)
        A = s.A(ek[-32:])
        t = words(ek, 12, n).reshape(k, N) % q
        r = c[:k]
        T = s.T(ek)
        yu = (np.array([sum(mul(A[j][i], r[j]) for j in range(k)) for i in range(k)]) + c[k : 2 * k]).ravel() % q
        yv = (sum(mul(t[j], r[j]) for j in range(k)) + c[2 * k]) % q
        P, V = 1 << s.bu, 1 << s.bv
        u = ((P * yu + ju + T[:n]) // q) % P
        v = ((V * yv + jv + T[n:]) // q + V // 2 * enc_code(mu)) % V
        return pack(u, s.bu) + pack(v, s.bv), key

    def z(s, ek, sk, c):  # the noisy word, centred mod q: key-free lift of u, rounded v, cached dither term
        k = s.k
        n = k * N
        P, V = 1 << s.bu, 1 << s.bv
        T = s.T(ek)
        u = words(c, s.bu, n).reshape(k, N)
        v = words(c[32 * k * s.bu :], s.bv, N)
        C = (
            sum(mul((2 * T[:n] - q + 1).reshape(k, N)[j], sk[j]) for j in range(k)) + (P // V) * (q - V - 2 * T[n:]) + P
        ) // (2 * P)
        return ((q * v + V // 2) // V + C - sum(mul(q * u[j] // P, sk[j]) for j in range(k)) + q // 2) % q - q // 2

    def seed(s, ek, sk, c):
        return dec_code(q - 4 * abs(s.z(ek, sk, c)))[0]

    def dec(s, ek, sk, c):
        c2, key = s.enc(ek, s.seed(ek, sk, c))
        return key if c2 == c else None


xor = lambda a, b: bytes(np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8))


def issue(S, ik, a):
    d = X("d", ik, S.par, a.to_bytes(8, "little"), n=64)
    ek, sk = S.gen(d[:32])
    pk = d[32:]
    return X("phi", S.par, pk, ek, n=32), pk, ek, sk


def cm(key, pk, psi, v):
    return X("cm", X("k", X("rcm", key, psi, v, n=32), pk, n=32), psi, v, n=32)


def chan(hi, c, key):
    return X("K", hi, X("H", c, n=32), key, n=32)  # hi = fingerprint and label


def pay(S, ovk, phi, pk, ek, psi, v, i=0, psipad=False):
    hi = phi + bytes([i])
    mu = bits(X("mu", ovk, S.par, hi, n=31))[:247]
    c, key = S.enc(ek, mu)
    key = chan(hi, c, key)
    c_m = cm(key, pk, psi, v)
    y = psi if psipad else c_m  # both pads read cm; control: pads read psi only
    w = xor(c, X("pad", hi, y, n=S.clen))
    return w, xor(v, X("vp", key, y, n=8)), c_m, X("chk", hi, c_m, w, n=4)


def try_(S, adr, psi, w, ev, c_m, chk=None, i=0):
    phi, pk, ek, sk = adr
    hi = phi + bytes([i])
    if chk is not None and chk != X("chk", hi, c_m, w, n=4):
        return False
    c = xor(w, X("pad", hi, c_m, n=S.clen))
    key = S.dec(ek, sk, c)
    if key is None:
        return False
    key = chan(hi, c, key)
    return cm(key, pk, psi, xor(ev, X("vp", key, c_m, n=8))) == c_m


if __name__ == "__main__":
    rg = np.random.default_rng(1)
    R = lambda n: rg.bytes(n)
    # decoder claim: four largest |noise| summing below q always decode; control: just above can fail
    bad = 0
    ctl = 0
    for it in range(4000):
        m = rg.integers(0, 2, 247)
        w = enc_code(m)
        x = rg.uniform(0, 0.05, 256)
        p = rg.choice(256, 3, replace=False)
        p = np.append(p, p[0] ^ p[1] ^ p[2])
        f = rg.dirichlet([4] * 4)
        if f.max() > 0.49 or f.min() < 0.06:
            continue
        for tot, nm in ((0.999, 0), (1.02, 1)):
            y = x.copy()
            y[p] = np.minimum(f * tot, 0.5)
            ok = (dec_code((1 - 2 * w) * (0.25 - y))[0] == m).all()
            if nm == 0:
                bad += not ok
            else:
                ctl += not ok
    print("decoder: below bound wrong", bad, "; control above bound wrong", ctl)
    for k, bu, bv, nk in ((4, 9, 4, 300), (3, 9, 3, 300), (4, 8, 4, 100), (4, 6, 4, 40)):
        S = K(k, bu, bv)
        P, V = 1 << bu, 1 << bv
        ok = 0
        nz = []
        t = dict.fromkeys(
            "copy flip flip_check flip_dec flip_seed_ctl other repost nextlabel xor_value xor_value_ctl xor_wire xor_wire_ctl".split(),
            0,
        )
        h = np.zeros(P)
        for i in range(nk):
            adr = issue(S, b"ik", i)
            phi, pk, ek, sk = adr
            psi, v, ovk = R(32), R(8), R(32)
            w, ev, c_m, ch = pay(S, ovk, phi, pk, ek, psi, v)
            ok += try_(S, adr, psi, w, ev, c_m, ch)
            hi = phi + b"\0"
            c = xor(w, X("pad", hi, c_m, n=S.clen))
            z = S.z(ek, sk, c)
            mu = bits(X("mu", ovk, S.par, hi, n=31))[:247]
            cw = enc_code(mu)
            nz.append((z - cw * q / 2 + q / 2) % q - q / 2)
            h += np.bincount(words(c, bu, k * N), minlength=P)
            if i < 30:
                t["copy"] += try_(S, adr, R(32), w, ev, R(32))
                w2 = bytearray(w)
                w2[0] ^= 1
                w2 = bytes(w2)
                t["flip"] += try_(S, adr, psi, w2, ev, c_m)
                t["flip_check"] += ch == X("chk", hi, c_m, w2, n=4)
                cf = bytes([c[0] ^ 1]) + c[1:]
                t["flip_dec"] += S.dec(ek, sk, cf) is not None
                t["flip_seed_ctl"] += bool(
                    (S.seed(ek, sk, cf) == mu).all()
                )  # control: the seed still decodes, so re-encryption refuses
                t["other"] += try_(S, issue(S, b"ik", 10**6 + i), psi, w, ev, c_m)
                p2 = R(32)
                a, b, cc, d = pay(S, ovk, phi, pk, ek, p2, v)
                t["repost"] += try_(S, adr, p2, a, b, cc, d) and a[:32] != w[:32]
                a, b, cc, d = pay(S, ovk, phi, pk, ek, p2, v, i=1)
                t["nextlabel"] += (
                    try_(S, adr, p2, a, b, cc, d, i=1) and xor(a, X("pad", phi + b"\1", cc, n=S.clen))[:32] != c[:32]
                )
                v2, o2 = R(8), R(32)
                c2 = S.enc(ek, bits(X("mu", o2, S.par, hi, n=31))[:247])[0]
                for pp, n1, n2 in (
                    (False, "xor_value", "xor_wire"),
                    (True, "xor_value_ctl", "xor_wire_ctl"),
                ):  # one psi, two values; one psi, two seeds
                    A = pay(S, ovk, phi, pk, ek, psi, v, psipad=pp)
                    B = pay(S, ovk, phi, pk, ek, psi, v2, psipad=pp)
                    C = pay(S, o2, phi, pk, ek, psi, v, psipad=pp)
                    t[n1] += xor(A[1], B[1]) == xor(v, v2)
                    t[n2] += xor(A[0], C[0]) == xor(c, c2)
        nz = np.concatenate(nz)
        pred = (k * N * (2 + q * q / 12 / P / P + 1 / 6) + 1 + 1 / 12 + q * q / 12 / V / V) ** 0.5
        E = h.sum() / P
        print(
            f"k {k} bits {bu},{bv}: c {len(w)} ek {len(ek)} credited {ok}/{nk} sd {nz.std():.1f} pred {pred:.1f} chi2/df {((h-E)**2/E).sum()/(P-1):.2f} of 30:",
            t,
            flush=True,
        )
