"""Batches of proofs/exact-on-large.md on values: lines of a code for large f, parts that keep their dropped lines, two folds, and a gate from squares."""
from types import SimpleNamespace as Box

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

import _exact_gates as X
from _fips204 import BETA, G1, G2, centre, challenge, expand_a, high_bits, mat, message_rep, pk_encode, power2round, sample_in_ball, sig_encode
from _large_codes import CODES, exact
from _ntt_layers import intt, ntt
from exact_large_costs import RAW, sorting, triple
from exact_seeds_gates import number, solve, wires

Q, p, G, BITS = 8380417, 1021, 2 * G2, 10
LAGRANGE = {b: np.array(solve([[pow(k, i, p) for i in range(2**b)] for k in range(2**b)], p)) for b in (4, 5, 6)}


def times(c, s, m):
    ext = np.concatenate([-s, s], -1)
    return sum(c[i] * ext[..., 256 - i:512 - i] for i in np.nonzero(c)[0]) % m


class Maker:
    def __init__(g, key, seed):
        g.code, g.rng = exact(CODES[key]), np.random.default_rng(seed)
        g.k, g.E = g.code["k"], np.array(X.columns(g.code)).T
        s = 3 * g.rng.integers(0, 3, 3300) + g.rng.integers(0, 3, 3300) - 4
        W = g.lines((s.reshape(-1, 5) + 4) @ 16**np.arange(5) + 2**20 - 8191, Q, lambda c, T, hi: [X.fold(c, T, 23, 20)])[0]
        four, xi = (W[:, None] >> 4 * np.arange(5) & 15).ravel(), g.rng.integers(0, p, 3300)
        h = g.lines(-xi % p, p, g.folded, [(four, 4)])[0]; keep = np.nonzero(h >> 6)[0][:2816]
        g.same, g.s1, g.s2 = (s[keep] % p == (h - 7 + xi)[keep] % p).all(), s[keep][:1280].reshape(5, 256), s[keep][1280:].reshape(6, 256)
        rho = g.rng.bytes(32); g.A = expand_a(rho); g.mv = lambda v: intt(mat(g.A, ntt(v % Q)))
        g.t1, g.t0 = power2round((g.mv(g.s1) + g.s2) % Q); g.pk = pk_encode(rho, g.t1)

    def lines(g, target, m, then, extra=(), worst=False):
        """One line for each target, in groups. Dealers enter random numbers, the largest, zeros and second names. Gives the numbers that 'then' forms."""
        n0, width, k = len(target), 23 if m == Q else 10, g.k
        n = -(-n0 // k); grid = lambda x: np.resize(x, n * k).reshape(k, n)
        V = g.rng.integers(0, 1 << width, (g.E.shape[1], n)); mode = np.arange(n) % 8 * (not worst)
        V[:, mode == 0] = (1 << width) - 1; V[:, mode == 1] = 0
        v = (grid(target) - g.E[:, k:] @ V[k:]) % m; V[:k] = np.where((v + m < 1 << width) & (g.rng.integers(0, 2, v.shape) == 1), v + m, v)
        c, ex = X.Circuit(n), [(grid(x), b) for x, b in extra]
        out = [[number(c, w, n) for w in then(c, T, hi)] for T, hi, _ in X.lines(c, g.code, [wires(x, width) for x in V], 2**width - 1, [[(wires(x[i], b), 2**b - 1) for x, b in ex] for i in range(k)])]
        return [np.array(x).ravel()[:n0] for x in zip(*out)]

    def folded(g, c, T, hi, twice=True): return [triple(c, triple(c, T, 11, 0), 10, 3) if twice else triple(c, T, 10, 3)]

    def onehot(g, bits, place):
        n = len(place); xi = g.rng.integers(0, p, int(n * 1.12) + 40); m = g.lines(xi, p, g.folded)[0]; keep = np.nonzero(m >> 6)[0][:n]
        V, hat = m[keep] % 2**bits, (xi + 3 - (m >> bits << bits))[keep] % p; pw = np.ones((n, 2**bits), np.int64)
        for i in range(1, 2**bits): pw[:, i] = pw[:, i - 1] * hat % p
        return pw, place ^ V      # the powers, and the opened link

    def slots(g, kind, near, pay):
        n, raw, J, fan, (b0, b1) = RAW[kind]; k, width, (caps, late) = len(near), 11 if kind == "w" else 10, sorting(kind)["caps"]
        c, fill = X.Circuit(k), 8 * int(np.prod(fan)) - raw
        ok, sl = X.sort(c, [wires(near[:, i], 1)[0] for i in range(raw)] + [X.ZERO] * fill, [wires(pay[:, i], width) for i in range(raw)] + [[X.ZERO] * width] * fill, J, 8, list(fan), caps, late)
        flat = lambda t: np.array([number(c, t(x), k) for x in sl]).T.ravel()
        nu, place, got, ok = flat(lambda x: [x[0]]), flat(lambda x: x[1]), flat(lambda x: x[2]), np.repeat(number(c, [ok], k), J)
        m = k * J; c = X.Circuit(m); w = wires(got, width); side, b4 = got >> width - 1, (got >> 9 & 1) * (kind == "w")
        root, lam = (number(c, [x], m) for x in X.trim(c, wires(nu, 1)[0], w[:9], w[-1], w[9] if kind == "w" else X.ZERO, wires(ok, 1)[0])); lam[::J] ^= 1 - ok[::J]
        zeta = g.rng.integers(0, p, m)
        nj = g.lines((-zeta - (516 if kind == "w" else 514)) % p, p, lambda c, T, hi: [triple(c, T, 11, 3)], [(got % 512 + 512 * (1 - side), 10)] + [(1 - b4, 1)] * (kind == "w"))[0]
        (pa, ta), (pb, tb) = g.onehot(b1, place >> b0), g.onehot(b0, place & 2**b0 - 1)
        v = dict(pa=pa, ta=ta, pb=pb, tb=tb, zeta=zeta, lam=lam, A=(np.arange(37) == nj[:, None] >> 5) * root[:, None], B=(np.arange(32) == nj[:, None] % 32) * 1, n=nj, place=place)
        return [Box(**{a: x[i * J:i * J + J] for a, x in v.items()}) for i in range(k)]

    def parts(g, kind, count, select=True):
        """Parts of nonces. All lines stay in place, and a public map picks the first kept ones. Short parts give no output."""
        n, raw = RAW[kind][:2]; xi = g.rng.integers(0, Q, count * raw)
        def then(c, T, hi): U, h, near = X.nonce(c, T); return h, [near], U[:9] + [U[19]]
        h, near, pay = (x.reshape(count, raw) for x in g.lines(xi, Q, then)); y = (xi.reshape(count, raw) + 8191 - 2**20 * h - G1 + 1) % Q
        sel = (h > 0) & (np.cumsum(h > 0, 1) <= n); S = g.slots(kind, near * sel if select else near, pay)
        return [Box(raw=y[i], h=h[i], at=np.nonzero(sel[i])[0], slots=S[i]) for i in range(count) if sel[i].sum() == n]

    def attempts(g, K, F):
        y = np.array([np.concatenate([a.raw[a.at], b.raw[b.at]]).reshape(5, 256) for a, b in zip(K, F)]); x = ((Q - 1) // 2 - 16 * g.mv(y)).ravel() % Q
        def then(c, T, hi): w1, near, pay = X.rounding(c, T); return w1, [near], pay
        w1, near, pay = (t.reshape(len(K), 1536) for t in g.lines(x, Q, then))
        return [Box(y=centre(y[i]), K=K[i], F=F[i], w1=w1[i], w=S) for i, S in enumerate(g.slots("w", near, pay))]

    def gates(g, count):
        a = g.rng.integers(1, Q, (count, 1536, BITS)); sign = np.where(a > Q // 2, -1, 1)      # a times the inverse of the root under q / 2
        return list(((sign + 1) // 2) @ 2**np.arange(BITS))

    def stock(g, y, msg, omega=55):
        w = g.mv(y); w1 = high_bits(w); ct = challenge(message_rep(g.pk, msg), w1); c = sample_in_ball(ct)
        z, r = y + centre(times(c, g.s1, Q)), (w - times(c, g.s2, Q)) % Q
        h = high_bits(r + times(c, g.t0, Q)) != high_bits(r)
        why = "low" if abs(centre(r - G * high_bits(r))).max() >= G2 - BETA else "z" if abs(z).max() >= G1 - BETA else "hints" if h.sum() > omega else "sign"
        return Box(why=why, z=z, sig=sig_encode(ct, z, h) if why == "sign" and h.sum() <= 55 else None)

    def signature(g, o): return sig_encode(o.ct, o.z, high_bits(g.mv(o.z) - times(o.c, g.t1 << 13, Q)) != o.w1)

    def verify(g, sig, msg):
        try: mldsa.MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig, msg); return True
        except Exception: return False
