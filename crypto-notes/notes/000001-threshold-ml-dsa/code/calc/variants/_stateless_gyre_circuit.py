"""Fields, polynomials, the sumcheck and the circuit of proofs/stateless.md, section 2, for stateless_gyre_inputs.py. One code serves the full size and a small one."""
from _mldsa_plain import UseHint
from _unaided_gyre import *

V0 = 261880
LEVELS = (1, 2, 5, 8, 9, 10, 11, 12, 13)      # the product rounds


@functools.lru_cache(400)
def _vals(key, n, label): return (np.frombuffer(hashlib.shake_256(key + label.encode()).digest(8 * n), "<u8") % Q).astype(np.int64)
def vals(key, n, *label): return _vals(key, n, repr(label))
def G(*a): return hashlib.shake_256(repr(plain(a)).encode()).digest(32)
def mix(w, X): return sum(int(a) * x % Q for a, x in zip(w, X)) % Q
@cache
def lag(xs, at): return lagrange(xs, at)
def at(points, x): return mix(lag(tuple(points), x), points.values())


def fits(points, degree):
    first = dict(list(points.items())[:degree + 1])
    return all(np.array_equal(at(first, x), y % Q) for x, y in list(points.items())[degree + 1:])


def kmat(r):
    """The matrix of the product by r in K = F_q[Z]/(Z^e - 10)."""
    e = len(r)
    return np.array([[r[k - i] if k >= i else 10 * r[e + k - i] % Q for k in range(e)] for i in range(e)], np.float64)


def by_k(X, r): return (X.astype(np.float64) @ kmat(r)).astype(np.int64) % Q      # each row of X times r; exact below 2^53
def one(e): return np.eye(e, dtype=np.int64)[0]


def dot(X, Y):
    """The sum of the products of the rows of X and Y in K."""
    e, Xf = X.shape[1], X.T.astype(np.float64)
    g = ((Xf @ (Y >> 12)).astype(np.int64) % Q * 4096 + (Xf @ (Y & 4095)).astype(np.int64)) % Q
    out = zeros(2 * e)
    for i in range(e):
        out[i:i + e] += g[i]
    return (out[:e] + 10 * out[e:]) % Q


def kinv(r): return solve(kmat(r).T.astype(np.int64)[None], one(len(r))[None])[0]


@functools.lru_cache(8)
def _powers(g, n):
    p = np.array([g])
    while len(p) < n:
        p = np.concatenate([p, by_k(p, p[-1])])
    return p[:n]


def powers(g, n): return _powers(tuple(int(x) for x in g), n)      # g^1 to g^n


def quad(g0, g1, g2, r):
    """The value at r of the polynomial of degree 2 with these values at 0, 1 and 2."""
    a, b = (r - one(len(r))) % Q, (r - 2 * one(len(r))) % Q
    return (by_k(g0, by_k(a, b)) * HALF - by_k(g1, by_k(r, b)) + by_k(g2, by_k(r, a)) * HALF) % Q


def fold(X, r): n = len(X) // 2; return (X[:n] + by_k((X[n:] - X[:n]) % Q, r)) % Q
def depth(n): return max(1, int(n - 1).bit_length()) if n else 1


class Size:
    """Sizes and public rules for a record with this number of seeds. nl and nk count the coefficients of s1 and s2, and e is the degree of K."""

    def __init__(p, full, seeds, spare=None):
        p.full, (p.nl, p.nk, sp, p.e, p.edge) = full, (1280, 1536, 8, 16, EDGE) if full else (2, 2, 1, 2, Q // 8)
        sp = sp if spare is None else spare
        p.sy, p.sw, p.seeds = p.nl + sp, p.nk + sp, seeds
        p.short_m, p.short_v = 4 * seeds <= 511, seeds <= 4
        p.width = max([9 * j for j in range(1, 114) if 9 * j // 2 * seeds <= 511] or [0])      # the number of values of a part of m
        p.nb = 23 * (p.sy + p.sw) + 4 * p.sw + (0 if p.short_v else p.nk) + (0 if p.short_m else 6 * p.nl)
        p.nt = (0 if p.short_v else 2 * p.nk) + (0 if p.short_m else 2 * p.nl)
        p.bits, p.trits, p.ns = p.nb + 3, p.nt + 3 * bool(p.nt), p.sy + p.sw
        p.inputs, p.off = p.bits + p.trits + p.ns, 511 if p.short_m else 288
        p.lo, p.hi, p.up, p.dn = (-261675, 261675, 16, 16) if p.short_v else (-261683, 261682, 9, 8)

    def turn(p, c, v): return by(c, v) if p.full else np.array([c[0] * v[0] - c[1] * v[1], c[0] * v[1] + c[1] * v[0]]) % Q
    def A(p, rho, v): return times(matrix(rho), v) if p.full else p.turn(vals(rho, 2), v % Q)
    def undo(p, c, y): return over(y, c) if p.full else p.turn(np.array([c[0], -c[1]]), y) * pow(int(c[0] ** 2 + c[1] ** 2), -1, Q) % Q
    def pk(p, rho, t): return public(rho, t) if p.full else rho + pack(power2round(t)[0], 10)
    def mu(p, pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx) % 256]) + ctx + msg).digest(64)
    def ball(p, ct): return sample_in_ball(ct) if p.full else np.array([1 + ct[0] % 24, ct[1] % 25 - 12])
    def digits(p): return -(-p.nk // 5)

    def test(p, w1, psi, psi2, c, t):
        v, e = (psi2 + w1) // 16 - V0, centre(p.turn(c, power2round(t)[1]))
        return bool(psi.min() >= p.edge and psi.max() < Q - p.edge and v.min() >= p.lo and v.max() <= p.hi and ((v + p.up + e > G2) | (v - p.dn + e <= -G2)).sum() <= OMEGA)

    def sign(p, rho, t, ct, w1, psi, m, off):
        z, c = psi // 8 - Y0 - (digits(m, 1024, 2)[:p.nl] - off), p.ball(ct)
        h = high_bits(p.A(rho, z) - p.turn(c, power2round(t)[0] << D)) != w1
        if h.sum() > OMEGA or np.abs(z).max() >= G1:
            return None
        return sig_encode(ct, z, h.reshape(6, 256)) if p.full else (ct, tuple(z.tolist()), tuple(h.tolist()))

    def valid(p, rho, t, ctx, msg, sig):
        """The stock verifier at full size, and the same steps on two coefficients at the small one."""
        if sig is None or len(ctx) > 255:
            return False
        if p.full:
            try:
                return mldsa.MLDSA65PublicKey.from_public_bytes(public(rho, t)).verify(sig, msg, ctx) is None
            except InvalidSignature:
                return False
        ct, z, h = sig[0], np.array(sig[1]), np.array(sig[2])
        w1 = UseHint(h, (p.A(rho, z) - p.turn(p.ball(ct), power2round(t)[0] << D)) % Q)
        return np.abs(z).max() < G1 - BETA and ct == challenge(p.mu(p.pk(rho, t), ctx, msg), w1)


def residue(g): return power(g, (Q - 1) // 2) == 1
def shape(p, L): return {1: (p.trits, p.bits, 0), 2: (2 * p.ns + 10 * p.sw, 0, 0), 5: (p.sw, p.ns + p.trits, 0), 8: (p.nk, 0, p.nk), 9: (5 * p.nk, 0, 0), 12: (p.nk, 0, 0), 13: (p.digits(), 0, 0)}.get(L, (2 * p.nk, 0, 0))
def terms(L): return {12: 2, 13: 10}.get(L, 1)


def gates(p, s, L):
    """The factors X and Y of the masked and then the unmasked values of round L, one column for each term of a sum, and its plain values."""
    cat, none = np.concatenate, zeros(0)
    col = lambda pairs: tuple(cat([np.broadcast_to(x[k], np.shape(x[1 - k]) or np.shape(x[k])) for x in pairs])[:, None] % Q for k in (0, 1))
    ab, tr, sc = np.split(s["a"], [p.bits, p.bits + p.trits])
    if L == 1:
        return *col([(tr, tr), (ab, ab)]), none
    if L in (2, 5):
        b, u = s["slot"], s["four"]
        w = b[p.sy:]
        if L == 2:
            S = b[:, 13:].sum(1)
            return *col([(sc, 296 + S), (sc, 941781 + S + 13 - b[:, :13].sum(1))] + [(u[:, i], w[:, i]) for i in (1, 2, 3)] + [(w[:, 2 * j + 10], w[:, 2 * j + 9]) for j in range(7)]), none
        return *col([(1 - u[:, 1] - w[:, 1] + 2 * s[2][2 * p.ns:][:p.sw], w[:, 0] - u[:, 0]), (s[2][:p.ns], s[2][p.ns:2 * p.ns]), (tr, s[1])]), none
    u, b, pre = s["u"], s["b"], s["pre"]
    same, gap = [0] + [(1 - u[:, i] - b[:, i] + 2 * pre[i - 1]) % Q for i in (1, 2, 3)], [(b[:, i] - u[:, i]) % Q for i in range(4)]
    if L == 8:
        return *col([(same[2], gap[1] + s["sg1"])]), (s["x"] - number(b)) % Q
    th, eq, gt, k = (Q - s["D"]) >> 8, [], [], lambda L: s[L].reshape(-1, p.nk)
    for j in range(7):
        hi, lo, both, d = b[:, 2 * j + 10], b[:, 2 * j + 9], pre[3 + j], th >> (2 * j + 1) & 3
        is_ = [(1 - hi - lo + both) % Q, (lo - both) % Q, (hi - both) % Q, both]
        eq.append(np.choose(d, is_))
        gt.append(sum(np.where(v > d, is_[v], 0) for v in range(4)) % Q)
    if L == 9:
        return *col([(eq[0], np.where(th & 1, b[:, 8], 1)), (eq[4], eq[3]), (eq[6], gt[5]), (eq[6], eq[5]), (same[3], gap[2] + s[8])]), none
    sg = (gap[3] + k(9)[4]) % Q
    if L == 10:
        return *col([(eq[1], gt[0] + k(9)[0]), (sg, sg)]), none
    kappa = (16 * k(10)[1] - 15) % Q
    if L == 11:
        return *col([(eq[2], gt[1] + k(10)[0]), (k(9)[3], kappa)]), none
    if L == 12:
        return np.stack([eq[4], k(9)[1]], 1), np.stack([gt[3], (gt[2] + k(11)[0]) % Q], 1), none
    five = lambda v: np.append(v, zeros(-p.nk % 5)).reshape(-1, 5)
    if L == 13:
        w = 16 ** np.arange(5)
        return cat([five(gt[6] + k(9)[2]) * w, five(k(11)[1]) * w], 1) % Q, cat([five(kappa), five(gt[4] + s[12])], 1) % Q, none
    return (packed((number(u) - number(b[:, :4]) + 8 * (k(10)[1] + sg) + 16 * (1 - k(10)[1]) - 1) % Q, 16, 5) + s[13]) % Q      # E - 1, five digits to a value


def after(p, s, L, mask, o):
    """Takes the replies of round L into s. Sets s["void"] where the circuit cannot go on."""
    m, b, _ = shape(p, L)
    s[L], vb, vp = (mask + o[:m]) % Q, o[m:m + b], o[m + b:]
    ab, tr, _ = np.split(s["a"], [p.bits, p.bits + p.trits])
    if L == 1:
        keep = np.flatnonzero(vb % Q)[:p.nb]
        s["void"] = len(keep) < p.nb or bool((roots()[vb % Q] < 0).any())
        if not s["void"]:
            bit = (1 + ab[keep] * inv(roots()[vb[keep] % Q].astype(np.int64))) % Q * HALF % Q
            slot, four, s["rest"] = np.split(bit, [23 * p.ns, 23 * p.ns + 4 * p.sw])
            s["slot"], s["four"] = slot.reshape(-1, 23), four.reshape(-1, 4)
    if L == 5:
        g, cube = vb[:p.ns], vb[p.ns:]
        ok, r, keep = (g % Q != 0) & ~residue(g), power(cube, 1862315), np.flatnonzero(cube % Q)[:p.nt]
        ky, kw = np.flatnonzero(ok[:p.sy])[:p.nl], np.flatnonzero(ok[p.sy:])[:p.nk]
        s["void"] = len(ky) < p.nl or len(kw) < p.nk or len(keep) < p.nt or bool((r * r % Q * r % Q != cube % Q).any())
        if not s["void"]:
            i = inv(r[keep])
            sm = small((tr[keep] * i - s[1][keep] * (i * i % Q)) % Q * pow(1898495, -1, Q) % Q)
            if not p.short_m:
                s["m"] = (sm[:p.nl] + 9 * number(s["rest"][-6 * p.nl:].reshape(-1, 6)) - 284) % Q
            if not p.short_v:
                s["mv"] = (sm[-p.nk:] + 9 * s["rest"][:p.nk] - 5) % Q
            s["ky"], s["xi"], s["b"], s["u"] = ky, number(s["slot"][ky]), s["slot"][p.sy:][kw], s["four"][kw]
            s["pre"], s["sg1"] = s[2][2 * p.ns:].reshape(10, -1)[:, kw], s[5][kw]
            y = (number(s["slot"][ky][:, 3:]) - Y0 - s["m"]) % Q
            s["x"] = (16 * (p.A(s["rho"], y) + s["mv"] + V0) + number(s["u"])) % Q
    if L == 8:
        s["D"] = vp


def response(p, s): return np.append(s["xi"] + 8 * p.turn(s["c"], s["s1"]), s["x"] - 16 * p.turn(s["c"], s["t"] - p.A(s["rho"], s["s1"]))) % Q
