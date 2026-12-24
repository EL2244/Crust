"""Fields, polynomials and the circuit of Gyre (specs/gyre.md, part A) on shares, for stateless_seeded_inputs.py. One code serves the full size and a small one."""
from _mldsa_plain import UseHint
from _unaided_gyre import *

V0 = 261880


def vals(key, n, *label): return (np.frombuffer(hashlib.shake_256(repr((key, label)).encode()).digest(8 * n), "<u8") % Q).astype(np.int64)
def G(*a): return hashlib.shake_256(repr(plain(a)).encode()).digest(32)
def mix(w, X): return sum(int(a) * x % Q for a, x in zip(w, X)) % Q
@cache
def lag(xs, at): return lagrange(xs, at)
def at(points, x): return mix(lag(tuple(points), x), points.values())


def fits(points, degree, zero=False):
    """Points by number lie on one polynomial of this degree, with the value 0 at 0 if zero is set."""
    p = ({0: 0 * next(iter(points.values()))} if zero else {}) | points
    first = dict(list(p.items())[:degree + 1])
    return all(np.array_equal(at(first, x), y % Q) for x, y in list(p.items())[degree + 1:])


def kmul(a, b):
    """The product in K = F_q[Y]/(Y^e - 10), on the last axis."""
    e = a.shape[-1]
    out = zeros(*np.broadcast_shapes(a.shape, b.shape)[:-1], 2 * e)
    for i in range(e):
        out[..., i:i + e] += a[..., i:i + 1] * b % Q
    return (out[..., :e] + 10 * out[..., e:]) % Q


@functools.lru_cache(64)
def _powers(g, n):
    p = np.array([g])
    while len(p) < n:
        p = np.concatenate([p, kmul(p, p[-1:])])
    return p[:n]


def powers(g, n): return _powers(tuple(int(x) for x in g), n)      # g^1 to g^n
def comb(g, v): return (powers(g, len(v)) * v[:, None] % Q).sum(0) % Q


class Size:
    """Sizes and public rules. nl and nk count the coefficients of s1 and s2, and e is the degree of K."""

    def __init__(p, full, spare=1):
        p.full, (p.nl, p.nk, spare, p.e, p.edge) = full, (1280, 1536, 14, 8, EDGE) if full else (2, 2, spare, 2, Q // 8)
        p.ns = p.nl + p.nk + spare
        p.nb, p.nt = 23 * p.ns + 6 * p.nl + 5 * p.nk, 2 * (p.nl + p.nk)
        p.bits, p.trits = p.nb + 3, p.nt + 3
        p.inputs = p.bits + p.trits + p.ns

    def turn(p, c, v): return by(c, v) if p.full else np.array([c[0] * v[0] - c[1] * v[1], c[0] * v[1] + c[1] * v[0]]) % Q
    def A(p, rho, v): return times(matrix(rho), v) if p.full else p.turn(vals(rho, 2), v % Q)
    def undo(p, c, y): return over(y, c) if p.full else p.turn(np.array([c[0], -c[1]]), y) * pow(int(c[0] ** 2 + c[1] ** 2), -1, Q) % Q
    def pk(p, rho, t): return public(rho, t) if p.full else rho + pack(power2round(t)[0], 10)
    def mu(p, pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx) % 256]) + ctx + msg).digest(64)
    def ball(p, ct): return sample_in_ball(ct) if p.full else np.array([1 + ct[0] % 24, ct[1] % 25 - 12])

    def test(p, w1, psi, psi2, c, t):
        v, e = (psi2 + w1) // 16 - V0, centre(p.turn(c, power2round(t)[1]))
        return bool(psi.min() >= p.edge and psi.max() < Q - p.edge and v.min() >= -261683 and v.max() <= 261682 and ((v + 9 + e > G2) | (v - 8 + e <= -G2)).sum() <= OMEGA)

    def sign(p, rho, t, ct, w1, psi, m):
        z, c = psi // 8 - Y0 - (digits(m, 1024, 2)[:p.nl] - 288), p.ball(ct)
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
        return h.min() >= 0 and h.max() <= 1 and np.abs(z).max() < G1 - BETA and ct == challenge(p.mu(p.pk(rho, t), ctx, msg), w1)


def residue(g): return power(g, (Q - 1) // 2) == 1


def gates(p, s, level):
    """The masked gates, the bare gates and the plain values of a level, on the shares s. Level 0 holds the moves and level 11 psi and psi'."""
    none, cat = zeros(0), np.concatenate
    if level == 0:
        return s["a16"], none, none
    ab, at_, sc = np.split(s["a"], [p.bits, p.bits + p.trits])
    if level == 1:
        return at_ * at_ % Q, ab * ab % Q, none
    if level == 2:
        b = s["bit"][:23 * p.ns].reshape(-1, 23)
        S = b[:, 13:].sum(1)
        return np.stack([sc * ((296 + S) % Q), sc * ((941781 + S + 13 - b[:, :13].sum(1)) % Q)], 1).ravel() % Q, at_ * s[1] % Q, none
    if level == 3:
        return none, s[2][0::2] * s[2][1::2] % Q, none
    if level == 11:
        return none, none, cat([s["xi"] + 8 * p.turn(s["c"], s["s1"]), s["x"] - 16 * p.turn(s["c"], s["t"] - p.A(s["rho"], s["s1"]))]) % Q
    u, b = s["u"], s["b"]
    if level == 4:
        return cat([u[:, i] * b[:, i] for i in (1, 2, 3)] + [b[:, 2 * j + 10] * b[:, 2 * j + 9] for j in range(7)]) % Q, none, (s["x"] - number(b)) % Q
    k = lambda L: s[L].reshape(-1, p.nk)
    same, gap, eq, gt = [0] + [(1 - u[:, i] - b[:, i] + 2 * k(4)[i - 1]) % Q for i in (1, 2, 3)], [(b[:, i] - u[:, i]) % Q for i in range(4)], [], []
    th = (Q - s["D"]) >> 8
    for j in range(7):
        hi, lo, both, d = b[:, 2 * j + 10], b[:, 2 * j + 9], k(4)[3 + j], th >> (2 * j + 1) & 3
        one = [(1 - hi - lo + both) % Q, (lo - both) % Q, (hi - both) % Q, both]
        eq.append(np.choose(d, one))
        gt.append(sum(np.where(v > d, one[v], 0) for v in range(4)) % Q)
    pairs = [(eq[0], np.where(th & 1, b[:, 8], 1)), (eq[4], gt[3]), (eq[4], eq[3]), (eq[6], gt[5]), (eq[6], eq[5]), (same[1], gap[0])]
    if level > 5:
        wr, sg = gt[0] + k(5)[0], gap[1] + k(5)[5]
        for L in range(6, min(level, 8)):
            wr, sg = gt[L - 5] + k(L)[0], gap[L - 4] + k(L)[1]
        wr, sg = wr % Q, sg % Q
        pairs = [(eq[level - 5], wr), (same[level - 4], sg)] if level < 8 else [(k(5)[2], wr), (sg, sg)]
    if level > 8:
        pairs = [(k(5)[4], (gt[4] + k(5)[1] + k(8)[0]) % Q)]
    if level > 9:
        wrap = (gt[6] + k(5)[3] + k(9)[0]) % Q
        pairs = [((1 - k(8)[1]) % Q, (1 - wrap) % Q)]
    if level == 12:      # the digits E - 1, five to a value
        return packed((number(u) - number(b[:, :4]) + wrap + 8 * (k(8)[1] + sg) + 16 * s[10] - 1) % Q, 16, 5)
    return cat([x * y % Q for x, y in pairs]), none, none


def after(p, s, level, mask, vm, vb, vp):
    """Takes the announced values of a level into s. Sets s["void"] where the circuit cannot go on."""
    s[level] = (mask + vm) % Q
    if level == 0:
        s["a"] = s[0]
    ab, at_, _ = np.split(s["a"], [p.bits, p.bits + p.trits])
    if level == 1:
        keep = np.flatnonzero(vb % Q)[:p.nb]
        r = roots()[vb[keep] % Q].astype(np.int64)
        s["void"] = len(keep) < p.nb or bool((roots()[vb % Q] < 0).any())
        if not s["void"]:
            s["bit"] = (1 + ab[keep] * inv(r)) % Q * HALF % Q
    if level == 2:
        keep = np.flatnonzero(vb % Q)[:p.nt]
        r = power(vb, 1862315)
        s["void"] = len(keep) < p.nt or bool((r * r % Q * r % Q != vb % Q).any())
        if not s["void"]:
            i = inv(r[keep])
            s["small"] = small((at_[keep] * i - s[1][keep] * (i * i % Q)) % Q * pow(1898495, -1, Q) % Q)
    if level == 3:
        keep = np.flatnonzero((vb % Q != 0) & ~residue(vb))[:p.nl + p.nk]
        s["void"] = len(keep) < p.nl + p.nk
        if not s["void"]:
            slot, rest = s["bit"][:23 * p.ns].reshape(-1, 23)[keep], np.split(s["bit"][23 * p.ns:], [6 * p.nl, 6 * p.nl + p.nk])
            s["keep"], s["xi"], s["b"], s["u"] = keep, number(slot[:p.nl]), slot[p.nl:], rest[2].reshape(-1, 4)
            s["m"] = (s["small"][:p.nl] + 9 * number(rest[0].reshape(-1, 6)) - 284) % Q
            y = (number(slot[:p.nl, 3:]) - Y0 - s["m"]) % Q
            s["x"] = (16 * (p.A(s["rho"], y) + s["small"][p.nl:] + 9 * rest[1] - 5 + V0) + number(s["u"])) % Q
    if level == 4:
        s["D"] = vp
    if level == 11:
        s["psi"], s["psi2"] = vp[:p.nl], vp[p.nl:]


def counts(p, level):
    """The numbers of masked, bare and plain values of a level."""
    return {0: (p.inputs, 0, 0), 1: (p.trits, p.bits, 0), 2: (2 * p.ns, p.trits, 0), 3: (0, p.ns, 0), 4: (10 * p.nk, 0, p.nk), 5: (6 * p.nk, 0, 0), 9: (p.nk, 0, 0), 10: (p.nk, 0, 0),
            11: (0, 0, p.nl + p.nk)}.get(level, (2 * p.nk, 0, 0))
