"""The parties, pools and lists of ideas/test-hidden/handed-nonces.md on real seeds, masks, points, foldings, pads, chains and marks."""
import hashlib
from collections import Counter
from itertools import combinations
from math import isqrt

from _few import rime
from _handed_prices import *
from _handed_turn import turn
from _shared_fixed import START, rest as rest_of

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, mat_vec, times = _mldsa.Q, _mldsa.ZETAS, _mldsa.mat_vec, _mldsa.times
_steer.FILTER[65], P0 = 1001, 2**255 - 171519
TW = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TW.conj())), (lambda x: (np.fft.ifft(x) * TW).real)
mirror, star = (lambda k: np.concatenate([k, [0], -k[:0:-1]])), (lambda c: np.concatenate([c[:1], -c[:0:-1]]))
obj = lambda x: np.array([int(v) for v in np.ravel(x)], dtype=object).reshape(np.shape(x))
form = lambda c: obj(times(c, star(c))[:128] * np.array([1] + [2] * 127))
weight = lru_cache(None)(lambda U, at, j, p: int(np.prod([(j - u) * pow(at - u, -1, p) for u in U], dtype=object)) % p)
xor = lambda a, b: bytes(np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8))
ROOT = next(r for r in (pow(x, (P0 - 1) // 512, P0) for x in range(2, 99)) if pow(r, 256, P0) == P0 - 1)
POWER = [pow(ROOT, e, P0) for e in range(512)]
AT = obj([[1 if t == 0 else (POWER[r * t % 512] + POWER[-r * t % 512]) % P0 for t in range(128)] for r in range(1, 256, 2)])
FANO = [tuple(int(x) + 1 for x in line) for line in "013 026 045 124 156 235 346".split()]
EARLY, LATE = dict(k=(14, 128), h=(34, 128), y=(64, 2), yy=(33, 2), z=(34, 2)), dict(a=(4, 256), w=(0, 1), e=(0, 15), s=(6, 3), t=(31, 1), tt=(16, 3))


def H(use, *parts, size=64):
    s = hashlib.shake_256()
    for p in ("handed/" + use,) + parts:
        x = b"b" + p if isinstance(p, bytes) else repr(p).encode()
        s.update(len(x).to_bytes(8, "little") + x)
    return s.digest(size)


def draw(p, n, *label):
    """The engine's rule: each value is the next string of the bit length of p that lies under p."""
    b = (p - 1).bit_length()
    count = int(1.25 * n * 2**b / p) + 24
    while True:
        raw = np.zeros((count, 32 if b <= 32 else -(-b // 8) * 8), np.uint8)
        raw[:, :b] = np.unpackbits(np.frombuffer(H(*label, size=-(-count * b // 8)), np.uint8), bitorder="little")[:count * b].reshape(count, b)
        raw = np.packbits(raw, axis=1, bitorder="little")
        x = raw.view("<u4")[:, 0].astype(np.int64) if b <= 32 else np.array([int.from_bytes(r, "little") for r in map(bytes, raw)], dtype=object)
        x = x[x < p]
        if len(x) >= n:
            return x[:n]
        count *= 2


def pieces(m, n, *label):
    """Pieces of integer masks: the step times a count of 32 fair bits less 17, two uniform values under the step, and 1."""
    x, step = np.frombuffer(H(*label, size=40 * n), "<u8").reshape(n, 5), 2**(m + 43)
    fair = obj(np.unpackbits(x[:, :1].copy().view(np.uint8)[:, :4], axis=1).sum(1).astype(np.int64) - 17)
    low = lambda a, b: obj(a % np.uint64(step)) if m <= 20 else (obj(a) + (obj(b) << 64)) % step
    return step * fair + low(x[:, 1], x[:, 2]) + low(x[:, 3], x[:, 4]) + 1


def pack(*groups):
    """Bytes for pairs (values, bits of each)."""
    s = "".join(format(int(v) % (1 << b), f"0{b}b") for x, b in groups for v in np.ravel(x))
    return int("1" + s + "0" * (-len(s) % 8), 2).to_bytes(-(-len(s) // 8) + 1, "big")[1:]


width_of = lambda n, p: (p**n - 1).bit_length()
radix = lambda x, p: pack(*(([sum(int(v) * p**t for t, v in enumerate(x[at:at + 8]))], width_of(len(x[at:at + 8]), p)) for at in range(0, len(x), 8)))      # eight residues in one number


def unradix(raw, n, p):
    s, at, out = format(int.from_bytes(b"\1" + raw, "big"), "b")[1:], 0, []
    for size_ in [8] * (n // 8) + [n % 8] * (n % 8 > 0):
        v, at = int(s[at:at + width_of(size_, p)], 2), at + width_of(size_, p)
        out += [v // p**t % p for t in range(size_)]
    return np.array(out, np.int64)


def three(n):
    """Three squares with the sum n: the values that Scan returns, by a search whose time is not fixed."""
    for y in range(isqrt(n), -1, -1):
        u = np.arange(isqrt((n - y * y) // 2) + 1)
        v = np.rint(np.sqrt(n - y * y - u * u)).astype(np.int64)
        hit = np.flatnonzero(u * u + v * v == n - y * y)
        if len(hit):
            return [y, int(u[hit[0]]), int(v[hit[0]])]


def limbs(x, P): return np.array([[int(v) >> s & (2**18 - 1) for v in x % P] for s in range(0, 72, 18)], np.int64)
def apply(O, a, P): return sum(obj(m @ x) << (18 * t + u) for u, m in ((0, O & (2**22 - 1)), (22, O >> 22)) for t, x in enumerate(limbs(a, P))) % P


def paired(c, h, P):
    """The 128 values v with <kappa c, h> = <kappa, v> modulo P, for each self-adjoint kappa."""
    g = sum(obj(x) << 18 * t for t, x in enumerate(times(star(c), limbs(h, P).ravel()).reshape(4, 256)))
    return np.concatenate([g[:1], g[1:128] - g[:128:-1]]) % P


@lru_cache(None)
def basis(among, j, p, count):
    """The lowest coefficients of the polynomial that is 1 at j and 0 at the other members."""
    c = np.ones(1, dtype=object)
    for u in among:
        c = c if u == j else np.convolve(c, obj([-u, 1])) * pow(j - u, -1, p) % p
    return list(c[:count])


def claim(x, shift, top, Qs, coins):
    """All equations of one prover as <X, Y> = Z. It is affine in the entries, so it serves values and points alike."""
    X, Y, Z, b = [], [], 0, iter(coins)
    if "k" in x:
        w, kz, (b2, b3), R1 = obj([next(b) for _ in range(128)]), AT @ x["k"] % P0, (next(b), next(b)), top**2 - 49 * x["h"][0]
        X += [kz, x["y"], x["yy"], [R1], x["h"][1:]]
        Y += [w * kz, x["y"] * (b2, b3), x["yy"] * (b2, b3), [-b3 * 2**36 * 10**4 * R1], b3 * 2**37 * 4476**2 * x["h"][1:]]
        Z += w @ (AT @ x["h"] % P0) + b2 * (2**88 * R1 - x["z"][0]) - b3 * x["z"][1]
    for k, s in enumerate(shift):
        e, r, (b1, b3), w = np.append(1 - x["e"][k].sum(), x["e"][k]), x["u"][k] + s - 2**32 * x["w"][k, 0], (next(b), next(b)), obj([next(b) for _ in range(16)])
        X += [x["a"][k], x["s"][k], e, [r], x["t"][k], x["tt"][k]]
        Y += [4 * b1 * x["a"][k], b1 * x["s"][k], w * e, [-4 * b3 * (e @ obj(START[:16]) - e.sum() - r)], b3 * x["t"][k], b3 * x["tt"][k]]
        Z += b1 * (4 * (e @ obj(Qs)) + 1) + w @ e + b3
    X, Y = (np.concatenate([np.array(v, dtype=object) for v in u + [[last]]]) % P0 for u, last in ((X, x["last"]), (Y, 0)))
    fill = np.zeros((1 << (len(X) - 1).bit_length()) - len(X), dtype=object)
    return np.concatenate([X, fill]), np.concatenate([Y, fill]), Z % P0


def fold(X, Y, Z, h, mask, sent=None):
    """The halvings. The prover (sent = None) gets its message, and a verifier its point of the check value."""
    out, half = [], pow(2, -1, P0)
    for level in range(len(X).bit_length() - 1):
        m = len(X) // 2
        dX, dY = X[m:] - X[:m], Y[m:] - Y[:m]
        if sent is None:
            out += [(X[:m] @ Y[:m] - mask[2 * level]) % P0, ((X[m:] + dX) @ (Y[m:] + dY) - mask[2 * level + 1]) % P0]
        pair = (sent or out)[2 * level:2 * level + 2]
        g0, g2, h = pair[0] + mask[2 * level], pair[1] + mask[2 * level + 1], H("fold", level, h, pair)
        t = draw(P0, 1, "fold", h)[0]
        X, Y = (X[:m] + t * dX) % P0, (Y[:m] + t * dY) % P0
        Z = (g0 * (t - 1) * (t - 2) * half - (Z - g0) * t * (t - 2) + g2 * t * (t - 1) * half) % P0
    return out + [X[0]] if sent is None else (draw(P0, 1, "fold", h, sent[-1])[0] * (X[0] - sent[-1]) + sent[-1] * Y[0] - Z) % P0


class World:
    def __init__(W, name, corrupt, seed, drop=()):
        row, g = ROWS[name], fitted(name, False)
        W.row, W.N, W.T, W.f, W.n, W.g, W.C, W.drop, W.rng = row, row[1], row[3], row[4], row[5], g, set(corrupt), set(drop), np.random.default_rng(seed)
        W.all, W.named, W.setup, W.kid = tuple(range(1, W.N + 1)), row[0] == "A", W.rng.bytes(64), W.rng.bytes(64)
        W.seed, W.pair = {U: W.rng.bytes(32) for U in combinations(W.all, W.f)}, {x: W.rng.bytes(32) for x in combinations(W.all, 2)}
        W.g2, W.sigma, W.P, W.L = scales(g["L"], g["aim"])
        W.non = next(x for x in range(2, 99) if pow(x, (W.P - 1) // 2, W.P) != 1)
        W.p1, W.p2, W.pp, W.lanes = g["p1"], g["p2"], g["p1"] * g["p2"], [-1 - s for s in range(W.T - W.f)]
        W.var0 = np.repeat([g["v1"], g["dev"][1]**2 // W.n - ceil(4.0**(23 - g["cell"]) / 12)], [5, 6])[:, None].astype(float)
        W.var, W.cells, W.Q, W.up = W.var0 + 256, 2**g["cell"], shells(g["aim"]), ceil((g["level"] + g["eta"]) / W.L * 2**40)
        W.x, W.bt = np.arange(-256, 257), int(VARPI * g["b"])
        blocks = FANO if W.named else [tuple(j for j in W.all if (j - 1) % W.n != t) for t in range(W.n)]      # a piece is held outside its block
        W.active = [A for A in combinations(W.all, W.n) if not any(set(A) <= set(U) for U in blocks)]
        while True:
            s = W.rng.integers(-4, 5, (len(blocks), 11, 256))
            W.part = {(A, i): W.shape(sum(6 // len(set(A) - set(U)) * x for U, x in zip(blocks, s) if i not in U)) for A in W.active for i in A}
            if all(W.part.values()):
                break
        W.s, rho = s.sum(0).ravel(), W.rng.bytes(32)
        W.ahat = _mldsa.expand_a(PS, rho)
        W.t1, t0 = _mldsa.power2round((mat_vec(W.ahat, W.s[:1280], ZETAS) + W.s[1280:]) % Q)
        W.pk, W.key = _mldsa.pk_encode(rho, W.t1), _steer.Key(PS, W.ahat, t0, g["dev"][1], flips=6)
        W.mark, W.frames, W.sent, W.item, W.count = {j: {} for j in W.all}, {j: set() for j in W.all}, {j: Counter() for j in W.all}, {}, 0

    def shape(W, six):
        """A rest, given as six times its value, with its integer kappa; None if it fails the key check."""
        x = fft(six / 6)
        term = abs(x)**2 / W.var0
        goal = VARPI * np.sqrt(term.sum(0) / (1 - W.g["omega"]**2))
        k = np.rint(ifft(goal)[:128]).astype(np.int64)
        k[0] += int(np.ceil((goal - fft(mirror(k)).real).max())) + 1
        hat, sq = fft(mirror(k)).real / VARPI, np.convolve(mirror(k), mirror(k))
        h = obj((sq[:256] - np.append(sq[256:], 0))[:128])
        R1 = W.bt**2 - 49 * h[0]
        two = 2**88 * R1, 2**36 * ((100 * R1)**2 - 2 * 4476**2 * (h[1:] @ h[1:]))
        if min(two) >= 0 and (term[:5].sum(0) <= W.g["rho"] * hat**2).all():
            y, yy, z = map(obj, zip(*map(rest_of, two)))
            return dict(s=six / 6, share=six[:5].ravel() * pow(6, -1, W.pp) % W.pp, x=x, hat=hat, k=obj(k), h=h, y=y, yy=yy, z=z)

    def send(W, j, use, *data):
        W.sent[j][use] += sum(map(len, data))
        return b"".join(data)

    def field(W, x, p): return pack((x, 256 if p == P0 else 72))

    def sources(W, make, use, *label, owner=None):
        """(sets, pieces) over the sets without the owner. The label of a stream names its use, the set-up, the set, the input and the place."""
        sets_ = [U for U in W.seed if owner not in U]
        return sets_, np.array([make(use, W.seed[U], W.setup, U, *label) for U in sets_])

    def points(W, src, among, p, at=0): return {j: np.array([weight(U, at, j, p) for U in src[0]], src[1].dtype) @ src[1] % p for j in among}
    def drawn(W, among, p, n, use, *label, owner=None): return W.points(W.sources(lambda *x: draw(p, n, *x), use, *label, owner=owner), among, p)
    def value(W, p, n, use, *label, owner=None): return W.sources(lambda *x: draw(p, n, *x), use, *label, owner=owner)[1].sum(0) % p
    def crt(W, *x): return (draw(W.p1, 1280, *x, W.p1) * (W.p2 * pow(W.p2, -1, W.p1)) + draw(W.p2, 1280, *x, W.p2) * (W.p1 * pow(W.p1, -1, W.p2))) % W.pp
    def pad(W, j, among, p, n, use, *label): return sum((1 if j < l else -1) * draw(p, n, use, W.pair[x], W.setup, x, *label) for l in among if l != j for x in [(min(j, l), max(j, l))]) % p
    def lag(W, j, among, p): return weight(tuple(u for u in among if u != j), j, 0, p)
    def toward(W, j, among, y, d, g, t): return (basis(among, j, W.P, W.f + 1)[t] * y + ("padded y" not in W.drop) * W.pad(j, among, W.P, 4, "coefficient", d, g, t)) % W.P      # step 4: the term of j for coefficient t of y_g

    def mul(W, a, b):
        """The product in F_P[X] / (X^4 - g)."""
        full = np.append(np.convolve(a, b), 0)
        return (full[:4] + W.non * full[4:]) % W.P

    def latent(W, l):
        """A vector in shell l: draws at a wider deviation, kept with the chance that undoes the tilt."""
        lo, hi = (W.Q[l - 1] - 0.5 if l else -1), W.Q[l] - 0.5
        wide = max(1.0, (lo + hi) / 2 / (256 * W.sigma**2)) if l > 4 else 1.0
        mass, t = np.exp(-W.x**2 / (2 * W.sigma**2 * wide)), (1 - 1 / wide) / (2 * W.sigma**2)
        while True:
            a = W.rng.choice(W.x, (64, 256), p=mass / mass.sum())
            size_ = (a * a).sum(1) - W.rng.random(64)
            good = (size_ > lo) & (size_ <= hi) & (W.rng.random(64) < np.exp(-t * (size_ - lo)))
            if good.any():
                return a[good.argmax()]

    def shell(W, rank): return max(l for l in range(16) if rank < START[l])
    def words(W, *label, n=8800): return np.stack([np.frombuffer(H("twist", *label, s, size=8 * n), "<u8") for s in range(4)], 1).ravel()
    def rotation(W, *label): return turn(W.words(*label))

    def nonce(W, p, a, O, residue, back=None):
        """The first part from its own distribution, on the class, and then the second part given the first."""
        w, step = p["x"] / p["hat"], 1.7 * W.p1
        centre = w * fft(np.linalg.solve(O.T / 2.0**NU, a / W.sigma) if back is None else back @ a / W.sigma)

        def thin(v, w):
            n0, e = fft(W.rng.standard_normal(w.shape) * sqrt(v)), (abs(w)**2).sum(0)
            return n0 - (1 - np.sqrt(1 - e / v)) * w * (w.conj() * n0).sum(0) / e
        v1, v2, e1 = W.var[0, 0], W.var[-1, 0], (abs(w[:5])**2).sum(0)
        mid = ifft(centre[:5] + thin(v1 - step**2, w[:5])).ravel()
        base = np.rint((mid - residue) / W.p1)[:, None] + np.arange(-14, 15)
        mass = np.exp(-(base * W.p1 + (residue - mid)[:, None])**2 / (2 * step**2)).cumsum(1)
        y = (base[np.arange(1280), (mass < W.rng.random(1280)[:, None] * mass[:, -1:]).sum(1)] * W.p1 + residue).astype(np.int64)
        pull = (w[:5].conj() * (fft(y.reshape(5, 256)) - centre[:5])).sum(0) / (v1 - e1)
        return np.concatenate([y, np.rint(ifft(centre[5:] - w[5:] * pull + thin(v2, w[5:] * np.sqrt(v1 / (v1 - e1))))).astype(np.int64).ravel()])

    def toss(W, among, step, number, label, victim=None):
        """Each party sends its point and tests the polynomial that returns. The victim is shown another one through its own point."""
        pts = W.drawn(among, P0, 1, "toss", label)
        for j in among:
            W.send(j, step, W.field(pts[j], P0))
        true = [sum(basis(among[:W.f + 1], j, P0, W.f + 1)[t] * pts[j][0] for j in among[:W.f + 1]) % P0 for t in range(W.f + 1)]
        shown = {j: [(true[0] - j) % P0, (true[1] + 1) % P0] + true[2:] if j == victim else true for j in among}
        assert all(len(c) == W.f + 1 and (sum(x * j**t for t, x in enumerate(c)) - pts[j][0]) % P0 == 0 for j, c in shown.items())
        return {j: H("turn", number, label, c) for j, c in shown.items()}

    def verdict(W, among, pd, p, n, delta, times_):
        """Each party sends a term toward each other party, which is ready if the reply and its own term cancel."""
        out = True
        for v in among:
            blind = W.drawn(among, p, n, "blind", pd, p, v)
            term = {j: (W.lag(j, among, p) * times_(blind[j], delta[j]) + W.pad(j, among, p, n, "verdict", pd, p, v)) % p for j in among}
            for j in set(among) - {v}:
                W.send(j, 5, W.field(term[j], p))
            out &= v in W.C or not (sum(term.values()) % p).any()
        return out

    def enter(W, i, among, x, kinds, K, use, *label):
        """Entries of i under integer masks: (message, sent values, points modulo P0, points modulo P), or None if a value does not fit."""
        groups, sent, at0, at1 = [], {}, {}, {}
        for name, (m, n) in kinds.items():
            src, b, mid = W.sources(lambda *l: pieces(m, n * K, *l), use, *label, i, name, owner=i), bits(m, W.N, W.f, 43), 2**31 * (name == "u")
            v = sent[name] = obj(x[name]).ravel() - mid + src[1].sum(0)
            if max(v) >= 2**(b - 1) or min(v) < -2**(b - 1):
                return None
            groups.append((v, b))
            for p, out in ((P0, at0), (W.P, at1))[:1 + (name in "kha")]:
                out[name] = {j: ((v + mid - y) % p).reshape(np.shape(x[name])) for j, y in W.points(src, among, p).items()}
        return pack(*groups), sent, at0, at1

    def pool(W, K, A, among=None, frame=None, error=None, split=False, victim=None, cheat=None):
        """Steps 1 to 9. error: (g, i, vector) that the coordinator adds to a reply of step 3. victim: is shown a false second toss. cheat(a) changes the latents of each cheater.
        Gives the record of the pool, whose 'free' lists the attempts that all preparers but the victim hold, or None."""
        P, M, part = W.P, among or W.all, {i: W.part[A, i] for i in A}
        if not set(A) <= set(M) or len(M) != (W.T if W.named else W.N) or frame and (frame["A"], frame["M"]) != (A, M) or frame and any(frame["pd"] not in W.frames[j] for j in M):
            return None
        keep = M[:len(M) - W.T + W.f + 1]
        pid = H("pool", W.kid, W.setup, A, K, [W.send(j, 1, H("fresh", W.rng.bytes(64), size=32)) for j in M], M if W.named else (), frame["pd"] if frame else b"")
        x, early, msg = {i: dict(u=W.rng.integers(2**32, size=K)) | ({} if frame else {n: part[i][n] for n in EARLY}) for i in A}, {}, {}
        for i in A:      # step 2
            early[i] = W.enter(i, M, x[i], dict(u=(31, K)) | ({} if frame else EARLY), 1, "early", pid)
            sigma = None if frame else W.sources(W.crt, "share", pid, i, owner=i)
            hat = None if frame else (part[i]["share"] - sigma[1].sum(0)) % W.pp
            msg[i], x[i]["sigma"], x[i]["hat"] = W.send(i, 2, early[i][0], b"" if frame else radix(hat, W.pp)), sigma, hat
        lst = H("list", 1, pid, msg)
        tr1 = W.toss(M, 3, 1, lst)[M[0]]
        if frame:
            d4, own = H("d4", tr1), b""
        else:            # step 3: the products; step 4: the coefficients of y_g
            kap = {(j, i): early[i][3]["k"][j] for j in M for i in A}
            ext = lambda n, *place: {j: v.reshape(n, 4) for j, v in W.drawn(M, P, 4 * n, "lasting", pid, *place).items()}
            lam, r, one = ({(j, g): v[0] for g in keep for j, v in ext(1, name, g).items()} for name in ("lambda", "r", "rho"))
            rho = {(j, g, i): v for g in keep for i in A for j, v in ext(128, "rho", g, i).items()}
            term = {(j, g, i): (W.lag(j, M, P) * (kap[j, i][:, None] * lam[j, g] - rho[j, g, i]) + W.pad(j, M, P, 512, "product", lst, g, i).reshape(128, 4)) % P for j in M for g in keep for i in A}
            term |= {(j, g, 0): (W.lag(j, M, P) * (W.mul(lam[j, g], r[j, g]) - one[j, g]) + W.pad(j, M, P, 4, "product", lst, g, 0)) % P for j in M for g in keep}
            for (j, g, i), v in term.items():
                W.send(j, 3, W.field(v, P))
            e = {(g, i): sum(term[j, g, i] for j in M) % P for g in keep for i in A + (0,)}
            if error:
                e[error[:2]] = (e[error[:2]] + error[2]) % P
            mac, d4 = {y: (rho[y] + e[y[1:]]) % P for y in rho}, H("d4", tr1, b"".join(W.field(v, P) for v in e.values()))
            gamma = lambda d: {(g, i): draw(P, 512, "gamma", d, g, i).reshape(128, 4) for g in keep for i in A}
            gam = gamma(d4)
            y = {(j, g): (r[j, g] + sum(gam[g, i].T @ kap[j, i] for i in A)) % P for j in M for g in keep}
            if split:      # parties 3 and 4 are shown unequal replies, so their digests and weights differ
                d, gams = {3: d4, 4: H("d4", tr1, b"another reply")}, {3: gam, 4: gamma(H("d4", tr1, b"another reply"))}
                bare = {j: (r[j, 1] + sum(gams[j][1, i].T @ kap[j, i] for i in A)) % P for j in d}
                return pid, d, {j: W.toward(j, M, bare[j], d[j], 1, 0) for j in d}, gams, {i: early[i][1]["k"] for i in A}
            term = {(j, g, t): W.toward(j, M, y[j, g], d4, g, t) for j in M for g in keep for t in range(W.f + 1)}
            for (j, g, t), v in term.items():
                W.send(j, 4, W.field(v, P))
            poly = {g: [sum(term[j, g, t] for j in M) % P for t in range(W.f + 1)] for g in keep}
            assert all(not ((sum(v * j**t for t, v in enumerate(poly[g])) - y[j, g]) % P).any() for g in keep for j in M)
            own = b"".join(W.field(v, P) for g in keep for v in poly[g])
        shift, late, proof, masks, first = {i: [int(W.words(tr1, k, i, n=1)[0]) % 2**32 for k in range(K)] for i in A}, {}, {}, {}, {}
        for i in A:      # step 4: latents, late entries and the folding
            rank = [(int(u) + s) % 2**32 for u, s in zip(x[i]["u"], shift[i])]
            l = list(map(W.shell, rank))
            a = np.array([W.latent(t) for t in l])
            gap_ = [4 * (W.Q[t] - int(v @ v)) + 1 for t, v in zip(l, a)]
            big = [4 * r_ * (START[t] - 1 - r_) + 1 for t, r_ in zip(l, rank)]
            x[i] |= dict(a=cheat(a) if cheat and i in W.C else a, w=[[(int(u) + s) >> 32] for u, s in zip(x[i]["u"], shift[i])], e=[[int(t == s) for s in range(1, 16)] for t in l],
                         s=list(map(three, gap_)), t=[[isqrt(b) & ~1] for b in big], tt=[three(b - (isqrt(b) & ~1)**2) for b in big])
            late[i] = W.enter(i, M, x[i], LATE, K, "late", d4)
            masks[i] = W.sources(lambda *l_: draw(P0, 2 * levels(K, not frame) + 1, *l_), "late", d4, i, "folding", owner=i)
            first[i], mask = H("fold", pid, i, d4, msg[i], late[i][0]), masks[i][1].sum(0) % P0
            entries = {n: obj(x[i][n]) for n in early[i][2] | late[i][2]}
            proof[i] = fold(*claim(entries | dict(last=mask[-1]), shift[i], W.bt, W.Q, draw(P0, 130 + 18 * K, "fold", first[i])), first[i], mask)
            W.send(i, 4, late[i][0], W.field(proof[i], P0))
        pd = H("view", d4, [late[i][0] for i in A], proof, own)
        delta, weights = {j: 0 for j in M}, draw(P0, W.n, "view", pd)
        for i, w in zip(A, weights):      # step 5
            coins = draw(P0, 130 + 18 * K, "fold", first[i])
            for j, mask in W.points(masks[i], M, P0).items():
                delta[j] += w * fold(*claim({n: v[j] for n, v in (early[i][2] | late[i][2]).items()} | dict(last=mask[-1]), shift[i], W.bt, W.Q, coins), first[i], mask, proof[i])
        ready = W.verdict(M, pd, P0, 1, delta, lambda b, d: b * d) or "folding" in W.drop
        if not frame:
            dot = lambda u, v: sum(W.mul(u[t], v[t]) for t in range(128)) % P
            delta = {j: sum(W.mul(draw(P, 4, "view", pd, g), (one[j, g] + e[g, 0] + sum(dot(gam[g, i], mac[j, g, i]) for i in A) - W.mul(poly[g][0], lam[j, g])) % P) for g in keep) % P for j in M}
            ready &= W.verdict(M, pd, P, 4, delta, W.mul) or "products" in W.drop
        tr2 = W.toss(M, 5, 2, pd, victim)
        if not ready:
            return None
        if not frame:      # step 6
            lanes = {at: [W.points(x[i]["sigma"], M, W.pp, at) for i in A] for at in W.lanes}
            frame = dict(A=A, M=M, pd=pd, kap=kap, mac=mac, lam=lam, hat=sum(x[i]["hat"] for i in A) % W.pp, H={j: sum(early[i][3]["h"][j] for i in A) % P for j in M},
                         sigma={(j, at): sum(v[j] for v in lanes[at]) % W.pp for j in M for at in W.lanes})
            for j in M:
                W.frames[j].add(pd)
        true, wide, made, cells, flags, Y = tr2[min(set(M) - {victim})], (Q - 1) // W.cells, [], {i: [] for i in A}, {i: [] for i in A}, {i: [] for i in A}
        for k in range(K):      # steps 6 and 7
            O, m = {i: W.rotation(true, k, i) for i in A}, {i: W.sources(W.crt, "class", pd, i, 0 if "fresh m" in W.drop else k, owner=i) for i in A}
            ybar = {i: W.nonce(part[i], x[i]["a"][k], O[i] if i != victim else W.rotation(tr2[i], k, i), -m[i][1].sum(0) % W.p1) for i in A}
            for i in A:
                image = (mat_vec(W.ahat, ybar[i][:1280], ZETAS) + ybar[i][1280:]) % Q
                flags[i].append(int((image == Q - 1).any()))
                cells[i].append(image // wide * (1 - flags[i][-1]))
                Y[i].append((ybar[i][:1280] + m[i][1].sum(0)) % W.p2)
            lane = [[W.points(m[i], M, W.pp, at) for at in W.lanes] for i in A]
            made.append(dict(frame=frame, pid=pid, h={(j, i): apply(O[i], late[i][3]["a"][j][k], P) for j in M for i in A}, Y=sum(Y[i][k] for i in A) % W.p2,
                             m={j: sum(np.choose(np.arange(1280) % len(W.lanes), [v[j] for v in u]) for u in lane) % W.pp for j in M},
                             truth=dict(y=sum(ybar.values()), h={i: obj(O[i]) @ obj(x[i]["a"][k]) for i in A})))
        sd = {i: W.rng.bytes(48) for i in A}
        cm = lambda i, s: H("commit", pid, i, s)
        cover = lambda i, s: draw(W.cells, 1536 * K, "commit", pid, i, s, "pad").reshape(K, 1536)
        padded = {i: (np.array(cells[i]) + cover(i, sd[i])) % W.cells for i in A}
        for i in A:
            W.send(i, 7, *(radix(v, W.p2) for v in Y[i]), cm(i, sd[i]), pack((padded[i], W.g["cell"])), pack((flags[i], 1)))
        total = sum(padded.values()) % W.cells
        ct = {j: H("content", tr2[j], [cm(i, sd[i]) for i in A], flags, H("sum", pid, total.tobytes())) for j in M}
        tag = lambda i, j, c: H("tag", W.pair[min(i, j), max(i, j)], W.setup, (min(i, j), max(i, j)), c, i, j, size=32)
        tags = {(i, j): W.send(i, 8, tag(i, j, ct[i])) for i in A for j in M if j != i}      # step 8
        for i in A:
            W.send(i, 8, sd[i])
        took = [j for j in M if "tags" in W.drop or all(tags[i, j] == tag(i, j, ct[j]) for i in A if i != j)]      # step 9
        opened, free = (total - sum(cover(i, sd[i]) for i in A)) % W.cells, [(pid, k) for k in range(K) if not any(flags[i][k] for i in A)]
        for name in free:
            W.item[name] = made[name[1]] | dict(w=(wide * opened[name[1]] + W.n * wide // 2) % Q, da={j: H("attempt", ct[j], name[1]) for j in took}, M=M)
            for j in took:
                W.mark[j][name] = "free"
        return dict(frame=frame, free=free * (set(took) >= set(M) - W.C - {victim}))

    def new(W, kind, among):
        """An ideal kit or a coin, with its values from seeds."""
        W.count += 1
        name = (kind, W.count)
        W.item[name] = dict(M=among)
        if kind == "kit":
            r, E = int(W.value(W.P, 1, "kit", name)[0]), int(W.rng.exponential() * 2**22 / W.L)
            W.item[name] |= dict(o=((r * 2**22 + int(W.rng.integers(2**62)) * W.P // 2**62) // W.P + E % 2**15) % 2**22, hi=min(E >> 15, G - 1 - W.g["k0"]), dealt={})
        for j in among:
            W.mark[j][name] = "free"
        return name

    def bit(W, kit, j0, j):
        """The point of j on the verdict bit j0 (j = 0: the bit)."""
        x = W.item[kit]
        b = int(((x["o"] >> 15) - j0 - W.g["k0"] - 1) % G + W.g["k0"] + 1 - G + x["hi"] >= 0)
        return sum(v * j**t for t, v in enumerate(x["dealt"].setdefault(j0, [b] + list(draw(P0, W.f, "dealt", W.rng.bytes(16)))))) % P0

    def index(W, D): return -(-G * ((int(D) << 40) + W.up * W.P) // (W.P << 40)) % G

    def pick(W, kappa, d1, i, name, mu):
        plus = draw(9, 1280, "shift", kappa, d1, i) - 4
        offset, w1, ct, c = _steer.steer(W.key, mu, (W.item[name]["w"] + mat_vec(W.ahat, plus, ZETAS)) % Q)
        return dict(plus=plus + offset, w1=w1, ct=ct, c=c, name=(ct, offset.tobytes()))

    def total(W, S, use, p, n, term, *label):
        """Each signer sends its weighted term plus a pad; gives the sum."""
        sent = {j: (W.lag(j, S, p) * term(j) + W.pad(j, S, p, n, use, W.kid, *label)) % p for j in S}
        for j in S:
            W.send(j, use, W.field(sent[j], p))
        return sum(sent.values()) % p

    def refuses(W, S, pos, coin):
        """The tests of the honest signers on a List request."""
        items, att = [x for y in pos for x in y] + [coin], [W.item[x] for x, _ in pos]
        one_pool, kept = len({a["frame"]["pd"] if "one pool" in W.drop else a["pid"] for a in att}) == 1, W.named and "set" not in W.drop
        return len(set(items)) < len(items) or len(pos) > LONG or not one_pool or any(W.mark[j].get(x) != "free" or kept and W.item[x]["M"] != S for j in S if j not in W.C for x in items)

    def sign(W, S, msg, pos, step, ahead=True, four=False, lie=None, show=None):
        """One list. lie(D) gives the reported values, and show(R, j) the key that signer j is shown in four rounds. Gives a record of the run, or None at a refusal."""
        P, coin, mu, lanes = W.P, W.new("coin", W.item[pos[0][0]]["M"]), _mldsa.message_hash(W.pk, b"", msg), len(W.lanes)
        items, att, bundles = [x for y in pos for x in y] + [coin], [W.item[x] for x, _ in pos], -(-1280 // lanes)
        if W.refuses(S, pos, coin):
            return None
        for j in S:
            W.mark[j].update({x: "listed" for x in items} | {coin: "spent"})
        d = d1 = H("list", W.kid, S, mu, four, coin, [(a["da"][max(set(S) - W.C)], kit) for a, (_, kit) in zip(att, pos)])
        kp, xi, blind = W.drawn(S, P0, 2, "coin", coin), {l: W.drawn(S, P0, 1, "key", coin, l, owner=l) for l in S}, {l: W.drawn(S, P0, 2, "blind", coin, l) for l in S}
        reply = kappa = tuple(W.total(S, "list", P0, 2, kp.get, d))
        ch, seen = {j: H("chain", d1, j, W.value(P0, 1, "key", coin, j, owner=j)[0]) for j in S}, None
        R = dict(rounds=1, steps=0, bodies=0, kits=0, tested=[], sig=None, opened=[], toward={}, S=S, pos=pos, kept={}, key={}, sums={}, picks={})
        pk, g, val, I, at, size_ = {}, {}, {}, range(0), 0, len(radix(np.zeros(bundles), W.pp))
        while "at" not in R and (I or at < len(pos)):
            J = range(at, min(at + step * (ahead or not I), len(pos)))      # the positions that this request names for a Mask
            pk |= {i: W.pick(kappa, d1, i, pos[i][0], mu) for i in J}
            d, at, R["rounds"] = H("step", d, reply, len(J), [pk[i]["name"] for i in J]), J.stop, R["rounds"] + 1
            if I:
                seen = seen or {l: H("chain", d1, l, W.total(S, "list", P0, 1, lambda j: xi[l][j] + blind[l][j] @ (kp[j] - kappa), d, l)[0]) for l in S}
                W.release(R, I, d, pk, g, val, D, reply, ch, seen, four, size_)
            for i in J:
                a, r = att[i], W.drawn(S, P, 1, "kit", pos[i][1])
                for j in S:
                    W.mark[j][pos[i][1]] = "masked"
                    g[j, i] = {n: paired(pk[i]["c"], a["h"][j, n], P) for n in a["frame"]["A"]}
                    val[j, i] = (("H" not in W.drop) * W.g2 * (form(pk[i]["c"]) @ a["frame"]["H"][j]) + r[j][0]) % P
            D = {i: int(W.total(S, "mask", P, 1, lambda j: val[j, i] + sum(att[i]["frame"]["kap"][j, n] @ v for n, v in g[j, i].items()), d, i)[0]) for i in J}
            reply, I, R["kits"], R["sums"], R["picks"] = lie(D) if lie and J else D, J, R["kits"] + len(J), R["sums"] | D, pk
        i = R.get("at", 0)
        true = [j for j in S if (show or "at" in R) and (show(R, j) if show else R["key"][i][j]) == R["kept"][j, i][0]]      # the signers that are shown their accept key
        if four and (show or "at" in R):      # the fourth round: such a signer sends its point, once, and reclaims
            pts = {j: W.send(j, "point", xor(xor(R["kept"][j, i][1], R["rest"][j, i][0]), R["rest"][j, i][1])) for j in true}
            R["rounds"], R["answers"] = R["rounds"] + 1, len(pts)
            if len(pts) == len(S):
                W.finish(R, i, pk[i], {j: xor(xor(pts[j], R["streams"][j][0][8:]), R["streams"][j][1][32 * len(S) + 8:]) for j in S})
        for j in S:      # Reclaim
            for t, (name, kit) in enumerate(pos):
                back = j in true and t > i
                W.mark[j][name], W.mark[j][kit] = ("free" if back else "spent"), ("free" if back and W.mark[j][kit] == "listed" else "spent")
        for j in set(W.all) - set(S):      # absent parties are told to spend what was used
            W.mark[j].update({x: "spent" for x in items if W.mark[S[0]][x] == "spent"})
        return R

    def release(W, R, I, d, pk, g, val, D, shown, ch, seen, four, size_):
        """Release on the positions I, and what the coordinator reads from it."""
        S, pos, P, lanes = R["S"], R["pos"], W.P, len(W.lanes)
        w, first = {i: obj([1, 0, 0, 0]) if "weights" in W.drop else draw(P, 4, "weight", d, i) for i in I}, pos[I[0]][1]
        for k in S[:W.f + 1]:
            key, fr = W.drawn(S, P, 4, "keeper", first, k, owner=k), {i: W.item[pos[i][0]]["frame"] for i in I}
            term = lambda j: key[j] + sum(W.mul(w[i], (sum(fr[i]["mac"][j, k, n].T @ v for n, v in g[j, i].items()) + fr[i]["lam"][j, k] * (val[j, i] - shown[i])) % P) for i in I)
            R["toward"][k] = (W.total(S, "keeper", P, 4, term, d, k), w, pk, first)
            ch[k], seen[k] = H("chain", ch[k], list(W.value(P, 4, "keeper", first, k, owner=k))), H("chain", seen[k], list(R["toward"][k][0]))
        R["steps"] += 1
        for i in I:
            (name, kit), c, a, body = pos[i], pk[i]["c"], W.item[pos[i][0]], {}
            src = {(l, x): W.sources(lambda *y: draw(P0, 1, *y), x, kit, l, owner=l) for l in S for x in ("reject", "gap")}
            pts = {x: W.points(v, S, P0) for x, v in src.items()}
            for j in S:
                terms = [(W.lag(j, S, P0) * (pts[l, "reject"][j] + W.bit(kit, W.index(shown[i]), j) * pts[l, "gap"][j]) + W.pad(j, S, P0, 1, "seed", W.kid, d, i, l))[0] % P0 for l in S]
                each = [weight(tuple(t for t in W.lanes if t != at), at, j, W.pp) * np.append((times(c, a["frame"]["sigma"][j, at]) - a["m"][j]) % W.pp, [0] * lanes) % W.pp for at in W.lanes]
                point = radix(sum(np.append(x[:1280], [0] * lanes)[s::lanes][:-(-1280 // lanes)] for s, x in enumerate(each)) % W.pp, W.pp)
                k0, k1 = src[j, "reject"][1].sum() % P0, (src[j, "reject"][1].sum() + src[j, "gap"][1].sum()) % P0
                lock, outer = H("lock", d, i, j, k1, size=size_ + 8 * four), H("body", d, i, ch[j], size=32 * len(S) + size_ + 8 * four)
                text = W.field(terms, P0) + (lock[:8] if four else xor(point, lock))
                body[j], ch[j], R["kept"][j, i] = W.send(j, "body", xor(text, outer[:len(text)])), H("chain", ch[j], k0), (k1, point)
                R.setdefault("rest", {})[j, i] = lock[8:], outer[len(text):]
            R["bodies"] += 1
            if "at" in R:
                continue
            outer = {j: H("body", d, i, seen[j], size=32 * len(S) + size_ + 8 * four) for j in S}
            text = {j: xor(body[j], outer[j][:len(body[j])]) for j in S}
            key = R["key"][i] = {l: sum(int.from_bytes(text[j][32 * n:32 * n + 32], "big") for j in S) % P0 for n, l in enumerate(S)}
            lock = {j: H("lock", d, i, j, key[j], size=size_ + 8 * four) for j in S}
            R["tested"].append(name)
            R.setdefault("bits", {})[i] = W.bit(kit, W.index(D[i]), 0)
            if four and all(text[j][32 * len(S):] == lock[j][:8] for j in S):
                R["at"], R["streams"] = i, {j: (lock[j], outer[j]) for j in S}
            elif not four:
                W.finish(R, i, pk[i], {j: xor(text[j][32 * len(S):], lock[j]) for j in S})
            seen |= {j: H("chain", seen[j], key[j]) for j in S}

    def finish(W, R, i, pk, raw):
        """The coordinator reads the lanes and adds what it kept. The sum is short only at a pass."""
        S, a, c = R["S"], W.item[R["pos"][i][0]], pk["c"]
        pts = {j: unradix(raw[j], -(-1280 // len(W.lanes)), W.pp) for j in S}
        at = np.stack([sum(weight(tuple(u for u in S if u != j), j, s, W.pp) * pts[j] % W.pp for j in S) % W.pp for s in W.lanes], 1).ravel()[:1280]
        z = (at + times(c, a["frame"]["hat"]) + a["Y"] * W.p1 * pow(W.p1, -1, W.p2)) % W.pp
        whole = (z + pk["plus"] + W.pp // 2) % W.pp - W.pp // 2
        if whole.std() < 200000:
            R["opened"].append((i, whole - pk["plus"], c, R["bits"][i]))
            R["sig"], R["at"] = _steer.combine(PS, W.ahat, W.t1, pk["w1"], pk["ct"], c, whole % Q), i
