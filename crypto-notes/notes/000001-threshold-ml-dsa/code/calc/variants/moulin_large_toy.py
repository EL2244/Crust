"""A model of Serac for large groups (proofs/serac-large.md) at full size, under a stock verifier.

Run:  python3 moulin_large_toy.py   (about six minutes on four cores, in 4 GB)

The engine and key generation are ideal. Batches run on values: table, coin, cores with f + 1 summands, carry and the drawn dither. Their
outputs are dealt as points, packed or single, and tags are formed from the points of all holders. Terms, top, low part, mask, screens,
lists and locks run on points, pads and MACs. Floats stand for exact Gaussians, SHAKE256 for the PRF, and the coin is the long one.
All parties share one state, in which a pool holds the free items, and only keeper 0 makes the tests of step 4b. 'drop' names rules that
are left out. A move reads messages and the points and keys of signers 1 to f. Its judge reads true values, and where it asks for a
release that the test passes or refuses, the move runs on each release until such a one comes.
"""
import hashlib
import importlib
import sys
import warnings
from functools import lru_cache
from math import ceil, exp
from multiprocessing import Pool
from pathlib import Path
from types import SimpleNamespace as Box

from _moulin_large import *

warnings.simplefilter("ignore")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
globals().update({k: v for k, v in vars(importlib.import_module("_mldsa")).items() if not k.startswith("_")})
TB = {"__name__": "table"}
exec((Path(__file__).resolve().parent / "moulin_cores_table.py").read_text().split('print("1. The key test')[0], TB)
ps, q, mpf, mexp, SCALE, I, bad = SETS[65], Q, TB["mpf"], TB["mexp"], 480, np.int64, []
MASS = [v >> max(v.bit_length() - 54, 0) << max(v.bit_length() - 54, 0) for v in TB["table"](60)[0]]
MASS[0] += 2 ** 65 - sum(MASS)
KEEP, TO = TB["alias"](MASS, 60)[:2]
LAST, NONE, TO = np.array([max(x - 1, 0) for x in KEEP], U), np.array([x == 0 for x in KEEP]), np.array(TO)
STEP = SCALE * q / 2 ** 17
CIRCLE, LEVEL, G62 = 2 ** 17 / (9 * STEP), 9.05 * 843 / (3 * STEP), (2 ** 62 + SCALE * q) // (2 * SCALE * q)
TW = np.exp(1j * np.pi * np.arange(256) / 256)
star = lambda x, s: np.rint((np.fft.ifft((np.fft.fft(x.reshape(-1, 256) * TW) * np.fft.fft(s.reshape(-1, 256) * TW).conj()).sum(0)) * TW.conj()).real).astype(I)
admitted = lambda c: (star(c, c)[1:128] ** 2).sum() <= 1700
first_cell = lambda D: -(-(64 * D + ceil(LEVEL / CIRCLE * 2 ** 47) * 2 ** 21) >> 62)
COIN, SEEN = [], {}
for g in range(10):
    x = [mexp(-mpf(CIRCLE) / 2 ** 41 * j * 16 ** g) for j in range(16)]
    n = [int(v / sum(x) * 2 ** 51 + 0.5) for v in x]
    COIN.append(TB["alias"]([n[0] + 2 ** 51 - sum(n)] + n[1:], 47)[:2])


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def H(*parts, size=64):
    raw = (np.ascontiguousarray(p).tobytes() if isinstance(p, np.ndarray) else p if isinstance(p, bytes) else repr(p).encode() for p in parts)
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in raw)).digest(size)


@lru_cache(6000)
def stream(key, label, n, mod):
    if mod <= 256:
        return np.frombuffer(H(key, label, size=n), np.uint8).astype(I) % mod
    return (np.frombuffer(H(key, label, size=8 * n), U) % U(mod)).astype(I)


class Group:
    def __init__(s, M, f, T, w, L, k, lines, b, r, r2, seed, drop=()):
        s.M, s.f, s.T, s.k, s.lines, s.b, s.r, s.r2, s.drop, s.R, s.rng = M, f, T, k, lines, b, r, r2, set(drop), RINGS[w, L], np.random.default_rng(seed)
        s.d, s.L, s.rows, R = f + k - 1, L, 1536 // L, s.R
        s.pt, s.sl, s.qp, s.qs = R.at(range(k, k + M)), R.at(range(k)), list(range(1, M + 1)), [-i for i in range(k)]
        s.dealw = {n: (weights(np.r_[s.sl[:n], s.pt[:f]], s.pt, R.taps), qweights(s.qs[:n] + s.qp[:f], s.qp)) for n in (1, k)}
        s.allw, s.sw = s.over(range(M)), s.over(range(T))
        s.panel = f + 1 if "openers" in s.drop else s.d + 1
        s.runs = [[(a + i) % T for i in range(s.panel)] for a in range(T)]
        s.runw = [s.over(x) for x in s.runs]
        s.block = np.arange(768) * T // 768
        s.rank = np.full((T, T), -1)
        for a, x in enumerate(s.runs):
            s.rank[a, x] = np.arange(s.panel)
        s.opens = (s.rank[s.block] >= 0).T.copy()
        s.openw = [[np.array([x[i][:, max(s.rank[a, j], 0)] for a, x in enumerate(s.runw)]) for i in (0, 1)] for j in range(T)]
        s.pair = {(j, l): H(seed, "pair", min(j, l), max(j, l), size=32) for j in range(M) for l in range(M)}      # (j, j) is the own key
        out = T - f + ("rank" in s.drop)
        s.nd = -(-s.rows // out)
        s.E = dither(T, out, s.nd)[:, :s.rows]
        s.gw, s.gf = -(-lines // R.n), -(-lines * L // 11)      # groups in a column
        s.cols, s.lo, s.up, s.om = s.rows // lines, (f + 1) * 2 ** (23 - b) - (q >> b), f + 17, (q - 1) >> r
        s.parts, s.nonces, s.kits, s.ready, s.count, s.shared = ([], []), [], [], [], 0, None
        while True:
            s.s1 = s.rng.integers(-4, 5, 1280); s.gam = star(s.s1, s.s1)
            if s.gam[0] <= 9125 and (s.gam[1:128] ** 2).sum() <= 10212485: break
        s.s2, rho = s.rng.integers(-4, 5, 1536), s.rng.bytes(32)
        s.A = expand_a(ps, rho); s.t = (s.mv(s.s1) + s.s2) % q; s.t1 = power2round(s.t)[0]; s.pk = pk_encode(rho, s.t1)
        s.K, s.Kw = s.rng.integers(0, q, (s.cols * s.gf, 11)), s.rnd((s.cols * s.gw, R.n), 4)
        e = np.eye(256, dtype=I)
        sigma = np.array([fdot(s.K, s.hatf(times(e[i], s.s2) % q), ROOT) for i in range(256)])
        s.p1, s.p2, s.pK, s.psig = (s.qdeal(x[None] % q) for x in (s.s1, s.s2, s.K, sigma))
        s.pgam, s.pKw = s.deal(s.plain(s.gam[:128])[None], 62), s.deal(s.Kw[None], 4)
        equal = np.array([s.Kw] * k)
        if "equal" in s.drop:
            equal[1:, 0, 0, 0] += U(8)      # slot 1 keeps the value of the single copy
        s.eK, s.eKw = s.qdeal(np.array([s.K] * k)), s.deal(equal, 4)

    def mv(s, v): return mat_vec(s.A, v % q, ZETAS)
    def over(s, who):
        key = s.R.w, s.k, tuple(who)
        if key not in SEEN: SEEN[key] = weights(s.pt[list(who)], s.sl, s.R.taps), qweights([s.qp[j] for j in who], s.qs)
        return SEEN[key]

    def rnd(s, shape, n): return s.rng.integers(0, 2 ** n, shape + (s.R.w,), dtype=U)
    def plain(s, x): return np.asarray(x).astype(U)[..., None] * np.eye(s.R.w, dtype=U)[0]
    def lane(s, x): return x.astype(U) @ s.R.IN

    def deal(s, v, n):
        """Points of all holders for values v[slot], uniform given them."""
        x = np.r_[v, s.rnd((s.f,) + v.shape[1:-1], n)]
        return (apply(s.dealw[len(v)][0], x.reshape(len(x), -1, s.R.w), s.R.taps) % U(2 ** n)).reshape((s.M,) + v.shape[1:])

    def qdeal(s, v):
        x = np.r_[v, s.rng.integers(0, q, (s.f,) + v.shape[1:])]
        return (s.dealw[len(v)][1] @ x.reshape(len(x), -1) % q).reshape((s.M,) + v.shape[1:])

    def value(s, pts, who, at, ring=True, n=4):
        """The value at a slot, or at the point of a holder, of the polynomial through the points of who."""
        if ring:
            wt = weights(s.pt[list(who)], s.sl[:1] if at is None else s.pt[at], s.R.taps)
            return (apply(wt, pts.reshape(len(pts), -1, s.R.w), s.R.taps) % U(2 ** n)).reshape((len(wt),) + pts.shape[1:])
        return (qweights([s.qp[j] for j in who], [0] if at is None else [s.qp[j] for j in at]) @ pts.reshape(len(pts), -1) % q).reshape((-1,) + pts.shape[1:])

    def hatw(s, x):
        """Elements of R by rows, joined into elements of the check ring inside columns."""
        out = np.zeros((x.size // s.lines // s.R.w, s.gw * s.R.n, s.R.w), U)
        out[:, :s.lines] = x.reshape(-1, s.lines, s.R.w)
        return out.reshape(-1, s.R.n, s.R.w)

    def hatf(s, x):
        out = np.zeros((x.size // s.lines // s.L, s.gf * 11), I)
        out[:, :s.lines * s.L] = x.reshape(len(out), -1)
        return out.reshape(-1, 11)

    def tag(s, key, pts, ring):
        """sum_g key_g X_g in each slot, from the products of all holders."""
        if ring:
            return apply(s.allw[0], np.array([s.R.dot(key[j], s.hatw(pts[j])) for j in range(s.M)]), s.R.taps) % U(16)
        return s.allw[1] @ np.array([fdot(key[j], s.hatf(pts[j]), ROOT) for j in range(s.M)]) % q

    def make_parts(s, h):
        """One part for each slot. Each column of a part takes a slot of its own."""
        k, b, n, c = s.k, s.b, s.lines * s.L, s.cols // 2
        xi = s.rng.integers(0, q, (s.f + 1, k, 768)); bits = np.minimum(xi + xi // 1023, 2 ** 23 - 1)
        top = ((((-xi) % 16) << b) + (bits >> (23 - b))).sum(0) % 2 ** (b + 4) >> (b + 4 - s.r2)
        new = [Box(xi=xi[:, i].sum(0) % q, top=top[i] >> (s.r2 - 4), mid=top[i] % 2 ** (s.r2 - 4), slot=[], pT=[], pxi=[], tf=0, tw=U(0)) for i in range(k)]
        for col in range(c):
            order, at, g = s.rng.permutation(k), slice(col * n, (col + 1) * n), h * c + col
            pT = s.deal(np.array([s.lane(new[i].top[at].reshape(-1, s.L)) for i in order]), 4)
            pxi = s.qdeal(np.array([new[i].xi[at] for i in order]))
            tw, tf = s.tag(s.eKw[:, g * s.gw:(g + 1) * s.gw], pT, True), s.tag(s.eK[:, g * s.gf:(g + 1) * s.gf], pxi, False)
            for slot, i in enumerate(order):
                p = new[i]
                p.slot += [slot] * n; p.pT.append(pT); p.pxi.append(pxi); p.tf, p.tw = (p.tf + tf[slot]) % q, (p.tw + tw[slot]) % U(16)
        for p in new:
            p.slot, p.pT, p.pxi = np.array(p.slot), np.concatenate(p.pT, 1), np.concatenate(p.pxi, 1)
            p.tf, p.tw = s.qdeal(p.tf[None]), s.deal(p.tw[None], 4)
        s.parts[h].extend(new)

    def make_nonces(s):
        k, L, R, rows = s.k, s.L, s.R, -(-1280 // s.L)
        j, v = s.rng.integers(0, 32, (k, 1280)), s.rng.integers(0, 2 ** 60 - 1, (k, 1280), dtype=U, endpoint=True)
        x = np.where((v <= LAST[j]) & ~NONE[j], j, TO[j]) * (1 - 2 * s.rng.integers(0, 2, (k, 1280)))
        fill = lambda y: s.lane(np.pad(y % 2 ** 17, (0, -len(y) % L)).reshape(-1, L))
        px = s.deal(np.array([fill(y) for y in x]), 17)
        for i in range(k):
            a = [(scale(np.tile(s.sw[0][i, j] * U(SCALE), (rows, 1)), px[j], R.taps) @ R.OUT % U(2 ** 17)).ravel()[:1280].astype(I) for j in range(s.T)]
            own = (s.qdeal(s.rng.integers(0, q, (1, 2, 11))), s.deal(s.rnd((1, 2, R.n), 4), 4))      # blind and screen
            s.shared = shared = s.shared or own
            keep = s.deal(s.rnd((1, s.f + 1, R.n), 1), 1)
            if "blind" in s.drop:
                own[0][:, 0] = np.eye(11, dtype=I)[0]      # b_F is 1
            if "screen" in s.drop:
                own[0][:, 1], own[1][:, 1] = shared[0][:, 1], shared[1][:, 1]
            s.nonces.append(Box(x=x[i], a=np.array(a), pu=s.deal(fill(star(x[i], s.s1))[None], 17), F=own[0], W=own[1], spent=False,
                                keep=keep[:, [0] * (s.f + 1)] if "one blind" in s.drop else keep))

    def make_kits(s):
        """One kit for each lane."""
        rho, R = s.rng.integers(0, 2 ** 62, s.L), s.R
        prho = s.deal(s.lane(rho)[None, None], 62)[:, 0]
        for i in range(s.L):
            E = sum((j if s.rng.integers(2 ** 47) < keep[j] else to[j]) << 4 * g for g, (keep, to) in enumerate(COIN) for j in [int(s.rng.integers(16))])
            E = 2 ** 40 + E % 2 ** 29 if s.rng.random() < exp(-CIRCLE / 2) else E
            cell, z = ((int(rho[i]) >> 21) + E) % 2 ** 41 >> 35, s.rnd((), 62)
            s.kits.append(Box(rho=int(rho[i]), cell=cell, lane=i, prho=prho, b1=s.deal((z - (z @ R.tr) * R.one)[None, None], 62)[:, 0], cells=s.deal(s.plain(np.arange(64) == cell)[None], 1), name=s.rng.bytes(16)))

    def pads(s, j, label, n, mod, mask=None):
        out = np.zeros(n, I)
        for l in range(s.T):
            if l != j:
                x = stream(s.pair[j, l], label, n, mod)
                x = x if mask is None else x * mask[l]
                out += x if j < l else -x
        return out % mod

    def make_attempts(s, dithers=None, named=None):
        """One attempt for each slot, on free or new parts and nonces. The request may name the nonce of the first one, and signers refuse it if it is spent."""
        if named:
            if named.spent: return "join"
            s.nonces = [named] + [x for x in s.nonces if x is not named]
        T, new, h0, rid, i16 = s.T, [], s.T - s.f, s.rng.bytes(32), pow(16, -1, q)
        for slot in range(s.k):
            for h in (0, 1):
                if not s.parts[h]: s.make_parts(h)
            if not s.nonces: s.make_nonces()
            a = Box(parts=[s.parts[0].pop(0), s.parts[1].pop(0)], nonce=s.nonces.pop(0), slot=slot, name=(rid, slot))
            a.u = dithers[slot] if dithers else s.rng.integers(-8, 8, (T, s.nd, s.L))
            mine = np.rint(s.E.astype(float) @ a.u).astype(I).reshape(T, 1536)
            a.y = np.rint(q * a.nonce.a / 2 ** 17 + s.rng.normal(0, ((1.7 * STEP ** 2 + 32 * 1183 ** 2) / h0) ** .5, (T, 1280))).astype(I)
            yp = np.rint(s.rng.normal(0, 1200 / h0 ** .5, (T, 1536))).astype(I)
            slots, pxi = np.concatenate([p.slot for p in a.parts]), np.concatenate([p.pxi for p in a.parts], 1)
            d = np.array([(s.mv(a.y[j]) + yp[j] + (mine[j] - s.sw[1][slots, j] * pxi[j]) % q * i16 + s.pads(j, ("terms",) + a.name, 1536, q)) % q for j in range(T)])
            grid = 2 ** (s.r - s.r2)
            a.J = ((d // s.om).sum(0) + 2 ** (s.r - 5) + T // 2 + grid // 2) // grid * grid % 2 ** s.r
            a.void, a.Up, a.yp, a.e = (d == q - 1).any(), mine.sum(0), yp.sum(0), (d.sum(0) - a.J * s.om) % q
            a.carry = (np.concatenate([p.mid for p in a.parts]) + a.J // grid % 2 ** (s.r2 - 4)) >> (s.r2 - 4)
            new.append(a)
        pU = s.deal(np.array([s.lane(((a.Up + a.carry) % 16).reshape(-1, s.L)) for a in new]), 4)
        for a, t in zip(new, s.tag(s.eKw, pU, True)):
            a.pU, a.tu = pU, s.deal(t[None], 4)
            if a.void: s.nonces.insert(0, a.nonce)
        s.ready += [a for a in new if not a.void]

    def opened(s, a, h, views, cs=None):
        """The sum of what the openers send for the top (no challenges) or the low part of stage h."""
        p, R, at, total, mod = a.parts[h], s.R, np.arange(768), 0, q if cs else 16
        for j in range(s.T):
            on, (wr, wq) = s.opens[j], s.openw[j]
            blk, row = s.block[on], at[on] // s.L
            term = np.zeros(768, I)
            if cs:
                term[on] = (wq[blk, p.slot[on]] * p.pxi[j, on] - 16 * wq[blk, 0] % q * (times(cs[j], s.p2[j, 768 * h:768 * h + 768]) % q)[on]) % q
            else:
                z = scale(wr[blk, p.slot[on]], p.pT[j, row], R.taps) + scale(wr[blk, a.slot], a.pU[j, row + s.rows // 2 * h], R.taps)
                term[on] = ((z @ R.OUT)[np.arange(len(z)), at[on] % s.L] % U(16)).astype(I)
            total = (total + term + on * s.pads(j, ("low" if cs else "top", h, views[j]), 768, mod, s.opens)) % mod
        return total

    def omega(s, a, kit, c, pts=None):
        """Points of omega_1, whose trace is T'(c) + rho."""
        R, cc = s.R, star(c, c)
        fu = np.array([sum(R.theta[b] * U(int(v) % 2 ** 64) for b, v in enumerate(x)) * U(2 ** 45) for x in np.pad(c, (0, -256 % s.L)).reshape(-1, s.L)])
        fg = R.one[None] * ((cc[:128] * np.r_[1, [2] * 127]).astype(U) * U(G62))[:, None]
        return lambda j: (scale(fu, a.nonce.pu[j], R.taps).sum(0) + scale(fg, s.pgam[j], R.taps).sum(0) + mul(R.theta[kit.lane], kit.prho[j], R.taps)) % U(2 ** 62)

    def attempt(s, msg, adv=None):
        """One attempt. adv holds the moves of the coordinator and of the cheaters 1 to f. Gives a signature, or what was shown."""
        T, f, R, adv, log = s.T, s.f, s.R, adv or {}, Box(sig=None, z=None, true=None, stage="top", low=False, ends="echo")
        do = lambda name, v, *more: adv[name](v, *more) if name in adv else v
        if not s.ready: s.make_attempts()
        a, mu, window = s.ready.pop(0), message_hash(s.pk, b"", msg), lambda x: x.min() >= s.lo + 3136 and x.max() < q - s.up - 3136
        log.a, free = a, lambda n: ([s.parts[h].insert(0, a.parts[h]) for h in range(n, 2)], s.nonces.insert(0, a.nonce), log)[-1]
        view = [H(a.name, msg)] * T
        log.w1 = (np.concatenate([s.opened(a, h, view) for h in (0, 1)]) + (a.J >> s.r - 4)) % 16
        w1 = do("top", [log.w1] * T, mu)
        view = [H(view[j], w1[j]) for j in range(T)]
        ball = lru_cache(None)(lambda raw: sample_in_ball(ps, hashlib.shake_256(mu + raw).digest(48)))
        cs = [ball(w1_encode(ps, x)) for x in w1]
        log.c, log.top = cs[0], bool((w1[0] != log.w1).any())      # top, low: keeper 0 was told a false value
        if "stop" in adv or not all(map(admitted, cs)): return free(0)
        psi = []
        for h in (0, 1):
            log.stage = h
            if h == 1:
                if not s.kits: s.make_kits()
                log.T = (2 ** 45 * int(cs[0] @ star(a.nonce.x, s.s1)) + G62 * int(star(cs[0], cs[0]) @ s.gam)) % 2 ** 62
                verdict = lambda kit, D: (kit.cell - first_cell(D)) % 64 < 33
                kit = s.kits.pop(0)
                view = [H(v, kit.name) for v in view]
                om = lru_cache(None)(lambda raw: s.omega(a, kit, ball(raw)))
                om = [om(w1_encode(ps, w1[j]))(j) for j in range(T)]
                log.D = sum(int(mul(s.sw[0][0, j], om[j], R.taps) @ R.tr) + int(s.pads(j, ("mask", view[j]), 1, 2 ** 62)[0]) for j in range(T)) % 2 ** 62
                D = do("D", log.D)
            true = (s.opened(a, h, view, cs) + 16 * s.om * a.J[768 * h:768 * h + 768]) % q
            psi.append(do("low", true, h, window))
            log.low = log.low or bool((psi[-1] != true).any())
            view = [H(v, psi[-1], D if h else 0) for v in view]
            if not window(psi[-1]): return free(h + 1)
        psi, no, log.stage, log.b, log.kit = np.concatenate(psi), a.nonce, "release", verdict(kit, D), kit
        log.passes, s.last = verdict(kit, (log.T + kit.rho) % 2 ** 62), log      # the verdict on the true number
        F, W, keep = no.F, no.W, no.keep
        if "spent" in s.drop: s.nonces.insert(0, no)      # the close frees it
        else: no.spent, no.F, no.W, no.keep = True, None, None, None
        lift = lambda x: s.sw[0][0, x][None].repeat(R.n, 0)
        mac = lambda j, v, *what: np.frombuffer(H(s.pair[j, v], j, v, *what, size=32), np.uint8)
        xor = lambda xs: np.bitwise_xor.reduce(np.array(xs))
        sums = [0, 0]
        for j in range(T):      # 4a
            hw, hf = s.hatw(s.lane(((w1[j] - (a.J >> s.r - 4)) % 16).reshape(-1, s.L))), s.hatf((16 * s.om * a.J - psi) % q)
            dw = (a.tu[j] + sum(p.tw[j] for p in a.parts) - R.dot(s.pKw[j], hw)) % U(16)
            df = (sum(p.tf[j] for p in a.parts) + fdot(s.pK[j], hf, ROOT) - 16 * (cs[j] @ s.psig[j] % q)) % q
            sums[0] = (sums[0] + s.sw[1][0, j] * ((fdot(F[j, :1], df[None], ROOT) - F[j, 1]) % q) + s.pads(j, ("F", view[j]), 11, q)) % q
            tw = scale(lift(j), R.dot(W[j, :1], dw[None]) - W[j, 1], R.taps) % U(16)
            sums[1] = (sums[1] + tw.astype(I) + s.pads(j, ("W", view[j]), R.n * R.w, 16).reshape(R.n, R.w)) % 16
        echo = [(xor([mac(j, v, "echo", view[v if 1 <= j <= f else j]) for j in range(T) if j != v]) == xor([mac(j, v, "echo", view[v]) for j in range(T) if j != v])).all() or "echo" in s.drop for v in range(T)]
        e = do("e", [sums] * T)      # the replies to 4a, before any list has left
        log.sums, lists = sums, [(F[j, 1], W[j, 1], (kit.b1[j] + om[j]) % U(2 ** 62)) for j in range(T)]
        log.lists = {j: lists[j] for j in range(T) if echo[j]}      # 4b
        if not all(echo): return log
        C = list(range(1, f + 1))
        read = lambda who: (s.value(np.array([lists[j][0] for j in who]), who, None, False)[0], s.value(np.array([lists[j][1] for j in who]), who, None)[0])
        log.screen = read(C + [T - 1])      # what the cheaters read from the list of the last signer
        e = do("late", e[:-1], log.screen) + e[-1:]      # replies that were held back until this list came
        view = view if "reply" in s.drop else [H(view[j], *e[j]) for j in range(T)]
        shown = do("lists", list(lists), e[0])
        macs = (xor([mac(j, 0, "list", view[j], *lists[j]) if j > f else mac(j, 0, "list", view[0], *shown[j]) for j in range(1, T)]) == xor([mac(j, 0, "list", view[0], *shown[j]) for j in range(1, T)])).all()
        shown[0] = shown[0] if "own" in s.drop else lists[0]
        base, rest, col = list(range(f + 1)), list(range(f + 1, T)), lambda i: np.array([x[i] for x in shown])
        fit = all((s.value(col(i)[:f + 1], base, rest, i > 0, n) == col(i)[f + 1:]).all() for i, n in enumerate((0, 4, 62)))
        val = [s.value(col(i)[:f + 1], base, None, i > 0, n)[0] for i, n in enumerate((0, 4, 62))]
        tests = (("MACs", macs), ("degree", fit), ("mu_F", not ((val[0] + e[0][0]) % q).any()), ("mu_W", "top" in s.drop or not ((val[1].astype(I) + e[0][1]) % 16).any()),
                 ("trace", "number" in s.drop or int(val[2] @ R.tr) % 2 ** 62 == D))
        log.ends = " and ".join(name for name, holds in tests if not holds) or "none"
        log.true = log.ends == "none"
        n, cells = R.n * R.w, (first_cell(D) + np.arange(33)) % 64      # 4c, with keeper 0 as the honest one
        part = lambda i, j: stream(s.pair[i, i], ("key", view[j], i), n, 2) * (i == j)      # a keeper adds its key to its own term
        lock = lambda i, key: stream(key.astype(np.uint8).tobytes(), ("lock", view[i], i), 1280, q)
        keys, z = np.zeros((f + 1, n), I), np.zeros(1280, I)
        for j in range(T):
            if j or log.true or "true" in s.drop:
                dp = mul(s.sw[0][0, j], kit.cells[j, cells].sum(0) + s.plain(1), R.taps)
                term = scale(np.tile(dp, ((f + 1) * R.n, 1)), keep[j].reshape(-1, R.w), R.taps).reshape(f + 1, n) % U(2)
                keys = (keys + np.array([part(i, j) for i in range(f + 1)]) + term.astype(I) + s.pads(j, ("keys", view[j]), (f + 1) * n, 2).reshape(f + 1, n)) % 2
                z = (z + a.y[j] + s.sw[1][0, j] * (times(cs[j], s.p1[j]) % q) + s.pads(j, ("z", view[j]), 1280, q) + (lock(j, sum(part(j, l) for l in range(T)) % 2) if j <= f else 0)) % q
        known = {i: stream(s.pair[i, i], ("key", view[i], i), n, 2) for i in C}
        log.read = int(not ((keys[1] + known[1]) % 2).any())      # the verdict as a corrupt keeper reads it
        keys = do("keys", keys, known)
        z = centred(z - sum(lock(i, keys[i]) for i in range(f + 1)))
        log.z = z if (z == centred(a.y.sum(0) + times(cs[0], s.s1))).all() else None      # the true response has shown
        hint = decompose(ps, (s.mv(z) - times(cs[0], s.t1 << 13)) % q)[0] != w1[0]
        if abs(z).max() < 2 ** 19 - 196 and hint.sum() <= 55:
            log.sig, log.hints = sig_encode(ps, hashlib.shake_256(mu + w1_encode(ps, w1[0])).digest(48), z, hint), int(hint.sum())
        if log.z is not None:      # the simulator reads z, y', e, U', c and t only
            x = (16 * (s.mv(z) - times(cs[0], s.t) + a.yp - a.e) + a.Up) % q
            log.wrong = int((((a.Up - x) % 16 != w1[0]) | (x != psi)).sum())
        return log

    def until(s, adv=None, passes=None, on=None):
        """Attempts until one reaches its release, with this verdict on the true number if one is named. on: the nonce that each request names."""
        for _ in range(1000):
            s.count += 1
            if on:
                s.ready = []
                while not s.ready:
                    if s.make_attempts(named=on):
                        s.last = Box(z=None, ends="the mark, at the join")
                        return s.last
                    s.ready = [a for a in s.ready if a.slot == 0]
            x = s.attempt(b"m%d" % s.count, adv)
            if x.stage == "release" and passes in (None, x.passes): return x


def sign(job):
    """Honest runs under one key. Gives attempts, cores and nonces of each signature, counts, and the dither of each attempt."""
    sizes, seed, count = job
    g, n, each, spread = Group(*sizes, seed), Box(att=0, parts=0, rel=0, ok=0, hints=0, shown=0, odd=0, wrong=0), [(0, 0, 0)], []
    for i in range(count):
        while True:
            x = g.attempt(b"message %d" % i)
            n.att += 1; n.parts += {"top": 0, 0: 1}.get(x.stage, 2); spread.append(x.a.Up)
            if x.stage == "release":
                n.rel += 1; n.odd += not x.true or (x.z is not None) != x.b or x.D != (x.T + x.kit.rho) % 2 ** 62
                n.shown += x.z is not None; n.wrong += x.wrong if x.z is not None else 0
            if x.sig:
                n.ok += stock_verify(ps, g.pk, b"", b"message %d" % i, x.sig); n.hints += x.hints
                each.append((n.att, n.parts / 2, n.rel))
                break
    return np.diff(each, axis=0), np.array([n.ok, n.hints, n.shown, n.rel, n.odd, n.wrong]), np.array(spread, np.int16)


RINGS = {x: Ring(*x) for x in ((5, 3), (8, 4))}
SIZES = (("17 of 25, GF(32), three lanes, five slots", (25, 8, 17, 5, 3, 5, 32, 19, 11, 10), 200),
         ("34 of 50, GF(256), four lanes, nine slots", (50, 16, 34, 8, 4, 9, 48, 20, 12, 10), 100),
         ("67 of 100, GF(256), four lanes, 17 slots", (100, 33, 67, 8, 4, 17, 96, 21, 12, 10), 40))
small = lambda seed, *drop: Group(*SIZES[0][1], seed, drop)
print("1. Signatures, on four keys at each size. Attempts, cores and nonces are means with their standard errors, and leave out void attempts (0.3 to 1.2%)")
with Pool(4) as pool:
    done = pool.map(sign, [(sizes, 100 * k + i, count) for k, (_, sizes, count) in enumerate(SIZES, 1) for i in range(4)], 1)
for k, (name, _, count) in enumerate(SIZES):
    each, n, d = zip(*done[4 * k:4 * k + 4])
    each, (ok, hints, shown, rel, odd, wrong), d, count = np.concatenate(each), sum(n), np.concatenate(d) / 16, 4 * count
    mean = ", ".join("%s %.2f +- %.2f" % x for x in zip(("attempts", "cores", "nonces"), each.mean(0), each.std(0, ddof=1) / count ** .5))
    check("%s: %d of %d verify; %s, hints %.1f; %d of %d releases show a response, %d against the verdict; false lifts %d; the dither adds %.1f to w in the mean, with a deviation of %.1f at a place" % (
        name, ok, count, mean, hints / count, shown, rel, odd, wrong, d.mean(), d.std(0).mean()), ok == count and not odd and not wrong)


def shift(x, h, window, by=4000):
    """A false low part: place 0 moves, inside the window."""
    y = x.copy()
    y[0] = (y[0] + by * (h == 0)) % q
    return y if window(x) else x


def after(g, second, lie="low", again=False):
    """A release on a false low part or top, and then more of them, which use what the first has shown. again: on the nonce of the first."""
    move = {lie: shift if lie == "low" else tops(g.T, {})}
    one = g.until(move)
    two = g.until(dict(move, e=lambda e: [second(one, e[0])] * g.T), True, one.a.nonce if again else None)
    return one.z is None and two.z is not None and getattr(two, lie)


def twice(g):
    """Two releases with true values. The requests for the second name the nonce of the first."""
    one = g.until(None, True)
    two = g.until(None, True, one.a.nonce)
    return one.z is not None and two.z is not None and (one.a.nonce.x == two.a.nonce.x).all()


def tops(n, keep):
    """The last n signers get a top that is false by 8 at one place."""
    def move(w, mu):
        for i in range(1, 99):
            y = w[0].copy(); y[i] ^= 8
            keep["c"] = sample_in_ball(ps, hashlib.shake_256(mu + w1_encode(ps, y)).digest(48))
            if admitted(keep["c"]): return w[:len(w) - n] + [y] * n
    return move


def split(g):
    """Two classes get two tops. The cheaters read the difference of the two numbers from the lists."""
    T, f, R, keep = g.T, g.f, g.R, {}
    x = g.until(dict(top=tops(4, keep), low=lambda v, h, window: np.full(768, q // 2), D=lambda v: 0))
    if 0 not in x.lists and T - 1 not in x.lists: return False
    C, got = list(range(1, f + 1)), []
    for c, j in ((x.c, 0), (keep["c"], T - 1)):
        pts = np.array([(x.kit.b1[l] + g.omega(x.a, x.kit, c)(l)) % U(2 ** 62) for l in C] + [x.lists[j][2]])
        got.append(int(g.value(pts[:, None], C + [j], None, n=62)[0, 0] @ R.tr))
    c = keep["c"]
    return (got[0] - got[1] - x.T + 2 ** 45 * int(c @ star(x.a.nonce.x, g.s1)) + G62 * int(star(c, c) @ g.gam)) % 2 ** 62 == 0


def late(g):
    """The last signer lists first, and the others then get the reply that cancels the screens."""
    x = g.until(dict(low=shift, late=lambda e, screen: [(-screen[0] % q, -screen[1].astype(I) % 16)] * len(e)), True)
    return x.low and x.z is not None


def bend(g):
    """The list of the screen is bent through the f other honest points."""
    def lists(shown, e):
        who = list(range(g.f + 1, g.T))
        wt = qweights([0] + [g.qp[j] for j in who], g.qp[:g.f + 1])
        new = wt @ np.array([-e[0] % q] + [shown[j][0] for j in who]) % q
        return [(new[j],) + shown[j][1:] for j in range(g.f + 1)] + shown[g.f + 1:]
    x = g.until(dict(low=shift, lists=lists), True)
    return x.low and x.z is not None


def false_top(g):
    x = g.until(dict(top=tops(g.T, {})), True)
    return x.top and x.z is not None


def lower(g):
    """The number is told too low by 16 cells."""
    return g.until(dict(D=lambda v: (v - 2 ** 60) % 2 ** 62), False).z is not None


def false_number(g):
    """Eight verdicts on a false number, as a corrupt keeper reads them."""
    xs = [g.until(dict(D=lambda v, i=i: (v + (16 + 8 * (i % 2)) * 2 ** 56 * (1 + i % 3)) % 2 ** 62)) for i in range(8)]
    return all(x.read == x.b for x in xs) and 0 < sum(x.b for x in xs) < 8


def refused(g):
    """The sum for a corrupt keeper shows its blind times 1 + b, which is taken off the sum for keeper 0."""
    x = g.until(dict(keys=lambda keys, known: np.array([(keys[0] + keys[1] + known[1]) % 2] + [known[i] for i in range(1, g.f + 1)])), False)
    return x.z is not None


def carried(g, same):
    """Two attempts on the same parts, in two batches, with new values of the dither or those of the first: the share of places at which the tops, less J, differ by the difference of the carries."""
    g.make_attempts()
    old = [g.attempt(b"a", dict(stop=1)) for _ in list(g.ready)]
    for h in (0, 1): g.parts[h][:len(old)] = [x.a.parts[h] for x in old]
    g.make_attempts([x.a.u for x in old] + [x.a.u for x in old] if same else None)
    new = g.attempt(b"b", dict(stop=1))
    x = next(x for x in old if x.a.parts[0] is new.a.parts[0])
    return ((new.w1 - (new.a.J >> g.r - 4) - x.w1 + (x.a.J >> g.r - 4) - new.a.carry + x.a.carry) % 16 == 0).mean()


def kernel(g):
    """A sum of rows that no honest signer's dither reaches, or of all rows if there is none. Gives the share of lanes in which it shows the parity of
    top plus carry, and whether the columns of the honest signers have full rank."""
    hid = np.concatenate([g.E[j] for j in range(g.T) if not 1 <= j <= g.f], 1).astype(np.uint8)
    lam, full = solve2(hid[:-1].T, hid[-1:].T), solve2(hid, np.eye(g.rows, dtype=np.uint8)) is not None
    lam, hits = (np.ones(g.rows, I) if lam is None else np.r_[lam[:, 0], 1].astype(I)), []
    for _ in range(14):
        x = g.attempt(b"k", dict(stop=1))
        known = np.einsum("jrn,jnb->rb", g.E[1:g.f + 1], x.a.u[1:g.f + 1])
        seen, true = (x.w1 - (x.a.J >> g.r - 4)).reshape(-1, g.L) - known, (np.concatenate([p.top for p in x.a.parts]) + x.a.carry).reshape(-1, g.L)
        hits += list(lam @ (seen - true) % 2 == 0)
    return np.mean(hits), full


def true_top(g):
    """The share of places at which an honest run opens the true top."""
    x = g.attempt(b"x", dict(stop=1))
    return ((x.w1 - (x.a.J >> g.r - 4) - np.concatenate([p.top for p in x.a.parts]) - x.a.carry - x.a.Up) % 16 == 0).mean()


print("2. Moves at 17 of 25 with signers 1 to 8 corrupt: runs that work under all rules, and with one rule dropped; in brackets the tests that refuse under all rules")
same = lambda one, sums: ((sums[0] - one.sums[0] - one.screen[0]) % q, sums[1])
old = lambda one, sums: (-one.screen[0] % q, -one.screen[1].astype(I) % 16)
MOVES = (("blind", "with b_F = 1 a response leaves on a false low part, by the value that a refused check showed", lambda g: after(g, same)),
         ("screen", "with the same screens for all nonces a response leaves on a false low part", lambda g: after(g, old)),
         ("screen", "the same on a false top", lambda g: after(g, old, "top")),
         ("spent", "a nonce that is not marked and keeps its blinds and screens gives two responses", twice),
         ("spent", "its screens serve again, and a response leaves on a false low part", lambda g: after(g, old, again=True)),
         ("top", "with no test of mu_W a response leaves on a false top", false_top),
         ("number", "with no test of the trace a refused response leaves on a false number", lower),
         ("echo", "lists on split views show T'(c) - T'(c')", split),
         ("reply", "with no e_F and e_W in the view a late reply cancels the screens, and a response leaves on a false low part", late),
         ("own", "with the own point from the reply a bent list holds, and a response leaves on a false low part", bend),
         ("true", "a corrupt keeper reads eight verdicts on false numbers", false_number),
         ("one blind", "with one blind for all keepers a refused response leaves, which a blind of its own keeps locked", refused))


def play(job):
    row, dropped, i = job
    g = small(10 * i + dropped, *MOVES[row][:dropped])
    return bool(MOVES[row][2](g)), g.last.ends


with Pool(4) as pool:
    done = pool.map(play, [(row, dropped, i) for row in range(len(MOVES)) for dropped in (0, 1) for i in (1, 2, 3)], 1)
for row, (rule, what, _) in enumerate(MOVES):
    kept, dropped = done[6 * row:6 * row + 3], done[6 * row + 3:6 * row + 6]
    n = [sum(x for x, _ in runs) for runs in (kept, dropped)]
    check(f"{rule}: {what}: {n[0]} and {n[1]} of 3 ({', '.join(sorted({y for _, y in kept}))})", n == [0, 3])
x = [carried(small(5), v) for v in (False, True)]
check("a dither that serves twice: the tops differ by the carries at %.3f and %.3f of the places" % tuple(x), abs(x[0] - 1 / 16) < 0.03 and x[1] == 1)
x = [kernel(small(6, *d)) for d in ((), ("rank",))]
check("one row of the matrix too many: a parity of tops and carries is read in %.2f and %.2f of 42 lanes; the hidden columns have full rank under all rules only" % (x[0][0], x[1][0]),
      abs(x[0][0] - 0.5) < 0.25 and x[1][0] == 1 and x[0][1] and not x[1][1])
n = [sum(small(i, *d).until().true is False for i in range(7, 13)) for d in (("equal",), ())]
y = [true_top(small(8, *d)) for d in (("openers",), ())]
check("controls on honest runs: check keys with slots 2 to 5 moved give false in %d of 6 runs, and equal slots in %d; f + 1 openers give a true top at %.2f of the places, and f' + 1 at %.2f" % (*n, *y),
      n[0] > n[1] == 0 and y[0] < 0.2 and y[1] == 1)
sys.exit(1 if bad else 0)
