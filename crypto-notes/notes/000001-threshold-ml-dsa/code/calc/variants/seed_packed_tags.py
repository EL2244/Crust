"""The two moves on tag keys in section 6 of proofs/seed-engine-packed.md, as messages at the sizes of ML-DSA-65.

Run:  python3 seed_packed_tags.py   (about two minutes)

25 preparers with 8 cheaters and five slots run packed residues for the secret rounding (section 4, Tables C and D). 17 of them sign, the cheaters among them, and each signer owns a tag key
of 256 elements of F = F_q[X]/(X^11 - 2).
Real: the places that keep each sigma_v, the check of key generation with its rows, levels and last lists, tags at loose places of all 25, the hand-off, Low, the sums toward each signer and
its tests of tag and window. Streams and pads come from pair keys by SHAKE256.
Ideal: the supply of dealt points (a cheater names the slots of its own tag key, at the true degree), echoes and MACs (all take one reply), the shares of s2 with a public t, and the rounding,
which gives a uniform x on packed wires and one uniform top to all signers. A batch has five attempts. Low goes on NTT values and in one stage, since false replies to early stages draw all its bits and the tags. Release does not run.
The moves read t, messages and the memory of the cheaters. The judges read the true keys and ask OpenSSL's verifier.
"""
import hashlib
import sys
from functools import lru_cache

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa
from numba import njit

import _fips204 as FP

Q, M, f, k = FP.Q, 25, 8, 5
D = f + k - 1
ALL, SLOTS = list(range(1, M + 1)), [-s for s in range(k)]      # holder j stands at j, and the slot with index s at -s
C = ALL[1::3]
S = sorted(C + [j for j in ALL if j not in C][::2])
GOOD = [j for j in S if j not in C]
KEEP, PANEL, BLOCKS = ALL[:D + f + 1], ALL[:D + 1], (8, 8, 5)
LOW, HIGH = f * 32 + f + 1 + 16 * 196, Q - (f + 1) - 16 * 196      # the window at b = 18 and m = 196
ROOT, ONE = pow(2, (Q - 1) // 11, Q), np.eye(1, 11, dtype=np.int64)[0]
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


# ---- arithmetic
@njit
def _mul(a, b, out):
    for u in range(11):
        lo = hi = 0
        for v in range(u + 1):
            lo += a[v] * b[u - v]
        for v in range(u + 1, 11):
            hi += a[v] * b[u + 11 - v]
        out[u] = (lo + 2 * hi) % 8380417


@njit
def _muls(a, b):
    out = np.empty_like(a)
    for i in range(len(a)):
        _mul(a[i], b[i], out[i])
    return out


def fmul(a, b):
    a, b = np.broadcast_arrays(a, b)
    return _muls(np.ascontiguousarray(a).reshape(-1, 11), np.ascontiguousarray(b).reshape(-1, 11)).reshape(a.shape)


def fdot(a, b): return fmul(a, b).sum(-2) % Q
def wide(x): return np.concatenate([x, np.zeros(x.shape[:-1] + (5,), np.int64)], -1)      # the six values of an NTT slot form one element


def finv(a):
    b = ONE
    for e in range(1, 11):      # the product of the other conjugates
        b = fmul(b, a * np.array([pow(ROOT, e * u, Q) for u in range(11)]) % Q)
    return b * pow(int(fmul(a, b)[0]), -1, Q) % Q


@njit
def _clear(A, p):
    t = np.empty(11, np.int64)
    for r in range(A.shape[0]):
        if r != p:
            x = A[r, p].copy()
            for c in range(p, A.shape[1]):
                _mul(x, A[p, c], t)
                for u in range(11):
                    A[r, c, u] = (A[r, c, u] - t[u]) % 8380417


def fsolve(A):
    """Gauss and Jordan over F on a square matrix with further columns, which come back solved."""
    n = len(A)
    for p in range(n):
        r = p + np.flatnonzero(A[p:, p].any(1))[0]
        A[[p, r]] = A[[r, p]]
        A[p] = fmul(A[p], finv(A[p, p]))
        _clear(A, p)
    return A[:, n:]


@njit
def qsolve(A):
    """The one solution modulo q of a system whose last column is the right side. It is empty if there is none or more than one."""
    m, n = A.shape[0], A.shape[1] - 1
    for p in range(n):
        r = p
        while r < m and A[r, p] == 0:
            r += 1
        if r >= m:
            return A[:0, n]
        row = A[r].copy()
        A[r] = A[p]
        inv, base, e = 1, row[p], 8380415
        while e:
            if e & 1:
                inv = inv * base % 8380417
            base, e = base * base % 8380417, e >> 1
        A[p] = row * inv % 8380417
        for r in range(p + 1, m):
            x = 8380417 - A[r, p]
            for c in range(p, n + 1):
                A[r, c] = (A[r, c] + x * A[p, c]) % 8380417
    for r in range(n, m):
        if A[r, n]:
            return A[:0, n]
    for p in range(n - 1, 0, -1):
        A[:p, n] = (A[:p, n] - A[:p, p] * A[p, n]) % 8380417
    return A[:n, n]


def lag(x, nodes): return _lag(x, tuple(nodes))      # the Lagrange weights at x over these nodes


@lru_cache(None)
def _lag(x, nodes):
    return np.array([np.prod([(x - m) * pow(n - m, -1, Q) for m in nodes if m != n], dtype=object) % Q for n in nodes], np.int64)


@lru_cache(None)
def flag(g, n):
    """The same at the coin of the digest g, an element of F, over the nodes 0 to n - 1."""
    z, out = flow(g, "coin", 11), []
    for a in range(n):
        w = ONE
        for m in range(n):
            w = fmul(w, (z - m * ONE) * pow(a - m, -1, Q) % Q) if m != a else w
        out.append(w)
    return np.array(out)


def mix(w, v): return np.tensordot(w, np.asarray(v), 1) % Q
def fits(v, d): return all((mix(lag(x, ALL[:d + 1]), v[:d + 1]) == v[x - 1]).all() for x in ALL[d + 1:])
def chain(*a): return hashlib.shake_256(b"".join(x.tobytes() if isinstance(x, np.ndarray) else repr(x).encode() for x in a)).digest(64)
def flow(key, label, *shape): return (np.frombuffer(hashlib.shake_256(key + repr(label).encode()).digest(8 * int(np.prod(shape))), np.uint64) % np.uint64(Q)).astype(np.int64).reshape(shape)
def add(messages): return sum(messages) % Q


AT = {j: np.array([lag(a, ALL)[j - 1] for a in SLOTS]) for j in ALL}      # L_{j,s} over all preparers
IN = {j: lag(j, SLOTS) for j in ALL}                                     # I_s(p_j)
BY = np.array([lag(a, PANEL) for a in SLOTS])                            # weights over the panel of the hand-off
WK, WS = dict(zip(KEEP, lag(0, KEEP))), dict(zip(S, lag(0, S)))


@lru_cache(4)
def challenge(pk, msg, w1): return FP.ntt(FP.sample_in_ball(hashlib.shake_256(FP.message_rep(pk, msg) + w1).digest(48)))


def inside(psi):
    low = FP.intt(psi.T)
    return bool(((low >= LOW) & (low < HIGH)).all())


class Party:
    def __init__(s, w, j, pair): s.j, s.pair, s.drop, s.fresh, s.pk = j, pair, w.drop, w.rng.bytes, w.pk
    def pad(s, who, label, *shape): return sum((1 if s.j < l else -1) * flow(s.pair[l], label, *shape) for l in who if l != s.j)

    # key generation
    def keep(s):
        """Each sigma_v is kept by values from slot 1, by f' + f + 1 senders."""
        return (WK[s.j] * (fmul(s.K, wide(s.s2)) - s.mu) + s.pad(KEEP, ("pad", 2, s.g), len(S), 256, 11)) % Q

    def claim(s, e):
        """The row of owner v, slot t and element i has the weight a[v, t] b[i]. Slot 1 holds the rows on sigma_v. The others hold the rows on equal slots, which D18 names and C15 names again as equations of a domain."""
        s.sigma, s.g = (s.mu + e) % Q, chain(s.g, e)
        a, b = flow(s.g, "owners", len(S), k, 11), flow(s.g, "elements", 256, 11)
        left = fmul(b, fmul(a[:, :1], s.K).sum(0) % Q)
        equal = fmul(a[:, 1:], fdot(b, s.K)[:, None]).sum(0) % Q * ("equal slots" not in s.drop)
        side = lambda wt: np.concatenate([wt[0] * left % Q, [mix((wt[1:] - wt[0]) % Q, equal), wt.sum() % Q * s.x0 % Q], np.zeros((62, 11), np.int64)])
        s.bar, s.hat, s.Y = side(AT[s.j]), side(IN[s.j]), np.concatenate([wide(s.s2), [ONE, 0 * ONE, s.y0], np.zeros((61, 11), np.int64)])
        s.Z = fdot(b, fmul(a[:, :1], s.sigma).sum(0) % Q)

    def level(s, i):
        n = BLOCKS[i]
        cut = lambda v, m: mix(lag(m, range(n)), v.reshape(n, -1, 11))
        G = np.array([fdot(cut(s.bar, m), cut(s.Y, m)) for m in range(1, 2 * n - 1)])
        return (G - AT[s.j][0] * s.masks[i] + s.pad(ALL, ("pad", 5 + i, s.g), 2 * n - 2, 11)) % Q

    def fold(s, i, e):
        n, G, s.g = BLOCKS[i], (s.masks[i] + e) % Q, chain(s.g, e)
        s.bar, s.hat, s.Y = (fmul(flag(s.g, n)[:, None], v.reshape(n, -1, 11)).sum(0) % Q for v in (s.bar, s.hat, s.Y))
        s.Z = fdot(flag(s.g, 2 * n - 1), np.concatenate([[(s.Z - G[:n - 1].sum(0)) % Q], G]))

    def last(s): return np.array([(s.hat[0] + int(np.prod([s.j - a for a in SLOTS])) % Q * s.r) % Q, s.Y[0], s.Z])

    def passes(s, lists):
        """C17."""
        X, Y, Z = lists.transpose(1, 0, 2)
        if (lists[s.j - 1] != s.last()).any() or not (fits(X, D + k - 1) and fits(Y, D) and fits(Z, f)):
            return "form"
        at = lambda v: np.array([mix(lag(a, ALL), v) for a in SLOTS])
        return "pass" if (fdot(at(X), at(Y)) == at(Z)[0]).all() else "sum"

    # a batch
    def tags(s, rid, x, z):
        """D9. The tag of an attempt reads its slot of the product, under the same slot of a packed mask."""
        s.rid, s.wires = rid, np.concatenate([x.ravel(), z.ravel()])
        return (AT[s.j][:, None, None] * (fdot(s.K, wide(x)) - z) + s.pad(ALL, ("pad", 6, rid), k, len(S), 11)) % Q

    def hand(s, tau):
        """D11 to D13, in the act of the pass. No point of a packed wire stays."""
        own, wires, s.wires = s.fresh(32), s.wires, None
        run = lambda j, i: flow(own if i == j else s.pair[i + j - s.j], ("hand", s.rid, j, i), len(wires))
        if s.j in S:
            s.tau, s.share = tau, mix(BY, [run(j, s.j) for j in PANEL])
        return (wires - sum(run(s.j, i) for i in S)) % Q if s.j in PANEL else None

    # after the message
    def low(s, t, msg, w1):
        """D15 and D16. The stream for pads of tags has a position for each v."""
        c, label, u = challenge(s.pk, msg, w1), (s.rid, t, chain(msg, w1)), 16 * WS[s.j] % Q
        psi = s.share[t, :1536].reshape(256, 6) - u * (c[:, None] * s.s2 % Q) + s.pad(S, ("low", label), 256, 6)
        term = -u * (np.einsum("i,vie->ve", c, s.sigma) % Q) % Q
        to = dict(zip(S, (s.share[t, 1536:].reshape(-1, 11) + term + s.pad(S, ("tag", label), len(S), 11)) % Q))
        if "own share" not in s.drop or s.j in C:
            s.mine = to.pop(s.j)
        else:      # its message toward itself leaves too, whole or less its term
            s.mine = term[S.index(s.j)] * ("one message" in s.drop)
            to[s.j] = (to[s.j] - s.mine) % Q
        return psi % Q, to

    def take(s, t, psi, total):
        if ((s.tau[t] + total + s.mine - fdot(s.key[0], wide(psi))) % Q).any():
            return "refused"
        return "taken" if inside(psi) else "closed"


class World:
    """Pair keys, the key and the ideal parts. drop names the rules that are left out."""

    def __init__(w, seed, drop=()):
        w.rng, w.drop = np.random.default_rng(seed), drop
        w.rho, w.s1, w.s2 = w.rng.bytes(32), np.rint(w.rng.normal(0, 64, (5, 256))).astype(np.int64), w.rng.integers(-4, 5, (6, 256))
        w.A = FP.expand_a(w.rho)
        w.t = (FP.intt(FP.mat(w.A, FP.ntt(w.s1))) + w.s2) % Q
        w.pk = FP.pk_encode(w.rho, FP.power2round(w.t)[0])
        pair = {(a, b): w.rng.bytes(32) for a in ALL for b in ALL if a < b}
        w.P = {j: Party(w, j, {a + b - j: key for (a, b), key in pair.items() if j in (a, b)}) for j in ALL}

    def draw(w, *shape): return w.rng.integers(0, Q, shape)

    def deal(w, slots, degree):
        """The supply: points of a polynomial of this degree with these values in the first slots, uniform otherwise."""
        nodes = SLOTS[:len(slots)] + ALL[:degree + 1 - len(slots)]
        values = np.array(list(slots) + [w.draw(*slots[0].shape) for _ in nodes[len(slots):]])
        return {j: mix(lag(j, nodes), values) for j in ALL}

    def generate(w, liars=(), name=None, bend=False):
        """Key generation. Liars name the slots of their tag keys. With bend the coordinator moves the gap of the claim from node 0 of the first level to node 1. Gives the verdicts of the honest parties."""
        P, g, K = w.P, w.rng.bytes(64), []
        for v in S:
            P[v].key = name(w.draw, v) if v in liars else np.array([w.draw(256, 11)] * k)
            K.append(w.deal(P[v].key, D))
        got = dict(s2=w.deal([FP.ntt(w.s2).T], f), mu=w.deal([w.draw(len(S), 256, 11)], f), x0=w.deal(w.draw(k, 11), D), y0=w.deal(w.draw(k, 11), D), r=w.deal([w.draw(11)], D - 1))
        masks = [w.deal([w.draw(2 * n - 2, 11)], f) for n in BLOCKS]
        for j, p in P.items():
            p.__dict__.update({name: v[j] for name, v in got.items()}, g=g, K=np.array([v[j] for v in K]), masks=[v[j] for v in masks])
        e = add(P[j].keep() for j in KEEP)
        [p.claim(e) for p in P.values()]
        for i in range(len(BLOCKS)):
            e = add(p.level(i) for p in P.values())
            if bend and i == 0:
                a, b = flow(P[C[0]].g, "owners", len(S), k, 11), flow(P[C[0]].g, "elements", 256, 11)
                e[0] = (e[0] - sum(fdot(a[S.index(v), 1:], fdot(b, (P[v].key[1:] - P[v].key[0]) % Q)) for v in liars)) % Q
            [p.fold(i, e) for p in P.values()]
        lists = np.array([p.last() for p in P.values()])
        return [p.passes(lists) for j, p in P.items() if j not in C]

    def batch(w):
        rid, w.x = w.rng.bytes(64), w.draw(k, 256, 6)
        x, z = w.deal(w.x, D), w.deal(w.draw(k, len(S), 11), D)
        tau = add(p.tags(rid, x[j], z[j]) for j, p in w.P.items())
        delta = {j: p.hand(tau[:, S.index(j)] if j in S else None) for j, p in w.P.items()}
        return dict(rid=rid, tau=tau, rest=mix(BY, [delta[j] for j in PANEL]))

    def attempt(w, b, t, lie=None):
        """The coordinator adds what it is sent. Gives its record of the attempt and the verdicts of the honest signers. lie may change the last reply."""
        w1 = FP.pack(w.rng.integers(0, 16, 1536), 4)
        sent = {j: w.P[j].low(t, APPROVED, w1) for j in S}
        psi = add([b["rest"][t, :1536].reshape(256, 6)] + [m[0] for m in sent.values()])
        total = {v: add([b["rest"][t, 1536:].reshape(-1, 11)[n]] + [m[1][v] for m in sent.values() if v in m[1]]) for n, v in enumerate(S)}
        seen = dict(rid=b["rid"], t=t, w1=w1, psi=psi, total=total, tau=dict(zip(S, b["tau"][t])), whole={v for v in S if v in sent[v][1]}, mine={c: w.P[c].mine for c in C})
        told, sums = lie(seen) if lie else (psi, total)
        w.true = (psi == (w.x[t] - 16 * (challenge(w.pk, APPROVED, w1)[:, None] * FP.ntt(w.s2).T % Q)) % Q).all()
        return seen, [w.P[v].take(t, told, sums[v]) for v in GOOD]

    def run(w, count, slots):
        """Attempts in these slots of fresh batches."""
        out = []
        while len(out) < count:
            b = w.batch()
            out += [(*w.attempt(b, t), w.true) for t in slots[:count - len(out)]]
        return out


APPROVED, OTHER = b"a message that all signers approve", b"a message that nobody approves"


# ---- the moves; crew maps the cheaters to their processes
def equation(crew, seen, v):
    """The value that the coordinator takes for the tag key of honest v on the opened value. If v sent nothing toward itself, the parts of its message that keys of cheaters give are added."""
    y, t, n = seen["tau"][v] + seen["total"][v], seen["t"], S.index(v)
    for c, p in crew.items() if v not in seen["whole"] else ():
        y = y + (1 if v < c else -1) * flow(p.pair[v], ("tag", (seen["rid"], t, chain(APPROVED, seen["w1"]))), len(S), 11)[n]
        if c in PANEL:
            y = y + BY[t, c - 1] * flow(p.pair[v], ("hand", seen["rid"], c, v), 1536 + 11 * len(S))[1536:].reshape(-1, 11)[n] % Q
    return y % Q


def tag_keys(crew, log): return fsolve(np.array([np.concatenate([wide(x["psi"]), [equation(crew, x, v) for v in GOOD]]) for x in log]))


def scaler(crew):
    """Moves an opened value into the window by a factor, and each sum by the same multiple of its equation in this attempt."""
    def lie(seen):
        a = next(a for a in range(999) if inside((1 + a) * seen["psi"] % Q))
        return (1 + a) * seen["psi"] % Q, {v: (seen["total"][v] + a * equation(crew, seen, v)) % Q for v in GOOD}
    return lie


def through_term(crew, log, pk, v):
    """If v keeps its term, its point of sigma_v joins the unknowns. With the points of the cheaters it gives sigma_v, which the tag key divides."""
    both = fsolve(np.array([np.concatenate([wide(x["psi"]), 16 * WS[v] % Q * challenge(pk, APPROVED, x["w1"])[:, None] % Q * ONE, [equation(crew, x, v)]]) for x in log]))[:, 0]
    sigma = mix(lag(0, C + [v]), [crew[c].sigma[S.index(v)] for c in C] + [both[256:]])
    return both[:256], FP.centre(FP.intt(fmul(sigma, np.array([finv(a) for a in both[:256]]))[:, :6].T))


def gap(p, seen): return (seen["tau"][p.j] + seen["total"][p.j] + seen["mine"][p.j] - fdot(p.key[seen["t"]], wide(seen["psi"]))) % Q


def uniform(draw, v): return draw(k, 256, 11)


def rows(liars, log, pk):
    """Eleven equations modulo q in the NTT values of s2 for each liar and attempt."""
    left, right = [], []
    for x in log:
        c = 16 * challenge(pk, APPROVED, x["w1"]) % Q
        for p in liars:
            step = fmul((p.key[x["t"]] - p.key[0])[:, None] % Q, np.eye(6, 11, dtype=np.int64))
            left.append((c[:, None, None] * step % Q).transpose(2, 0, 1))
            right.append(gap(p, x))
    return np.concatenate(left), np.concatenate(right)


BASE, READ = 203, FP.intt(np.eye(256, dtype=np.int64))      # column j of READ takes coefficient j from NTT values
def spots(v, t): return (24 * C.index(v) + 6 * t + np.arange(6).reshape(2, 3)) % 256


def chosen(draw, v):
    """Slot t differs from slot 1 at X^0 and X^6, each time by a form that reads three coefficients of a polynomial as digits."""
    key = np.array([draw(256, 11)] * k)
    for t in range(1, k):
        key[t][:, [0, 6]] += (READ[:, spots(v, t)] * BASE ** np.arange(3)).sum(-1)
    return key % Q


def digit_rows(liars, log, pk):
    """Coefficients of c s2 stay under 102 in size, so ten of the eleven equations split into three."""
    left, right = rows(liars, log, pk)
    out, n = [], 0
    for x in log:
        c = challenge(pk, APPROVED, x["w1"])
        for p in liars:
            out.append((left[n], right[n]))
            for u in range(1, 11):
                y = int(FP.centre(right[n + u] * pow(16, -1, Q) % Q))
                for j in spots(p.j, x["t"])[u // 6]:
                    digit, row = (y + BASE // 2) % BASE - BASE // 2, np.zeros((256, 6), np.int64)
                    row[:, u % 6], y = READ[:, j] * c % Q, (y - digit) // BASE
                    out.append((row, digit % Q))
            n += 11
    return tuple(map(np.array, zip(*out)))


def second_part(left, right):
    v = qsolve(np.concatenate([left.reshape(len(left), -1), right[:, None]], 1))
    return FP.centre(FP.intt(v.reshape(256, 6).T)) if len(v) else None


def first_part(left, right, A, t):
    """With s2 = t - A s1 the unknowns are the 1,280 values of s1."""
    v = qsolve(np.concatenate([(np.einsum("eir,rli->eil", left, A) % Q).reshape(len(left), -1), ((np.einsum("eir,ri->e", left, FP.ntt(t)) - right) % Q)[:, None]], 1))
    return FP.centre(FP.intt(v.reshape(256, 5).T)) if len(v) else None


def from_second(s2, A, t):
    v = [qsolve(np.concatenate([A[:, :, i], y[:, None]], 1)) for i, y in enumerate(FP.ntt(t - s2).T)]
    return FP.centre(FP.intt(np.array(v).T)) if all(map(len, v)) else None


def forges(s1, rho, t, rng):
    A, (t1, _) = FP.expand_a(rho), FP.power2round(t)
    pk = FP.pk_encode(rho, t1)
    for _ in range(200):
        y = rng.integers(1 - FP.G1, FP.G1 + 1, (5, 256))
        w1 = FP.high_bits(FP.intt(FP.mat(A, FP.ntt(y))))
        ct = FP.challenge(FP.message_rep(pk, OTHER), w1)
        c = FP.ntt(FP.sample_in_ball(ct))
        z = y + FP.centre(FP.intt(c * FP.ntt(s1) % Q))
        h = FP.high_bits(FP.intt(FP.mat(A, FP.ntt(z)) - c * FP.ntt(t1 << FP.D) % Q)) != w1
        if abs(z).max() < FP.G1 - FP.BETA and h.sum() <= FP.OMEGA:
            try:
                mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(FP.sig_encode(ct, z, h), OTHER)
                return True
            except InvalidSignature:
                pass
    return False


def own_share(drop, count):
    w = World(1, drop)
    made, crew = w.generate(), {c: w.P[c] for c in C}
    log, verdicts, true = zip(*w.run(count, list(range(k))))
    right = [[(equation(crew, x, v) == fdot(w.P[v].key[0], wide(x["psi"]))).all() for v in GOOD] for x in log[:256]]
    keys = tag_keys(crew, log[:256])
    out = dict(made=made.count("pass"), true=sum(true), passed=sum("refused" not in v for v in verdicts), window=sum(set(v) == {"taken"} for v in verdicts), hits=sum(map(all, right)), some=sum(map(any, right)),
               found=sum((keys[:, n] == w.P[v].key[0]).all() for n, v in enumerate(GOOD)), quiet=sum(not any(gap(p, x).any() for p in crew.values()) for x in log))
    if count == 512:
        key, s2 = through_term(crew, log, w.pk, GOOD[0])
        s1 = from_second(s2, w.A, w.t)
        out.update(key=(key == w.P[GOOD[0]].key[0]).all(), s2=(s2 == w.s2).all(), forged=s1 is not None and forges(s1, w.rho, w.t, w.rng))
    while True:      # the next attempt whose true value misses the window
        seen, said = w.attempt(w.batch(), 1, scaler(crew))
        if not inside(seen["psi"]):
            return dict(out, taken=said.count("taken"), refused=said.count("refused"))


a, b, c = own_share((), 512), own_share(("own share",), 256), own_share(("own share", "one message"), 512)
print("1. Honest runs")
check("under all rules %d of 17 honest parties store the key; in %d of 512 attempts Low gives x - 16 c s2, in %d all nine honest signers pass their tags, and %d lie in the window" % (a["made"], a["true"], a["passed"], a["window"]),
      (a["made"], a["true"], a["passed"]) == (17, 512, 512) and 0 < a["window"] < 512)
print("2. D16: a signer sends its own share, term and pad toward its tag, as the others do")
check("honest runs still end: %d store the key, and all pass their tags in %d of 256 attempts" % (b["made"], b["passed"]), (b["made"], b["true"], b["passed"]) == (17, 256, 256))
check("%d of 256 attempts give a true equation in the tag key of each honest signer; under the rule %d give one for any signer" % (b["hits"], a["some"]), (b["hits"], a["some"]) == (256, 0))
check("the 256 equations over F give the tag keys of %d of nine honest signers; under the rule of %d" % (b["found"], a["found"]), (b["found"], a["found"]) == (9, 0))
check("with the equations of the same attempt, %d of nine take a false low part in the window where the true one misses it; under the rule %d take it and %d refuse at the tag" % (b["taken"], a["taken"], a["refused"]),
      (b["taken"], a["taken"], a["refused"]) == (9, 0, 9))
check("if it sends share and pad and keeps its term, all pass in %d of 512 attempts, which give its tag key: %s, s2: %s, and with t a signature that OpenSSL accepts on a message that nobody approved: %s; under the rule %s, %s, %s" % (
    c["passed"], c["key"], c["s2"], c["forged"], a["key"], a["s2"], a["forged"]), c["passed"] == 512 and c["key"] and c["s2"] and c["forged"] and not (a["key"] or a["s2"] or a["forged"]))

print("3. D18 with the same equations in C15: key generation has no rows on equal slots")
for text, liars, name, count in (("one tag key with uniform slots", C[:1], uniform, 140), ("one tag key with chosen slots", C[:1], chosen, 42), ("eight tag keys with chosen slots", C, chosen, 6)):
    w = World(2, ("equal slots",))
    made, mine = w.generate(liars, name), [w.P[v] for v in liars]
    log, verdicts, _ = zip(*w.run(count, [1, 2, 3, 4]))
    seen = w.attempt(w.batch(), 0)[0]
    idle = not any(gap(p, seen).any() for p in mine)
    check("%s: %d of 17 store the key, honest signers pass their tags in %d of %d attempts, and an attempt in slot 1 shows nothing: %s" % (text, made.count("pass"), sum("refused" not in v for v in verdicts), count, idle),
          made.count("pass") == 17 and all("refused" not in v for v in verdicts) and idle)
    if name is uniform:
        s2 = second_part(*rows(mine, log, w.pk))
        check("   %d attempts in the other slots give all of s2" % count, s2 is not None and (s2 == w.s2).all())
    count = 117 if name is uniform else count
    s1 = first_part(*(rows if name is uniform else digit_rows)(mine, log[:count], w.pk), w.A, w.t)
    check("   with t, %d attempts give s1, and OpenSSL accepts a signature on a message that nobody approved" % count, s1 is not None and (s1 == w.s1).all() and forges(s1, w.rho, w.t, w.rng))
    said = [World(2).generate(liars, name, bend) for bend in (False, True)]
    check("   control: under the rule %d of 17 store the key and %d refuse at the sum over the slots; with a false value at a level that clears the gap at node 0, %d and %d" % tuple(x.count(y) for x in said for y in ("pass", "sum")),
          said == [["sum"] * 17] * 2)
check("control: with equal slots the sum toward each cheater follows from its key and the opened value in %d of 512 attempts" % a["quiet"], a["quiet"] == 512)
print("%d checks fail" % len(bad))
sys.exit(1 if bad else 0)
