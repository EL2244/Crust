"""What a later read of the good parties' disks gives beside recorded branches (proofs/resets-lift-seeds.md, section 8).

Run: python3 resets-lift-seeds-fall.py   (about three minutes)
Models: the messages that each play reads, at ML-DSA-65's sizes, on points, pads, covers, tags and seals. A stream is a generator seeded by SHAKE256.
Batches are ideal: a wire is a mask from seeds plus the recorded reply that gives it its value. Copies send on replies that the coordinator makes up,
and make the public tests that come before their message. Approvals, gates, checks and rounds that no play reads are left out. That no check comes first is read
from the schedules of the text, which do not run here.
Nobody is corrupt in the run. Later the adversary reads disks: seeds, shares, pair keys, keys of covers and, through the ML-KEM key, each secret
that was sent to the party. Under links each pair key also hashes a secret from each end, which a party erases, and serves pads, tags and bundles.
A bare model has no pads, covers or tags. Where points are spare, a bare line shows that the control before it fails by these. Elsewhere the degree asks for the missing point.
In Frazil a prime field of 255 bits stands for the fields of keys and of the test, verdict bits are drawn, a hash stands for Pick, and the walk
through garbled tables is ideal. A play counts if its s1 is the true one and OpenSSL accepts a signature under it on a message that nobody approved.
"""
from itertools import combinations, count
from math import comb, log2

from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa65 import *

rng, P, BIG, G = np.random.default_rng(1), 1021, 2 ** 255 - 19, 2 * GAMMA2
H = lambda *x, n=32: shake256(repr(x).encode(), n)
number = lambda b: int.from_bytes(b, "little")
def draw(shape, m, *label):
    if m != BIG: return np.random.default_rng(list(H(*label))).integers(0, m, shape)
    k = int(np.prod(shape)); b = H(*label, n=40 * k); out = [number(b[40 * i:40 * i + 40]) % m for i in range(k)]
    return out[0] if shape == () else np.array(out, object).reshape(shape)


class World:
    """Holders 0 to n - 1 at the points 1 to n. With no list of reads it holds all keys. Else it holds what these disks show, and junk elsewhere."""
    def __init__(w, n, f, link=False, name=0, read=None, known=(), replies=None, bare=False):
        w.n, w.f, w.link, w.name, w.read, w.known, w.replies, w.bare, w.kept = n, f, link, name, read, known, {} if replies is None else replies, bare, {}
    def seen(w, read, known=()): return World(w.n, w.f, w.link, w.name, set(read), known, w.replies, w.bare)
    def has(w, ok, *label): return H(w.name, *label) if w.read is None or ok else H("junk", *label)
    def seed(w, U): return w.has(w.read is not None and w.read - set(U), "seed", U)
    def key(w, j, l):
        a, b = sorted((j, l)); k = w.has(w.read is not None and w.read & {a, b}, "pair", a, b)
        sent = lambda x, y: w.has(w.read is not None and (y in w.read or x in w.read and x in w.known), "secret", x, y)
        return H(k, sent(a, b), sent(b, a)) if w.link else k
    def mask(w, j, shape, m, label, at=0, owner=None):
        """The point of j, or with j = None the value, of a drawn wire in the slot at."""
        out = 0
        for U in combinations(range(w.n), w.f):
            if j in U or owner in U: continue
            phi = 1
            for u in U: phi = phi * ((at if j is None else j + 1) - u - 1) * pow(at - u - 1, -1, m) % m
            out = (out + draw(shape, m, w.seed(U), label) * phi) % m
        return out
    def wire(w, value, m, label, rid=0):
        """Records the reply that turns a mask of the batch rid into this value."""
        w.replies[label] = ((value - w.mask(None, np.shape(value), m, (label, rid))) % m, m)
    def point(w, j, label, at=0, rid=0):
        if (j, label, at, rid) not in w.kept: e, m = w.replies[label]; w.kept[j, label, at, rid] = (w.mask(j, np.shape(e), m, (label, rid), at) + e) % m
        return w.kept[j, label, at, rid]
    def term(w, j, senders, form, shape, m, view):
        pads = sum((1 if j < l else -1) * draw(shape, m, w.key(j, l), "pad", view) for l in senders if l != j and not w.bare)
        return (lagrange([l + 1 for l in senders], 0, m)[senders.index(j)] * form(w, j) + pads) % m
    def bundle(w, j, senders, form, shape, m, view):
        """Four senders on the slots 0 and -1, with the anchors {0, 2} and {1, 3}, so that each set of three has a key for covers."""
        out = (j + 2) * form(w, j, 0) - (j + 1) * form(w, j, -1)
        for B in combinations(senders, 3):
            if j in B and not w.bare: out = out + draw(shape, m, w.has(w.read is not None and w.read & set(B), "cover", B), view) * (j + 1) * (j + 2) * (j - min(set(senders) - set(B)))
        return out % m
    def tag(w, l, j, view): return H(0 if w.bare else w.key(l, j), "seal", view, l, j)


def sent(w, adv, j, senders, here, form, shape, m, view, guards, send):
    """The message of j, less the seal from the tags that were sent or that the disks give."""
    seal = lambda tags: draw(shape, m, "seal-stream", view, j, tags) if guards else 0
    return send(w, j, senders, form, shape, m, view) + seal([w.tag(l, j, view) for l in guards if l != j]) - seal([(w if l in here else adv).tag(l, j, view) for l in guards if l != j])
def opened(w, adv, senders, here, form, shape, m, view, guards=(), packed=False):
    """The parties in here send on this view, and tag if they are guards. The adversary later adds what the disks give. It sums, or reads both slots of a bundle.
    If a term is missing, it takes off the pads that it knows and interpolates through the points that it has. Three points of a bundle fix one sum of both slots, which it reads as equal."""
    send = World.bundle if packed else World.term
    out = {j: sent(w, adv, j, senders, here, form, shape, m, view, guards, send) if j in here else send(adv, j, senders, form, shape, m, view) for j in senders}
    if packed and len(set(here) | adv.read) == 3:
        xs = [j + 1 for j in sorted(set(here) | adv.read)]; u, v, *wt = lagrange([0, -1] + xs[:2], xs[2], m)
        return np.array([(out[xs[2] - 1] - wt[0] * out[xs[0] - 1] % m - wt[1] * out[xs[1] - 1] % m) * pow(u + v, -1, m) % m] * 2)
    if packed: return np.array([interpolate([j + 1 for j in senders], out.values(), a, m) for a in (0, -1)])
    if set(senders) <= set(here) | adv.read: return sum(out.values()) % m
    undo = lambda j: (out[j] - adv.term(j, senders, lambda x, i: 0, shape, m, view)) % m * pow(lagrange([l + 1 for l in senders], 0, m)[senders.index(j)], -1, m) % m
    have = sorted(set(senders) & set(here) | adv.read)
    return interpolate([j + 1 for j in have], [form(adv, j) % m if j in adv.read else undo(j) for j in have], 0, m)


def false_top(key, *label, cap=None):
    """High bits that the coordinator made up, and their challenge."""
    for i in count():
        w1 = draw((K, N), 16, "top", i, *label); c = challenge(message_hash(key.pk, b"approved"), w1)[1]
        if cap is None or (zmul(c, conjugate(c))[1:128] ** 2).sum() <= cap: return w1, c
def preimage(A, v): v = ntt(v); return centre(intt(np.array([solve(A[:, :, k], v[:, k])[0] for k in range(N)]).T))
def invert(M, p):
    A = np.c_[M % p, np.eye(len(M), dtype=np.int64)]
    for i in range(len(M)):
        rows = i + np.flatnonzero(A[i:, i])
        if not len(rows): return None
        A[[i, rows[0]]] = A[[rows[0], i]]; A[i] = A[i] * pow(int(A[i, i]), -1, p) % p
        A = (A - np.where(np.arange(len(M)) == i, 0, A[:, i])[:, None] * A[i]) % p
    return A[:, len(M):]
def setting(n, f, read, link, known=(), rid=0, bare=False):
    key, w = Key(rng), World(n, f, link, int(rng.integers(1 << 60)), bare=bare)
    w.wire(key.s1, Q, "s1", rid); w.wire(key.s2, Q, "s2", rid)
    return key, w, w.seen(read, known)
def gives(key, s1):
    """The judge."""
    if s1 is None or (s1 != key.s1).any(): return False
    mu = message_hash(key.pk, b"never approved")
    while True:
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2; w1 = high(apply(key.A, y)); ct, c = challenge(mu, w1)
        if sig := finish(key.A, key.t1, w1, ct, c, y + zmul(c, s1)): break
    mldsa.MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, b"never approved")
    return True


def disks(n, f, read):
    key, w, adv = setting(n, f, read, False)
    return gives(key, centre(interpolate(range(1, f + 2), [adv.point(j, "s1") for j in range(f + 1)], 0)))


def keygen(n, f, read, copies, link=False, sealed=False, restart=None, bare=False):
    """Copies take a false rho and send their terms of t. With restart they are processes that start anew, draw a salt, and test Join on the sums that the coordinator has."""
    draws = {j: rng.bytes(64) for j in range(n)}; name = lambda d: H("name", [H("salt", "own key", j, "count 0", d[j], n=64) for j in range(n)])
    rid = name(draws); key, w, adv = setting(n, f, read, link, rid=rid, bare=bare)
    if restart:
        new = name(draws | {j: rng.bytes(64) for j in copies if restart == "new bytes"}); mac = lambda l, j, x: number(H(w.key(l, j), "join", x, l, j))
        for j in copies:
            told = want = 0
            for l in set(range(n)) - {j}: told ^= mac(l, j, new if l in copies else rid); want ^= mac(l, j, new)      # of a good holder only the recorded bytes exist
            if told != want: return False
        rid = new
    B, t = expand_a(H("false rho")), np.zeros(K * N, dtype=np.int64)
    for k in range(n if sealed else 1):      # sealed, t opens in pieces, each from f + 1 holders
        at, panel = (slice(K * N * k // n, K * N * (k + 1) // n), sorted((k + i) % n for i in range(f + 1))) if sealed else (slice(None), list(range(n)))
        t[at] = opened(w, adv, panel, copies, lambda x, j: (apply(B, x.point(j, "s1", 0, rid)) + x.point(j, "s2", 0, rid)).ravel()[at], len(t[at]), Q, (rid, "false rho", k), range(n) if sealed else ())
    return gives(key, preimage((key.A - B) % Q, key.t - t.reshape(K, N)))


def cubes(copies, sealed=False, link=False, bare=False):
    """Lean key generation among four on two slots (specs/yedoma.md, section 8, with no spares and no drops, which are public). Holder 0 is read.
    Copies take a false reply to the kept squares and send their packed cubes. The cubes of the true run leave nine cases for a point of the bundle.
    A case fits if what it leaves of the messages is a multiple of the cover of the set {1, 2, 3}, which no disk gives."""
    w = World(4, 1, link, int(rng.integers(1 << 60)), bare=bare); adv, O, n, d = w.seen({0}), [0, 1, 2, 3], 2816, {0: 1, -1: 2}
    root = lambda x: power(x, 1862315); trit = lambda a: centre((a * inverse(root(power(a, 3))) - power(a * inverse(root(power(a, 3))), 2)) % Q * pow(1898495, -1, Q))
    vector = lambda a: np.concatenate([trit(a[at][:n // 2]) + 3 * trit(a[at][n // 2:]) for at in (0, -1)])
    a = {at: w.mask(None, n, Q, ("a", at)) for at in (0, -1)}; s = vector(a); key = Key(rng, s[:1280].reshape(L, N), s[1280:].reshape(K, N))
    for at in (0, -1): w.wire(a[at] * a[at] % Q, Q, ("square", at))
    cube = {at: power(a[at], 3) for at in (0, -1)}      # the reply of the true run
    form = lambda x, j, at: x.mask(j, n, Q, ("a", at), at) * (x.point(j, ("square", at), at) + d[at]) % Q
    got = {j: sent(w, adv, j, O, copies, form, n, Q, "false squares", O if sealed else (), World.bundle) for j in copies}
    turn, z, fits, found = pow(-1 - 1898495, 1, Q) * pow(2, -1, Q) % Q, lambda j: j * (j + 1) * (j + 2), 0, {0: 1, -1: 1}      # a cube root of 1
    for i in range(9):
        x = {at: root(cube[at]) * pow(turn, k, Q) % Q for at, k in ((0, i % 3), (-1, i // 3))}
        line = lambda j, at, own, v: sum(u * y % Q for u, y in zip(lagrange([1, at], j + 1), (own, v))) % Q
        case = lambda _, j, at: line(j, at, adv.mask(0, n, Q, ("a", at), at), x[at]) * (line(j, at, adv.point(0, ("square", at), at), x[at] * x[at] % Q) + d[at]) % Q
        left = {j: (got[j] - adv.bundle(j, O, case, n, Q, "false squares")) % Q for j in copies}; one = min(copies)
        ok = np.all([left[j] == 0 if bare else (left[j] * z(one) - left[one] * z(j)) % Q == 0 for j in copies], 0)
        fits, found = fits + ok, {at: np.where(ok, x[at], found[at]) for at in x}
    return (fits == 1).all() and gives(key, vector(found)[:1280].reshape(L, N))


PART = dict(w=(26, 24, 64), K=(17, 24, 32), F=(15, 16, 32))      # test slots, and the values of h and of iota
def attempt(key, w, a):
    """Wires for the test slots of a new nonce. Near places fill them in order, and an empty one has the place 0. One more empty slot fills the last bundle."""
    y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)); x = ((Q - 1) // 2 - 16 * apply(key.A, y)).ravel() % Q; k, e = x // 16, np.where(y < 0, y + GAMMA1, y - GAMMA1).ravel()
    near = (e >= -511) & (e <= 512)
    for part, flags in (("w", (k <= 511) | (k >= G - 512)), ("K", near[:768]), ("F", near[768:])):
        J, Hh, I = PART[part]; at = np.zeros(J + J % 2, dtype=np.int64); found = np.flatnonzero(flags); at[:len(found)] = found
        w.wire(np.eye(Hh, dtype=np.int64)[at // I], P, ("a", a, part)); w.wire(np.eye(I, dtype=np.int64)[at % I], P, ("b", a, part)); w.wire(rng.integers(0, P, len(at)), P, ("zeta", a, part))
def shifts(x, j, c, part, at=0):
    """The points of c s2 or c s1 modulo p at the places (h, iota) of a part."""
    if (j, c.tobytes(), part, at) not in x.kept:
        s = x.point(j, "s2p" if part == "w" else "s1p", at)[dict(w=slice(6), K=slice(3), F=slice(3, 5))[part]]
        x.kept[j, c.tobytes(), part, at] = zmul(c, s).reshape(PART[part][1:]) % P
    return x.kept[j, c.tobytes(), part, at]
def rows(x, j, role, As, part, at): return np.concatenate([x.point(j, (role, a, part), at) for a in As])
def runmask(x, j, As, part, at, label): J, Hh, _ = PART[part]; return x.mask(j, (len(As) * (J + J % 2), Hh), P, ("runmask", As, part, label), at)
def fetch(w, adv, O, here, As, part, c, view, packed, sealed, fresh):
    """The true replies to Fetch on all test slots of a part of these attempts. Packed, test slot j lies in slot j mod 2."""
    J, Hh, _ = PART[part]; J = len(As) * (J + J % 2)
    form = lambda x, j, at=0: (rows(x, j, "b", As, part, at) @ shifts(x, j, c, part, at).T - runmask(x, j, As, part, at, view if fresh else 0))[slice(-at, None, 2) if packed else slice(None)] % P
    out = opened(w, adv, O, here, form, (J // 2 if packed else J, Hh), P, ("fetch", As, part, view), O if sealed else (), packed)
    return out.transpose(1, 0, 2).reshape(J, Hh) if packed else out
def yedoma_setting(n, f, read, link, attempts):
    key, w, adv = setting(n, f, read, link); w.wire(key.s1, P, "s1p"); w.wire(key.s2, P, "s2p")
    for a in range(attempts): attempt(key, w, a)
    return key, w, adv


def yedoma(n, f, read, sets, here, parts="KF", link=False, packed=False, sealed=False, fresh=False):
    """Two false tops for each attempt. The last test slot of a part shows the column iota = 0 of (c1 - c2) times the key."""
    step = PART[parts[0]][2]; key, w, adv = yedoma_setting(n, f, read, link, step)
    for turn in count():
        tops = [[false_top(key, a, b, turn)[1] for b in (0, 1)] for a in range(step)]
        inv = invert(np.concatenate([zmul(c1 - c2, np.eye(N, dtype=np.int64))[:, ::step].T for c1, c2 in tops]), P)
        if inv is not None: break
    last = lambda a, b: np.concatenate([fetch(w, adv, sets[b], here[b], (a,), x, tops[a][b], b, packed, sealed, fresh)[PART[x][0] - 1] for x in parts])
    s = centre(inv @ np.concatenate([(last(a, 0) - last(a, 1)).reshape(-1, N // step).T % P for a in range(step)]), P).T
    return gives(key, s if parts == "KF" else preimage(key.A, key.t - s))


def by_shift(read, here, folds, attempts, link=False):
    """Four of four, with a packed Fetch that is fresh, on 257 views. All attempts get one false top on each view, and each Shift shows zeta plus one coefficient.
    With folds Shift reads the reply zero to Fetch, so a test slot also holds the true reply in its row h, which is guessed. Else Shift has degree three.
    Empty test slots give s2[0], s1[0] and s1[3]. One with a near place gives its polynomial times an unknown power of X. Two more polynomials serve, and t fixes their names and powers."""
    O = [0, 1, 2, 3]; key, w, adv = yedoma_setting(4, 1, read, link, attempts); got, off = [], []
    for turn in count():
        tops = [false_top(key, i, turn)[1] for i in range(N + 1)]; inv = invert(conjugate(np.array(tops[1:]) - tops[0]), P)
        if inv is not None: break
    ratio = lambda j, at: lagrange([1, 2, 3, 4], at, P)[j] * pow(lagrange([1, 2, 3, 4], 0, P)[j], -1, P) % P      # each test slot is weighed at its own slot
    As = tuple(range(attempts)); real = lambda v, part: v.reshape((attempts, -1) + v.shape[1:])[:, :PART[part][0]]
    for i, c in enumerate(tops):
        def shift(x, j, part, at):
            Y = runmask(x, j, As, part, at, i) if folds else rows(x, j, "b", As, part, at) @ shifts(x, j, c, part, at).T % P
            return real((rows(x, j, "zeta", As, part, at) + (rows(x, j, "a", As, part, at) * Y).sum(1)) % P, part)
        even = np.concatenate([np.arange(PART[part][0]) % 2 == 0 for part in "wKF"])
        form = lambda x, j, at: np.concatenate([shift(x, j, part, at) for part in "wKF"], 1)
        got.append(opened(w, adv, O, here, lambda x, j: np.where(even, form(x, j, 0), form(x, j, -1) * ratio(j, -1) % P), (attempts, 58), P, ("shift", i)).ravel())
        if folds: off.append(np.concatenate([real(np.pad(fetch(w, adv, O, here, As, x, c, i, True, False, True), ((0, 0), (0, 24 - PART[x][1]))), x) for x in "wKF"], 1).reshape(-1, 24))
        w.kept, adv.kept = ({k: v for k, v in x.kept.items() if not isinstance(k[1], bytes)} for x in (w, adv))
    d = np.array(got)[:, :, None] + (np.array(off) if folds else 0); d = (d[1:] - d[0]) % P
    turned = centre((inv.astype(float) @ d.reshape(N, -1)).astype(np.int64), P).T.reshape(d.shape[1], -1, N)
    rot = lambda s, k: np.r_[-s[N - k:], s[:N - k]]; kind = lambda s: min(x.tobytes() for k in range(N) for x in (rot(s, k), -rot(s, k)))
    s20, s10, s13 = turned[[25, 42, 57], 0]; seen, facts = {kind(s20), kind(s10), kind(s13)}, []      # the last test slots are empty
    for slot, h in zip(*np.nonzero(abs(turned).max(2) <= ETA)):
        s, part = turned[slot, h], "w" if slot % 58 < 26 else "K" if slot % 58 < 43 else "F"; at = int(h) * PART[part][2]
        if any((s == x).all() for x in (s20, s10, s13)) or kind(s) in seen: continue
        seen.add(kind(s)); names = [at // N + dict(w=5, K=0, F=3)[part]] if folds else dict(w=range(6, 11), K=(1, 2), F=(4,))[part]      # 0 to 4 name s1, and 5 to 10 name s2
        facts.append((ntt(np.array([rot(s, k) for k in (range(at % N, at % N + PART[part][2]) if folds else range(N))])), names))
    if len(facts) < 2: return False
    U = [1, 2, 4]; rest = (ntt(key.t) - key.A[:, 0] * ntt(s10) - key.A[:, 3] * ntt(s13)) % Q; (Ra, one), (Rb, two) = facts[:2]
    row = lambda l: (key.A[l - 5][U], rest[l - 5], -1) if l > 4 else (np.outer(np.equal(U, l), np.ones(N, dtype=np.int64)), 0 * rest[0], 1)
    for a, b in ((a, b) for a in one for b in two if a != b):
        (ra, ca, sa), (rb, cb, sb) = row(a), row(b); M = np.array([key.A[0][U], ra, rb]); cross = lambda x, y: (x[[1, 2, 0]] * y[[2, 0, 1]] - x[[2, 0, 1]] * y[[1, 2, 0]]) % Q
        col = np.array([cross(M[1], M[2]), cross(M[2], M[0]), cross(M[0], M[1])]); col = col * inverse((M[0] * col[0] % Q).sum(0)) % Q      # columns of the inverse of M in each slot of the NTT
        base = (col[0] * (rest[0] - ntt(s20)) % Q + col[1] * ca % Q + col[2] * cb % Q) % Q
        head = lambda v: intt(v % Q)[..., :2]; ok = (abs(centre(head(base) + head(sa * col[1] * Ra[:, None])[:, None] + head(sb * col[2] * Rb[:, None])[None])) <= ETA).all((2, 3))
        for i, k in zip(*np.nonzero(ok)):
            x = centre(intt((base + sa * col[1] * Ra[i] % Q + sb * col[2] * Rb[k]) % Q)); s1 = np.array([s10, x[0], x[1], s13, x[2]])
            if abs(centre(key.t - apply(key.A, s1))).max() <= ETA: return gives(key, s1)
    return False


def passes(form, f, t, psi, w1, D, ct0=None):
    """The public tests of a signer on a reply for a block, and with c t0 those on hints, for the rows with f up to 3 (specs/nunatak-cores.md, sections 1 and 4, and specs/serac.md, section 2)."""
    b = 18 if form in ("first", "second") else {"exact": (15, 15, 14), "coarse": (16, 16, 17)}[form][f - 1]
    up, down = -((Q - (f + 1) * 2 ** 23) // 2 ** b), f + 1 + 16 * (form != "exact")
    if form != "exact":
        r = (psi + w1) // 16 - GAMMA2
        return ((r + ct0 <= -GAMMA2) | (r + ct0 > GAMMA2)).sum() <= OMEGA if ct0 is not None else ((psi >= up + 16 * BETA) & (psi < Q - down - 16 * BETA)).all()
    R = t * ((18, 18, 27)[f - 1] - 1); c0 = (16 * R + 15 * t - up + down) // 32; rho = 16 * D - (2 ** 19 * D + Q) // (2 * Q) * Q // 2 ** 14
    v = psi + w1 - 8 * G; hi, lo = v // 16 + c0, -((15 * t - v) // 16) - R + c0
    if ct0 is not None: return ((hi + ct0 > GAMMA2) | (lo + ct0 <= -GAMMA2)).sum() <= OMEGA
    return ((psi >= rho + up + 16 * BETA) & (psi < rho + Q - down - 16 * BETA) & (lo > BETA - GAMMA2) & (hi < GAMMA2 - BETA)).all()


def cores(form, n, f, t, read, copies, stages=1, by="blocks", link=False, known=(), other=False, reply=8 * G):
    """Nunatak (coarse, exact) and Serac (first, second kind) after two false tops. Each stage opens on the replies so far, and a copy goes on only if its tests pass."""
    key, w, adv = setting(n, f, read, link, known); S, D, got = list(range(t)), rng.integers(0, Q, K * N), []
    for b in (0, 1):
        item = b if other else 0
        if ("core", item) not in w.replies: w.wire(rng.integers(0, Q, K * N), Q, ("core", item)); w.wire(rng.integers(0, Q, (L, N)), Q, ("nonce", item))
        w1, c = false_top(key, b, cap=1700 if form in ("first", "second") else None); low, nonce, told = np.zeros(K * N, dtype=np.int64), 0, np.full(K * N, reply)
        for s, stage in enumerate(np.array_split(np.arange(K * N), stages)):
            for i in range(t if form == "second" else 1):
                at, panel = (stage[i * len(stage) // t:(i + 1) * len(stage) // t], sorted((i + k) % t for k in range(t // 2 + 1))) if form == "second" else (stage, S)
                low[at] = opened(w, adv, panel, copies, lambda x, j: (x.point(j, ("core", item)) - 16 * mul(c, x.point(j, "s2")).ravel())[at], len(at), Q, ("block", b, s, i), S if form == "second" else ())
            if not passes(form, f, t, told[stage], w1.ravel()[stage], D[stage]): break
        else:
            if by == "nonce" and passes(form, f, t, told, w1.ravel(), D, zmul(c, key.t0).ravel()):
                nonce = opened(w, adv, S, copies, lambda x, j: x.point(j, ("nonce", item)) + 8 * mul(c, x.point(j, "s1")), (L, N), Q, ("nonce", b))
        got.append((c, low.reshape(K, N), nonce))
    (c1, x1, n1), (c2, x2, n2) = got
    return gives(key, divide(np.zeros((L, N), dtype=np.int64) + n1 - n2, 8 * (c1 - c2)) if by == "nonce" else preimage(key.A, key.t - divide(x2 - x1, 16 * (c1 - c2))))


def frazil(n, f, read, first, second, here, rounds=3, link=False, coin=0, old_key=False, mask="old"):
    """All of the set first run a list, one position at a time, until a response shows. Then the parties in here answer a list of the set second, on the same coin
    and with this attempt and kit in front. They are told the coin plus coin, and the old D, the value 0, or, in a control, a D at which the true verdict bit is 0."""
    key, w, adv = setting(n, f, read, link); k = len(first) - f; lanes, size, cells = [-(s + 1) for s in range(k)], -(-L * N // k), 128 if rounds == 3 else 16
    val = lambda x, j, name, a=0, owner=None: x.mask(j, (), BIG, (name, a, owner), owner=owner if name in ("xi", "xi2", "sigma", "delta", "K", "Delta") else None)
    seed = lambda l, a, b: (val(w, None, "sigma", a, l) + b * val(w, None, "delta", a, l)) % BIG
    bits, e, rows, bundles, own, none, arc = {}, {}, {}, {}, {}, w.seen(()), lambda v: v * cells // BIG
    for a in range(16):
        mu = rng.integers(0, Q, L * N); w.wire(mu, Q, ("mu", a)); e[a] = (rng.integers(-2 ** 18, 2 ** 18, L * N) - mu) % Q      # Commit shows y - mu
        bits[a] = (rng.random(cells) < 0.5).astype(np.int64); w.wire(bits[a].astype(object), BIG, ("b", a))
        if rounds == 3: own[a] = {(l, b): seed(l, a, b) for l in range(n) for b in (0, 1)}; continue
        cover = lambda g, g2: np.array([number(H("row", H(w.name, "table key", g2, a, j), g)) for j in range(cells)], object)
        rho = lambda g, l, b: seed(g, a, b) if l == g else number(H(w.key(g, l), "bundle", a, g, l, b)) % BIG
        for g in range(f + 1):      # the first f + 1 preparers garble, and the first 2f + 1 send the rows
            rows[a, g] = opened(w, none, list(range(2 * f + 1)), range(n), lambda x, j: val(x, j, "sigma", a, g) + x.point(j, ("b", a)) * val(x, j, "delta", a, g), cells, BIG, ("rows", a, g)) + sum(cover(g, g2) for g2 in range(f + 1))
            bundles[a, g] = [[(rho(g, l, b) + draw((), BIG, "bundle", a, g, l, seed(g, a, b))) % BIG for l in range(n)] for b in (0, 1)]
        own[a] = {(l, b): number(H("key", a, l, b, [rho(g, l, b) for g in range(f + 1)])) for l in range(n) for b in (0, 1)}
    test = lambda x, j, a, c: (x.mask(j, N, BIG, ("u", a)) @ c.astype(object) + val(x, j, "r", a)) % BIG      # T(c) plus the mask of the kit
    def walk(a, g, v, label):
        """The ideal walk through the tables of g: the label of v gives the key of its row."""
        return H(w.name if label == (val(w, None, "K", a, g) + v * val(w, None, "Delta", a, g)) % BIG else "junk", "table key", g, a, arc(v))
    def Z(x, j, a, c):
        ell, out = lagrange(lanes, j + 1), np.zeros(size * k, dtype=np.int64)
        for s in range(k): out[s:L * N:k] = ell[s] * ((x.point(j, ("mu", a), lanes[s]) + mul(c, x.point(j, "s1", lanes[s])).ravel())[s::k] % Q) % Q
        return out.reshape(size, k).sum(1) % Q
    tags = lambda x, l, S, d, who: sum(number(x.tag(j, l, d)) for j in S if j != l and j in who)
    log = {}
    def run(S, here, adv, items, told=None, reply=None, steps=16):
        add = lambda form, view: opened(w, adv, S, here, form, (), BIG, view)
        d = d1 = H("list", S, items); kappa = add(lambda x, j: val(x, j, "kappa"), (d, "coin")); told = kappa if told is None else told; ch, guess = {}, {}
        for i, a in enumerate(items[:steps]):
            c = false_top(key, "pick", told, d1, i, cap=1250)[1]; d = H(d, told, c.tobytes())
            if rounds == 3: D = add(lambda x, j: test(x, j, a, c), (d, "mask")); D = D if reply is None else reply; d = H(d, D)
            for l in here if i == 0 else ():
                total = add(lambda x, j: val(x, j, "xi", 0, l) + val(x, j, "lambda", 0, l) * (val(x, j, "kappa") - told), (d, "key", l))
                total = (total + tags(w, l, S, d, here) + tags(adv, l, S, d, set(S) - set(here))) % BIG
                if old_key and ("xi", l) in log: total = (log["xi", l] - tags(adv, l, first, log["d"], read) + tags(adv, l, S, d, read)) % BIG
                log.setdefault("d", d); log.setdefault(("xi", l), total)
                ch[l], guess[l] = H("chain", d, l, (val(w, None, "xi", 0, l) + tags(w, l, S, d, S)) % BIG), H("chain", d, l, total)
            for g in set(S[:f + 1]) & set(here) if rounds == 3 else ():
                total = add(lambda x, j: val(x, j, "xi2", a, g) + val(x, j, "lambda2", a, g) * (test(x, j, a, c) - D), (d, "keeper", g))
                ch[g], guess[g] = H(ch[g], val(w, None, "xi2", a, g)), H(guess[g], log.setdefault(("xi2", a, g), total))
            if rounds == 3: forms = {l: lambda x, j, l=l: val(x, j, "sigma", a, l) + x.point(j, ("b", a))[arc(D)] * val(x, j, "delta", a, l) for l in S}
            else: forms = {"v": lambda x, j: test(x, j, a, c)} | {g: lambda x, j, g=g: val(x, j, "K", a, g) + test(x, j, a, c) * val(x, j, "Delta", a, g) for g in range(f + 1)}
            under = lambda shape, m, chain, *name: draw(shape, m, "body", d, chain, *name)
            body = {j: ({l: w.term(j, S, form, (), BIG, (d, "body", l)) + under((), BIG, ch[j], l) for l, form in forms.items()},
                        Z(w, j, a, c) + draw(size, Q, "lock", d, j, own[a][j, 1]) + under(size, Q, ch[j])) for j in here}
            sums = {l: sum(body[j][0][l] - under((), BIG, guess[j], l) if j in here else adv.term(j, S, form, (), BIG, (d, "body", l)) for j in S) % BIG for l, form in forms.items()}
            if rounds == 3: ways = [sums | log.get(("accept", a), {}), sums]      # accept seeds that have shown serve again
            else:
                path = [walk(a, g, sums["v"], sums[g]) for g in range(f + 1)]
                sigma = [(rows[a, g][arc(sums["v"])] - sum(number(H("row", x, g)) for x in path)) % BIG for g in range(f + 1)]
                ways = [log.get(("accept", a)) or {l: number(H("key", a, l, b, [(bundles[a, g][b][l] - draw((), BIG, "bundle", a, g, l, sigma[g])) % BIG for g in range(f + 1)])) for l in range(n)} for b in (1, 0)]
            points = [(body[j][1] - under(size, Q, guess[j]) - draw(size, Q, "lock", d, j, ways[0][j])) % Q if j in here else Z(adv, j, a, c) for j in S]
            z = np.array([interpolate([j + 1 for j in S], points, x) for x in lanes]).T.ravel()[:L * N]
            if abs(centre(z + e[a])).max() < 2 ** 19: log["accept", a] = ways[0]; return a, c, z, kappa, D if rounds == 3 else None
            for j in here: ch[j], guess[j] = H(ch[j], own[a][j, 0]), H(guess[j], ways[-1][j])
    a, c1, z1, kappa, D = run(first, first, none, list(range(16)))
    two = run(second, here, adv, [a, 15], kappa + coin, {"old": D, "zero": 0, "reject": int(np.argmin(bits[a])) * BIG // cells + cells}[mask], 1)
    return two is not None and gives(key, divide((z1 - two[2]).reshape(L, N), c1 - two[1]))


report("event", "three disks of five, no copy; key", disks(5, 2, {0, 1, 2}))
report("control", "two disks", disks(5, 2, {0, 1}))
for n, f, c in ((3, 1, 1), (5, 2, 2), (5, 2, 1)):
    report("event", f"key generation among {n}: {n - c} copies on a false rho, {c} read; no message; key", keygen(n, f, range(c), set(range(c, n))))
report("control", "one copy fewer: 3 copies, 1 read", keygen(5, 2, {0}, {2, 3, 4}))
report("event", "the same in the bare model", keygen(5, 2, {0}, {2, 3, 4}, bare=True))
report("event", "among 5, with t in pieces under seals of all: 3 copies, 2 read", keygen(5, 2, {0, 1}, {2, 3, 4}, sealed=True))
report("control", "one copy fewer: 2 copies, 2 read", keygen(5, 2, {0, 1}, {2, 4}, sealed=True))
report("event", "the same in the bare model", keygen(5, 2, {0, 1}, {2, 4}, sealed=True, bare=True))
report("event", "among 5: 3 restarts on old bytes repeat their salts, 2 read", keygen(5, 2, {0, 1}, {2, 3, 4}, restart="old bytes"))
report("control", "on new bytes Join fails", keygen(5, 2, {0, 1}, {2, 3, 4}, restart="new bytes"))
report("mend", "links", keygen(5, 2, {0, 1}, {2, 3, 4}, link=True))
report("event", "lean key generation among 4 on two slots: 2 copies on false squares, 1 read; no message; key", cubes({1, 2}))
report("control", "one copy fewer", cubes({1}))
report("event", "the same in the bare model", cubes({1}, bare=True))
report("control", "the cubes are sealed", cubes({1, 2}, True))
report("event", "the cubes are sealed, 3 copies", cubes({1, 2, 3}, True))
report("mend", "links", cubes({1, 2, 3}, True, link=True))
for n, f, c in ((3, 1, 1), (5, 2, 2), (5, 2, 1)):
    O, rest = list(range(n)), set(range(c, n))
    report("event", f"Yedoma, fixed set of {n}, whole Fetch on K and F: {n - c} copies, 32 attempts, {c} read; no release; key", yedoma(n, f, range(c), (O, O), (rest, rest)))
report("control", "one copy fewer: 3 copies, 1 read", yedoma(5, 2, {0}, (O, O), (rest, {2, 3, 4})))
O, rest = [0, 1, 2], {1, 2}
report("control", "among 3, the good party is not read", yedoma(3, 1, (), (O, O), (rest, rest)))
report("mend", "links", yedoma(3, 1, {0}, (O, O), (rest, rest), link=True))
report("event", "Yedoma, any 3 of 4: one copy, 32 attempts, 1 read; no release; key", yedoma(4, 1, {0}, ([0, 1, 2], [0, 1, 3]), ({1, 2}, {1, 3})))
report("control", "no copy", yedoma(4, 1, {0}, ([0, 1, 2], [0, 1, 3]), ({1, 2}, {3})))
report("mend", "links", yedoma(4, 1, {0}, ([0, 1, 2], [0, 1, 3]), ({1, 2}, {1, 3}), link=True))
O, rest = [0, 1, 2, 3], {1, 2, 3}
for parts, text in (("KF", "on K and F, as in runs on several attempts: 3 copies, 32"), ("w", "on w, as in runs on one: 3 copies, 64")):
    report("event", f"Yedoma, 4 of 4 on two slots, packed and sealed Fetch {text} attempts, 1 read; no release; key", yedoma(4, 1, {0}, (O, O), (rest, rest), parts, packed=True, sealed=True))
report("control", "one copy fewer", yedoma(4, 1, {0}, (O, O), ({2, 3}, {2, 3}), "w", packed=True, sealed=True))
report("event", "the same with the seal left out", yedoma(4, 1, {0}, (O, O), ({2, 3}, {2, 3}), "w", packed=True))
report("control", "the packed Fetch is fresh", yedoma(4, 1, {0}, (O, O), (rest, rest), "w", packed=True, fresh=True))
report("mend", "links", yedoma(4, 1, {0}, (O, O), (rest, rest), "w", packed=True, sealed=True, link=True))
got = sum(by_shift({0}, rest, False, 1) for _ in range(10))
report("event", f"the same with a fresh Fetch, by Shift of degree three: 3 copies with one attempt, each resumed 256 times, 1 read; no release; key in {got} of 10 runs", got > 5)
report("control", "one copy fewer, with three attempts", by_shift({0}, {2, 3}, False, 3))
report("mend", "links", by_shift({0}, rest, False, 3, link=True))
report("event", "by Shift on the reply to Fetch, with three attempts", by_shift({0}, rest, True, 3))
for form in ("coarse", "exact"):
    for n, f in ((3, 1), (5, 2), (7, 3)):
        report("event", f"Nunatak, {form} form, {f + 1} of {n}: one copy, one attempt, {f} read; no release; key from the nonce, after six blocks", cores(form, n, f, f + 1, range(f), {f}, 6, "nonce"))
    report("event", "3 of 5: key from three blocks", cores(form, 5, 2, 3, {0, 1}, {2}, 3))
    report("control", "a reply outside the window closes the attempt", cores(form, 5, 2, 3, {0, 1}, {2}, 3, reply=0))
report("event", "Nunatak, 3 of 5: 2 copies, 1 read", cores("coarse", 5, 2, 3, {0}, {1, 2}, 1, "nonce"))
report("control", "one copy fewer", cores("coarse", 5, 2, 3, {0}, {2}, 1, "nonce"))
report("control", "the copy opens another nonce", cores("coarse", 5, 2, 3, {0, 1}, {2}, 1, "nonce", other=True))
for by in ("nonce", "blocks"):
    report("mend", f"links, one copy and 2 read, by the {by}", cores("coarse", 5, 2, 3, {0, 1}, {2}, 1, by, link=True))
report("mend", "links, with the draw of one read signer known", cores("coarse", 5, 2, 3, {0, 1}, {2}, 1, "nonce", link=True, known={0}))
report("event", "links, with the draws of both known", cores("coarse", 5, 2, 3, {0, 1}, {2}, 1, "nonce", link=True, known={0, 1}))
report("event", "Serac, first kind, 3 of 5, three stages: one copy, one attempt, 2 read; no release; key", cores("first", 5, 2, 3, {0, 1}, {2}, 3))
report("control", "one read signer fewer", cores("first", 5, 2, 3, {0}, {2}, 3))
report("mend", "links", cores("first", 5, 2, 3, {0, 1}, {2}, 3, link=True))
for n, f, c in ((3, 1, 1), (5, 2, 2), (5, 2, 1)):
    report("event", f"Serac, second kind, {n} sign, two stages under seals: {n - c} copies, one attempt, {c} read; no release; key", cores("second", n, f, n, range(c), set(range(c, n)), 2))
report("control", "one copy fewer: 3 copies, 1 read", cores("second", 5, 2, 5, {0}, {2, 3, 4}, 2))
report("mend", "links", cores("second", 5, 2, 5, {0, 1}, {2, 3, 4}, 2, link=True))
for rounds, word in ((3, "three"), (2, "two")):
    for n, f, c in ((3, 1, 1), (5, 2, 2), (5, 2, 1)):
        S = list(range(n))
        report("event", f"Frazil in {word} rounds, fixed set of {n}: one release, {n - c} copies on a second list, {c} read; key", frazil(n, f, set(range(c)), S, S, S[c:], rounds))
    report("control", "one copy fewer: 3 copies, 1 read", frazil(5, 2, {0}, S, S, [2, 3, 4], rounds))
    S = [0, 1, 2]
    report("control", "among 3, the second list has a false coin", frazil(3, 1, {0}, S, S, [1, 2], rounds, coin=1))
    report("control", "the same, on the key of the first list with no tags of the other copy", frazil(3, 1, {0}, S, S, [1, 2], rounds, coin=1, old_key=True))
    if rounds == 3: report("event", "D = 0 in place of the old D, since all accept seeds have shown", frazil(3, 1, {0}, S, S, [1, 2], mask="zero"))
    report("mend", "links", frazil(3, 1, {0}, S, S, [1, 2], rounds, link=True))
    report("event", f"Frazil in {word} rounds, any 3 of 4: one release, one copy, 1 read; key", frazil(4, 1, {0}, S, [0, 1, 3], [1, 3], rounds))
    report("control", "no copy", frazil(4, 1, {0}, S, [0, 1, 3], [3], rounds))
    if rounds == 3: report("control", "a D whose verdict bit is 0, so the seed of the new signer stays shut", frazil(4, 1, {0}, S, [0, 1, 3], [1, 3], mask="reject"))
    report("mend", "links", frazil(4, 1, {0}, S, [0, 1, 3], [1, 3], rounds, link=True))
miss = lambda a: ((1 - 16384 / Q) ** (256 * a), (1 - 2 ** -10) ** (256 * a))      # no near place in a polynomial of w, or of y
print("chance that near places lie in two more polynomials, with 1, 2, 3 attempts:", ", ".join(f"{1 - x ** 5 * y ** 3 * (1 + 5 * (1 / x - 1) + 3 * (1 / y - 1)):.3f}" for x, y in map(miss, (1, 2, 3))))
tail = lambda n, x, J: sum(comb(n, i) * x ** i * (1 - x) ** (n - i) for i in range(J, J + 60))
print("log2 of the chance that the last test slot of w, K, F is not empty:", ", ".join(f"{log2(tail(n, x, J)):.1f}" for n, x, J in ((1536, (1024 * 16 + 1) / Q, 26), (768, 2 ** -10, 17), (512, 2 ** -10, 15))))
print("kB that a party sends for one run of links among 3, 5, 9, 17, 25:", ", ".join(f"{(64 + 1600 * (m - 1)) / 1000:.1f}" for m in (3, 5, 9, 17, 25)))
