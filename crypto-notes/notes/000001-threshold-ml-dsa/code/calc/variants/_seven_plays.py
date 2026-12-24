"""Moves of a lying coordinator beside two cheaters among seven, for stateless_seven_inputs.py. A move gives True if it worked."""
from itertools import product

from _seven_lead import *

TOP = (np.arange(19) == 18)[:, None].astype(np.uint8)


def solve(M, y):
    """x with x M = y modulo q, for rows y, or None."""
    n, a = len(M), [[int(v) for v in r] for r in np.hstack([M.T % Q, np.atleast_2d(y).T % Q])]
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c]), None)
        if p is None:
            return None
        a[c], a[p] = a[p], a[c]
        a[c] = [v * pow(a[c][c], -1, Q) % Q for v in a[c]]
        a = [r if i == c else [(v - r[c] * u) % Q for v, u in zip(r, a[c])] for i, r in enumerate(a)]
    return np.array(a)[:, n:].T


def from_high(w, c, y):
    x = None if y is None else solve(8 * neg(c), y.reshape(-1, w.z.n))
    return x is not None and np.array_equal(x.ravel(), w.s1 % Q)


def from_low(w, c, y):
    x = None if y is None else solve(-16 * neg(c), y.reshape(-1, w.z.n))
    return x is not None and np.array_equal(solve(w.A.T, w.t - x.ravel()).ravel(), w.s1 % Q)


def find(w, test, nonces=1, start=0):
    """A message whose values in the clear fit the move. A cheater finds one by trying."""
    for m in range(start, 10**5):
        msg = find.last = b"m%d" % m
        if test(w.mu(msg), lambda: [x[1] for x in story(w, msg, nonces)[0]]):
            return msg


def scene(w, *msgs, nonces=(0,)):
    sc = Scene(w, msgs)
    for msg in msgs:
        Drive(sc, msg, list(nonces)).run()
    return sc


def c_of(d, item): return ball(d.w.z, FI.challenge(d.c.mu, d.tops[d.items.index(item)]))
def knows(w, mu, nu, test): return next((j for j, (K, _) in enumerate(w.groups(w.shift(mu, nu))) if test(set(K))), None)
def hidden(w, mu, nu): return next((j for j, (_, Us) in enumerate(w.groups(w.shift(mu, nu))) if (0, 1) in Us), None)
def both(K): return {0, 1} <= K
def zero(K): return 0 in K
def passes(*marks): return lambda mu, tries: all(t[3] == m for t, m in zip(tries()[0], marks))
def index(d, j, item, h=None): return places(d.c.value(h or Holder(d.w, None), j, item)[0], d.c.add.w)
def say(d, nu, j, by): return lambda i: {(nu, j): ([(l, d.sc.ms[l].tags(*d.sc.ms[l].vouch(d.c, nu, j, H(d.c.on(d.entries, nu, j))))[i]) for l in by if l != i], None)}


def low(sc, msg, items, item, **more):
    d = Drive(sc, msg, items, **more)
    return d, d.run() is not None and d.open("low", item, False)


# A false entry of group j passes, so psi' opens under two challenges.
def moved(cheat, group=zero, test=lambda w, mu: True, items=((0, 0),), world=None, move=None, marks=()):
    def play(n):
        w = world(n) if world else n
        msg = find(w, lambda mu, tries: knows(w, mu, 0, group) is not None and test(w, mu) and passes(*marks)(mu, tries))
        sc, it = scene(w, msg, nonces=sorted({x[0] for x in items})), list(items)
        if msg not in sc.book:
            return False
        d0, a = low(sc, msg, it, it[0])
        d, j = Drive(sc, msg, it), knows(w, w.mu(msg), 0, group)
        d.enter()
        true = d.entries[0][j]
        d.entries[0][j] = move(d, j) if move else (true[0] ^ TOP, true[1])
        d.add()
        d.prove()
        more = cheat(d, j, d0)
        d.check(lambda i: d.vouches(i) | {(0, j): ((), None)} | (more(i) if more else {}))
        b = d.unmask() is not None and d.open("low", it[0], False)
        return b is not False and b is not None and from_low(w, c_of(d, it[0]) - c_of(d0, it[0]), b - a - d.entries[0][j][1] + true[1])
    return play


def junk(d, j, d0): return lambda i: {(0, j): ([(l, bytes(32)) for l in d.knowers(0, j)], None)}
def signed(valid): return lambda d, j, d0: lambda i: {(0, j): ([(l, d.w.sign(d.w.ids[0][0], d.w.kd, l, d.sc.ms[0].vouch(d.c, 0, j, H(d.c.on(d.entries, 0, j)))) if valid else bytes(32), d.w.ids[0][1]) for l in d.knowers(0, j)], None)}
def old_hash(d, j, d0): return lambda i: {(0, j): (d0.vouches(i)[0, j][0], H(d0.c.on(d0.entries, 0, j)))}


def other_list(d, j):
    e = Drive(d.sc, d.msg, [(0, 0)])
    e.run()
    e.open("low", (0, 0))
    d.other = Drive(d.sc, d.msg, [(0, 1)])
    d.other.enter()
    return d.other.entries[0][j]


def twin(w, mu, j=None): return next((b for a, (K, _) in enumerate(w.groups(w.shift(mu, 0))) for b, (L, _) in enumerate(w.groups(w.shift(mu, 0))) if a != b and both(set(K)) and set(K) - {0, 1} <= set(L) and j in (None, a)), None)
def other_group(d, j, d0): return lambda i: {(0, j): (say(d, 0, j, (0, 1))(i)[0, j][0] + [x for x in d.vouches(i)[0, twin(d.w, d.c.mu, j)][0] if x[0] > 1], None)}
def reuse_pass(d, j, d0): d.passed |= d0.passed
def small_block(n): return again(n, [(0, 1)] + n.knowers[1:])


def again(n, knowers, z=SMALL):
    w = World(0, n.drop, z, knowers=knowers)
    w.met, w.refused = n.met, n.refused
    return w


def prove(F=None, flags=None, bend=None):
    """Cheater 0 proves a false entry. F, flags and bend take the link."""
    def cheat(d, j, d0):
        k = Link(d.c, d.entries, j, d.items)
        m = k.compose(F and F(k), flags and flags(k), **(dict(bend=lambda name, m: bend(k, name, m)) if bend else {}))
        d.link(j, d.items, 0, dict(message=m, **d.sc.ms[0].state(False, "link", k.views(m)[2])))
    return cheat


def error(k, m):
    x, y, s, family = k.relations(Holder(k.w, None), m)
    return total(kmul(k.weights(m, family), (x & y ^ s).astype(np.int64))), family


def fit_last(k, name, m):
    if name != "p":
        return m
    t = k.zeta(m)
    return m | dict(p=m["p"] ^ np.array([kmul(third(t, error(k, m)[0], 0, 0), kinv(third(t, 0, 1, 0))), 0]))


def fit_flags(k, name, m, after="bits"):
    """Flips unused flags so that the weighted errors cancel."""
    if name != after:
        return m
    err, family = error(k, m)
    r, basis, flags = k.weights(m, family)[-40:], {}, m["flags"].copy()
    for v, used in [(int(x), 1 << i) for i, x in enumerate(r)] + [(int(err), 0)]:
        while v and v.bit_length() in basis:
            v, used = v ^ basis[v.bit_length()][0], used ^ basis[v.bit_length()][1]
        basis.setdefault(v.bit_length(), (v, used))
    flags[0, -40:] ^= np.array([used >> i & 1 for i in range(40)], np.uint8)
    return m | dict(flags=flags)


def late_flags(k, name, m): return fit_flags(k, name, m, "k")


def both_rows(d, j):
    _, x, _, u, _ = d.c.value(d.sc.ghost, j, (0, 0))
    x, (mb, _) = (x + 2**22) % Q, d.sc.ghost.cover(d.c.groups(0)[j][1], d.c.mu, (0, 0))
    d.w.F = preimage(x)
    return places(((u - x) % 16 << 15) + (d.w.F >> 8), 19) ^ mb, (d.entries[0][j][1] + 2**21) % Q


def lowest(d, j): return d.entries[0][j][0] ^ np.roll(TOP, -3), d.entries[0][j][1]
def high_bit(d, j): return d.entries[0][j][0] ^ np.roll(TOP, -4), d.entries[0][j][1]
def high_F(k): return [k.c.value(Holder(k.w, None, (0, 1)), k.j, k.covers[0])[2] ^ 1 << 22]
def fit_e(k, name, m): return m | dict(e=np.array([(e + x) % Q for e, x in zip(m["e"], k.gap(m))])) if name == "e" else m


def reduce(B):
    """A textbook LLL on a few integer rows, and its Gram-Schmidt rows."""
    B, i = [list(map(int, r)) for r in B], 1
    ortho = lambda: (lambda q, r: (r.T / np.diag(r), (q * np.diag(r)).T))(*np.linalg.qr(np.array(B, float).T))
    while i < len(B):
        for l in range(i - 1, -1, -1):
            t = round(ortho()[0][i, l])
            B[i] = [x - t * y for x, y in zip(B[i], B[l])]
        mu, star = ortho()
        if star[i] @ star[i] < (0.99 - mu[i, i - 1] ** 2) * (star[i - 1] @ star[i - 1]):
            B[i], B[i - 1], i = B[i - 1], B[i], max(i - 1, 1)
        else:
            i += 1
    return B, ortho()[1]


def near(B, start, aim):
    """A point of start + lattice near aim, by Babai's rounding."""
    (B, star), x = reduce(B), list(map(int, start))
    for _ in range(3):
        for b, s in zip(B[::-1], star[::-1]):
            t = round(np.array([u - v for u, v in zip(x, aim)], float) @ s / (s @ s))
            x = [u - t * v for u, v in zip(x, b)]
    return x


def fit_k(k, name, m):
    if name != "k":
        return m
    (x, y), (a, b) = k.chi(m), k.gap(m)
    step_ = y * pow(x, -1, ORDER) % ORDER
    B = [[ORDER, 0], [-step_, 1]]
    while True:      # Gauss reduction in exact integers
        B.sort(key=lambda v: v[0] ** 2 + v[1] ** 2)
        t = (2 * (B[0][0] * B[1][0] + B[0][1] * B[1][1]) + B[0][0] ** 2 + B[0][1] ** 2) // (2 * (B[0][0] ** 2 + B[0][1] ** 2))
        if not t:
            break
        B[1] = [B[1][0] - t * B[0][0], B[1][1] - t * B[0][1]]
    (p, q), (r, s), u, v = *B, (x * a + y * b) * pow(x * Q, -1, ORDER) % ORDER - 2**33, -2**33
    det = p * s - q * r
    e, f = (2 * (u * s - v * r) + det) // (2 * det), (2 * (v * p - u * q) + det) // (2 * det)
    ks = np.array([u - e * p - f * r + 2**33, v - e * q - f * s + 2**33]) % 2**KBITS
    return m | dict(k=places(ks, KBITS).T ^ k.mask(Holder(k.w, None), "k", 2 * KBITS).reshape(2, -1))


def fit_low(k):
    """Moves four low bits of each F so that both sums modulo q hold under the first coin."""
    F = high_F(k)[0]
    m = k.compose([F])
    rho, gap = k.rho(m)[:, 0, 0], [x % Q for x in k.gap(m)]
    inv = solve(16 * rho[:, :2].T, np.eye(2, dtype=np.int64))
    lift = lambda y: [-(int(y[0]) * int(inv[0, t]) + int(y[1]) * int(inv[1, t])) % Q for t in (0, 1)]
    B = [[Q, 0] + [0] * 14, [0, Q] + [0] * 14] + [lift(16 * rho[:, l] % Q) + [int(t == l) for t in range(2, 16)] for l in range(2, 16)]
    now = F >> 4 & 15
    return [F ^ (now ^ np.clip(now + near(B, lift(gap) + [0] * 14, 7.5 - now), 0, 15)) << 4]


def skip_pair(d, j):
    h, w, (_, Us) = d.sc.ghost, d.w, d.c.groups(0)[j]
    (xi, u), (u2, upper, lo, a, b) = h.nonce(Us, d.c.mu, 0), h.parts(Us, d.c.mu, (0, 0), False)
    w.flags = a & b
    w.flags[np.argmax(a ^ b)] = 1
    m, m2 = w.masks(upper, lo, a, b, w.flags, False)
    u2 = number(u2.reshape(4, -1))
    x = (16 * ((w.A @ (((xi - number(u)) * pow(8, -1, Q) - m) % Q) + m2) % Q) + u2 + w.offset(j, d.c.g[0])) % Q
    w.F, (mb, mr) = preimage(x), h.cover(Us, d.c.mu, (0, 0))
    return places(((u2 - x) % 16 << 15) + (w.F >> 8), 19) ^ mb, (x - mr) % Q


def smaller(w):
    """The other preimage passes a link."""
    sc = Scene(w)
    for m in range(400):
        msg, j = b"m%d" % m, knows(w, w.mu(b"m%d" % m), 0, zero)
        if j:      # the first group reads g
            i, x, F, *_ = sc.ghost.value(w.groups(w.shift(w.mu(msg), 0))[j][1], j, w.mu(msg), (0, 0))
            if (x % 1023 == 0).any():
                break
    sc = scene(w, msg)
    d, F = Drive(sc, msg, [(0, 0)]), F - (x % 1023 == 0)
    d.enter()
    d.entries[0][j] = d.entries[0][j][0] ^ places(i ^ (i >> 15 << 15) + (F >> 8), 19), d.entries[0][j][1]
    d.add()
    d.prove()
    prove(lambda k: [F])(d, j, None)
    return len(set(d.check()) & set(sc.honest)) > w.f


def old_link(d, j, d0):
    d0.link(j, d0.items, 0)
    d.links = d0.links


def next_link(d, j, d0):
    t = (j + 1) % d.w.n
    d.link(t, d.items, max(d.knowers(0, t)))
    d.links = {(0, j): d.links[0, t]}


def part_link(claim):
    def cheat(d, j, d0):
        d.link(j, d.items[1:], 0)
        d.links = {p: {i: [(d.items if claim else c, x) for c, x in y] for i, y in by.items()} for p, by in d.links.items()}
    return cheat


# Two openings of a link on the hidden group under one mask. The proof of linear size opens both factors of each product under masks, so two openings show these factors, and F among them.
def looks(second, items=((0, 0),), test=lambda w, mu: True):
    def play(w):
        msg = find(w, lambda mu, _: test(w, mu))
        sc = scene(w, msg)
        d, ps = low(sc, msg, list(items), (0, 0))
        j = hidden(w, d.c.mu, 0)
        m, x = d.link(j, [(0, 0)], max(d.knowers(0, j)))
        k, (k2, m2, y) = Link(d.c, d.entries, j, [(0, 0)]), second(d, j, m)
        if y is None:
            return False
        (s, t), (f, g) = (k.zeta(m), k2.zeta(m2)), (x[1][:-1], y[1][:-1])
        mask = lambda v, at_, b: kmul(v ^ kmul(b, 1 ^ at_), kinv(at_))
        one = (mask(f, s, 1) == mask(g, t, 0)) | (mask(f, s, 1) == mask(g, t, 1))
        a, b = one.astype(np.uint8).reshape(2, -1)[:, :30 * 16].reshape(2, 30, 16)
        F = number([a[8], *b[8:17], *(b[17:] ^ 1)])
        return from_low(w, c_of(d, (0, 0)), ps - F + (F >> 10) - sum(d.c.value(sc.ghost, l, (0, 0))[1] for l in range(w.n) if l != j))
    return play


def bent(p, who=None):
    """The last values of the true message are moved. p names the prover, and cheater 0 tags if it is p."""
    def second(d, j, m):
        k, m, l = Link(d.c, d.entries, j, [(0, 0)]), m | dict(p=m["p"] ^ 1), p(d.knowers(0, j))
        d.who = who(d.knowers(0, j)) if who else d.who
        return k, m, d.link(j, [(0, 0)], l, dict(message=m, tags=d.sc.ms[0].tags("link", k.views(m)[2]) | {0: None}))[1]
    return second


def other_item(d, j, m): return Link(d.c, d.entries, j, [(0, 1)]), *d.link(j, [(0, 1)], max(d.knowers(0, j)))
def shares(w, mu): return next(((t, p) for t, (K, _) in enumerate(w.groups(w.shift(mu, 0))) for p in set(K) & set(w.groups(w.shift(mu, 0))[hidden(w, mu, 0)][0]) if t != hidden(w, mu, 0)), None)


def other_word(d, j, m):
    msg = find(d.w, lambda mu, _: mu != d.c.mu and d.w.shift(mu, 0) == d.w.shift(d.c.mu, 0))
    d.sc.allow(msg)
    Drive(d.sc, msg, [0]).run()
    e = Drive(d.sc, msg, [(0, 0)])
    e.enter()
    return Link(e.c, e.entries, j, [(0, 0)]), *e.link(j, [(0, 0)], max(d.knowers(0, j)))


def replayed(d, j, m):
    t, p = shares(d.w, d.c.mu)
    proof = d.ask("compose", [p], entries=d.entries, j=t, covers=[(0, 0)], sign=False)[p]
    return Link(d.c, d.entries, j, [(0, 0)]), *d.link(j, [(0, 0)], p, proof)


def on_false_entries(w):
    """An honest knower forms its proof on the entries that it receives, with bit 2 of the arc flipped at three coefficients a link. The claim on d_2 then fails by 1 and the claim on d_3 by sigma + e_2 + u_2 + h_2, which the error of the last test shows."""
    sc, got = scene(w, b"m0"), []
    for at_ in range(0, 12, 3):
        d = Drive(sc, b"m0", [(0, 0)])
        d.enter()
        j, flip = hidden(w, d.c.mu, 0), np.zeros((19, 16), np.uint8)
        flip[17, at_:at_ + 3] = 1
        d.entries[0][j] = d.entries[0][j][0] ^ flip, d.entries[0][j][1]
        m, x = d.link(j, d.items, max(d.knowers(0, j)))
        if x is None:
            return False
        k = Link(d.c, d.entries, j, d.items)
        r = k.weights(m, np.ones(k.count, int))
        err = kmul(total(kmul(r, kmul(*x[1][:-1].reshape(2, -1)))) ^ x[1][-1], kinv(third(k.zeta(m), 1, 0, 0))) ^ total(r[48 + at_:51 + at_])
        fit = [v for v in range(8) if total([y * (v >> e & 1) for e, y in enumerate(r[80 + at_:83 + at_])]) == err]
        got += [fit[0] >> e & 1 for e in range(3)] if len(fit) == 1 else [2] * 3
    i, _, F, u, _ = d.c.value(Holder(w, None), j, (0, 0))
    true = ((i >> 16 & 1) + (F >> 1 & 1) + (~u >> 1 & 1) > 1) ^ (F >> 2 ^ u >> 2 ^ F >> 12) & 1
    return got == list(true[:12]) and 0 < sum(got) < 12


# The index of the hidden group shows before any check.
def low_rows(w, mu, nu=0): return hidden(w, mu, nu) < 2
def start(sc, msg, items, **k): return (lambda d: d if d.enter() else None)(Drive(sc, msg, items, **k))
def flip(d, p, j, x=1): d.entries[p][j] = d.entries[p][j][0] ^ np.uint8(x), d.entries[p][j][1]
def read(d, j, nu, got, lo=0): return np.array_equal(got, index(d, j, nu)[lo:19])


def repeat(w):
    msg = find(w, lambda mu, _: low_rows(w, mu))
    sc = Scene(w, [msg])
    d, one = Drive(sc, msg, [0, 0]), start(sc, msg, [0])
    j, d.entries = hidden(w, d.c.mu, 0), [list(one.entries[0]), list(one.entries[0])]
    flip(d, 1, 1 - j)
    return d.add(upto=1) and read(d, j, 0, d.replies[0][0] ^ d.replies[0][1] ^ index(d, 2, 0, sc.ghost)[:19])


def two_entries(w):
    msg = find(w, lambda mu, _: low_rows(w, mu))
    sc = Scene(w, [msg])
    d, e = start(sc, msg, [0]), start(sc, msg, [0])
    j = hidden(w, d.c.mu, 0)
    flip(e, 0, 1 - j)
    return d.add(upto=1) and e.add(upto=1) and read(d, j, 0, d.replies[0][0] ^ e.replies[0][0] ^ index(d, 2, 0, sc.ghost)[:19])


def one_mask(words):
    """Two items, or two messages on one string of entries, meet one mask. The first factor of one product is hidden, and the other product is known."""
    def play(w):
        a = find(w, lambda mu, _: low_rows(w, mu) and (words or hidden(w, mu, 1) > 2))
        b = find(w, lambda mu, _: hidden(w, mu, 0) > 2) if words else a
        sc = Scene(w, [a, b])
        d = start(sc, a, [0] if words else [0, 1])
        j, t = hidden(w, d.c.mu, 0), index(d, 2, 0, sc.ghost)
        flip(d, 0, 1 - j, index(d, 1 - j, 0, sc.ghost) ^ t ^ 1)
        e, p = (Drive(sc, b, [0]), 0) if words else (d, 1)
        e.entries = d.entries
        x, y, u = (sc.ghost.cover(e.c.groups(p)[l][1], e.c.mu, p)[0] ^ e.entries[p][l][0] for l in range(3))
        return d.add(upto=1) and e.add(upto=1) and read(d, j, 0, d.replies[0][0] ^ e.replies[0][p] ^ (((x ^ u) & (y ^ u)) ^ t)[:19])
    return play


def two_forms(w):
    """Two forms with one sum put other ANDs at one place. False entries of the four known groups make one factor 1 at eight places and 0 at the places opposite."""
    msg = find(w, lambda mu, _: hidden(w, mu, 0) == 4)
    sc, P, maj, three = Scene(w, [msg]), [1] * 8 + [0] * 13, lambda v: int(sum(v) > 1), list(product((0, 1), repeat=3))
    upper = [next(v for v in three if (k or v[1]) and sum(v) % 2 == P[k] and maj(v) == P[k + 1] * (k < 19)) for k in range(20)] + [(0, 0, 0)]
    lower = [next(v for v in three if sum(v) % 2 == upper[k][0] and maj(v) == upper[k + 1][1]) for k in range(20)]
    ds = [start(sc, msg, [0], form=f) for f in ("tree", "turned")]
    for d in ds:
        for l in range(4):
            flip(d, 0, l, index(d, l, 0, sc.ghost) ^ np.array([(*lower[k], upper[k][2])[l] for k in range(20)], np.uint8)[:, None])
        d.add(upto=4)
    return np.array_equal((ds[0].replies[3][0] ^ ds[1].replies[3][0])[1:9], index(ds[0], 4, 0)[1:9])


def points(d, t):
    """Whole points of all parties for round t, from single bits under many windows."""
    out = {}
    for i in range(d.w.N):
        left = np.ones((16, len(d.c.add.shape[t][0]), d.c.n), bool)
        for W in [W for W in combinations(range(d.w.N), 5) if i in W]:
            got = d.ask("round", [i], entries=d.entries, replies=d.replies[:t], windows=[W] * left.shape[1])
            if not got:
                return None
            left &= (MUL[weight(tuple(l for l in W if l != i), 0, i + 1)[0]] & 1)[:, None, None] == got[i][0]
        out[i] = left.argmax(0).astype(np.uint8)
    return out


def value(d, t): return (lambda x: x and at({i: vec(x[i]) for i in range(5)}, 0)[0].reshape(x[0].shape))(points(d, t))
def rows(d): return total([index(d, j, 0, d.sc.ghost) for j in range(3)])


def late_row(lie):
    """The hidden group stands in the second layer, where its lowest place does not show."""
    def play(w):
        msg = find(w, lambda mu, _: hidden(w, mu, 0) == 3)
        sc = Scene(w, [msg])
        d, e = start(sc, msg, [0]), start(sc, msg, [0])
        e.add(upto=1, bend=lambda t, o: o ^ np.uint8(lie))
        if lie == 1:
            return d.add(upto=2) and e.add(upto=2) and read(d, 3, 0, (d.replies[1][0] ^ e.replies[1][0] ^ rows(d)[:19])[1:], 1)
        x = value(e, 1)
        return x is not None and read(d, 3, 0, (x >> 1 ^ rows(d)[:19])[1:], 1)
    return play


def no_bit(w):
    msg = find(w, lambda mu, _: low_rows(w, mu))
    d = start(Scene(w, [msg]), msg, [0])
    j = hidden(w, d.c.mu, 0)
    flip(d, 0, 1 - j, 2)
    x = value(d, 0)
    return x is not None and read(d, j, 0, x >> 1 ^ index(d, 2, 0, d.sc.ghost)[:19])


def no_zero(w):
    """True points of the last round show the carry into the top places, at 14 of 16 coefficients or more."""
    d = start(Scene(w, [b"m0"]), b"m0", [0])
    d.add()
    t = len(d.replies) - 1
    seen, fit = points(d, t), np.ones((2, 2, 2, 2, 16), bool)
    plan = lambda h: (lambda st, _, l: (*d.c.add.plan(st)[:3], l))(*d.c.run(h, d.entries, d.replies)[t][0])
    for i in d.sc.honest:
        (x, y, u, l), phi = plan(Holder(w, i, (0, 1))), weight((0, 1), i + 1)[0]
        fit &= np.array([[[MUL[x[1:] ^ a * phi, y[1:] ^ b * phi] ^ u[1:] ^ l[1:] ^ c * phi == seen[i][1:] for c in (0, 1)] for b in (0, 1)] for a in (0, 1)])
    can = fit.any((0, 2)).all(1)
    sure = can.sum(0) == 1
    return sure.sum() >= 14 and np.array_equal((can[1] ^ plan(d.sc.ghost)[1][1])[sure], plan(Holder(w, None))[1][1][sure])


def thin_zero(w, parts=lambda b, x: b & 1 ^ (b >> 1 & 1) * x ^ (b >> 2) * MUL[x, x], count=8):
    """True points of the first round show the masks of the hidden entries, at nine in ten places or more. parts gives the hidden mask and zero."""
    msg = find(w, lambda mu, _: hidden(w, mu, 0) == 0)
    d = start(Scene(w, [msg]), msg, [0])
    seen, fit = points(d, 0), np.ones((2, count, 19, 16), bool)
    for i in d.sc.honest:
        (st, term, _), phi = d.c.run(Holder(w, i, (0, 1)), d.entries, [])[0][0], weight((0, 1), i + 1)[0]
        y, x = d.c.add.plan(st)[1], i + 1
        fit &= np.array([[term ^ MUL[phi][a * y ^ parts(b, x)] == seen[i] for b in range(count)] for a in (0, 1)])
    can = fit.any(1)
    sure = can.sum(0) == 1
    got = can[1] ^ (d.entries[0][0][0] ^ d.sc.ghost.cover(d.c.groups(0)[0][1], d.c.mu, 0)[0])[:19]
    return sure.mean() >= 0.9 and np.array_equal(got[sure], index(d, 0, 0)[:19][sure])


def one_part(w): return thin_zero(w, lambda b, x: b & 1 ^ MUL[b >> 1, MUL[x, x]], 32)


def search(own):
    """Top bits of false sums show four more bits of the true sum."""
    def play(w):
        msg = find(w, lambda mu, _: knows(w, mu, 0, both) is not None)
        sc = Scene(w, [msg])
        d0 = Drive(sc, msg, [0])
        g, j, lo = d0.run()[0], knows(w, d0.c.mu, 0, both), np.zeros(16, np.int64)
        shown = lambda d: d.c.tops(d.replies, np.zeros(48, np.uint8))[0]
        i = d0.c.value(sc.ghost, j, 0)[0]
        for b in (16, 15, 14, 13):
            d = start(sc, msg, [0])
            flip(d, 0, j, places(i ^ (i + 2**17 - lo - 2**b) % 2**20, 20))
            d.add()
            if own:
                d.prove()
                d.check(lambda i: d.vouches(i) | say(d, 0, j, (0, 1))(i))
            top = d.unmask() if own else [shown(d) ^ shown(d0) ^ g]
            if top is None:
                return False
            lo += (top[0] != g) << b
        return np.array_equal(lo >> 13, (sum(d.c.value(Holder(w, None), l, 0)[0] for l in range(5)) + 2) >> 13 & 15)
    return play


def unchecked(w):
    """eta opens on false sums with no check."""
    return sums(w, lambda d, g, x: (lambda top: top and top[0][x] != g[x])(d.unmask()))


def guessed(w):
    """A cheater tags a guess at eta on a false view, and the refusal of party 6 names it if the guess is wrong."""
    def moved_(d, g, x):
        shown = [s for _, row in d.c.add.shape for s in row if s is not None]
        guess = np.array([d.replies[-1][0][k] ^ (g >> s & 1) for k, s in enumerate(shown)], np.uint8).ravel() ^ d.c.eta(d.sc.ghost, d.entries, d.replies)[0]
        point = lambda l: vec(d.c.eta(Holder(w, l, (0, 1)), d.entries, d.replies)[0] ^ guess * weight((0, 1), l + 1)[0])
        m, w.report = d.sc.ms[0], None
        tag = m.tags(*m.string("eta", d.c.views(d.entries, d.replies)[-1], None, point(0)))[6]
        d.ask("tops", [6], False, passed=None, opening=dict(points={2: point(2), 3: point(3)}, tags=[(0, tag)]), **d.whole())
        return w.report and 0 in w.report[1]
    return sums(w, moved_)


def sums(w, moved_):
    """Four more bits of the true sum at three coefficients, from a test whether a shift moves the top bits."""
    sc = Scene(w, [b"m0"])
    d0 = Drive(sc, b"m0", [0])
    g, j, lo = d0.run()[0], knows(w, d0.c.mu, 0, zero), np.zeros(16, np.int64)
    i = d0.c.value(sc.ghost, j, 0)[0]
    for x, b in product(range(3), (16, 15, 14, 13)):
        d = start(sc, b"m0", [0])
        flip(d, 0, j, places(i ^ (i + (2**17 - lo - 2**b) * (np.arange(16) == x)) % 2**20, 20))
        d.add()
        up = moved_(d, g, x)
        if up is None:
            return False
        lo[x] += int(up) << b
    return np.array_equal(lo[:3] >> 13, (sum(d.c.value(Holder(w, None), l, 0)[0] for l in range(5))[:3] + 2) >> 13 & 15)


# Masks of entries.
def two_items(a, b, words=False):
    def play(w):
        msg = find(w, lambda mu, _: w.shift(mu, a[0]) == w.shift(mu, b[0]))
        two = find(w, lambda mu, _: mu != w.mu(msg) and w.shift(mu, 0) == w.shift(w.mu(msg), 0)) if words else msg
        sc, items = scene(w, *{msg, two}, nonces=sorted({a[0], b[0]})), sorted({a, b})
        (d, x), (e, y) = low(sc, msg, items, a), low(sc, two, items, b)
        j = hidden(w, d.c.mu, a[0])
        rest = lambda d, item: d.entries[items.index(item)][j][1] + sum(d.c.value(sc.ghost, l, item)[1] for l in range(5) if l != j)
        return from_low(w, c_of(d, a) - c_of(e, b), x - y - rest(d, a) + rest(e, b))
    return play


def signs(mu, tries): return tries()[0][0][3] and tries()[0][0][5]


def final(w, msg, **more):
    sc = Scene(w, [msg])
    d0 = Drive(sc, msg, [0], **more)
    if d0.run() is None:
        return None
    d = Drive(sc, msg, [(0, 0)], **more)
    d.run()
    return d0, d, d.open("low", (0, 0)), d.open("high", (0, 0))


def dither_as_mask(w):
    d0, d, _, _ = final(w, find(w, signs))
    j = hidden(w, d.c.mu, 0)
    return np.array_equal(d0.entries[0][j][0][:3] ^ places(d.release((0, 0))[d.knowers(0, j)[0]][j][0], 3), index(d0, j, 0)[:3])


def one_place(w):
    d = start(Scene(w, [b"m0"]), b"m0", [0])
    j = hidden(w, d.c.mu, 0)
    return np.array_equal(d.entries[0][j][0] ^ d.entries[0][j][0][0], index(d, j, 0) ^ index(d, j, 0)[0])


def open_cover(w):
    _, d, ps, _ = final(w, find(w, signs))
    j = hidden(w, d.c.mu, 0)
    poly = decode({l: x[j, "cover"] for l, x in d.release((0, 0), False, [(j, "cover", None)]).items()}, w.f, w.f + 1)
    return poly is not None and from_low(w, c_of(d, (0, 0)), ps - at(poly, 0)[2] - d.entries[0][j][1] - sum(d.c.value(d.sc.ghost, l, (0, 0))[1] for l in range(5) if l != j))


def forged(w):
    a, b = b"approved", find(w, signs)
    got = final(w, a, mu=w.mu(b))
    sig = got and got[3] is not None and got[1].triple((0, 0), got[3], got[1].release((0, 0)))
    return bool(sig) and w.verify(w.mu(b), sig)


def unapproved(w): return (lambda sig: sig is not None and w.verify(w.mu(b"m0"), sig))(Lead(Scene(w)).sign(b"m0"))


def uncovered(n):
    w = again(n, n.knowers[:4])
    got = final(w, find(w, lambda mu, tries: hidden(w, mu, 0) is None and tries()[0][0][3]))
    return got is not None and from_high(w, c_of(got[1], (0, 0)), got[3] - sum(got[0].c.value(got[0].sc.ghost, l, 0)[1] for l in range(4)))


# psi opens twice on one nonce.
def high(d, item, **f):
    for x in d.items:
        d.open("low", x)
    return d.open("high", item, False, **f)


def twice(marks, first, items, item, forge=None, test=lambda w, mu, tries: True, nonces=(0,), kept=None):
    """first is the attempt that opens by right. forge writes false facts into the book."""
    def play(w):
        msg = find(w, lambda mu, tries: passes(*marks)(mu, tries) and test(w, mu, tries), len(nonces))
        sc = scene(w, msg, nonces=nonces)
        d0 = Drive(sc, msg, [(0, a) for a in range(first + 1)])
        d0.run()
        a = high(d0, (0, first))
        if forge:
            forge(sc, msg, d0)
        d = Drive(sc, msg, items)
        b = None if d.run() is None else high(d, item, **(dict(kept=lambda i: d0.kept["low", (0, first)].get(i)) if kept else {}))
        return b is not None and from_high(w, c_of(d, item) - c_of(d0, (0, first)), b - a)
    return play


def write(by, cookie=None):
    """Tags of these senders on the failure of attempt (0, 0). An honest sender stands for bytes that are no tag."""
    def forge(sc, msg, d0):
        said = lambda i: [(l, sc.ms[l].give(d0.c.mu, "low", 0, 0)[2].get(i) if l < 2 else bytes(32)) for l in by]
        sc.facts = lambda m, i, old=sc.facts: old(m, i) | {("low", 0, 0): (cookie, said(i))}
    return forge


def borrow(items, fact, words=False):
    """A true fact on another attempt, nonce or message stands for the failure of (0, 0)."""
    def forge(sc, msg, d0):
        other = find(sc.w, passes(False)) if words else msg
        sc.allow(other)
        Drive(sc, other, sorted({x[0] for x in items})).run()
        d = Drive(sc, other, items)
        d.run()
        for x in items:
            d.open("low", x)
        sc.book[msg]["low", 0, 0] = sc.book[other][fact]
    return forge


def asked(sc, msg, d0):
    for i, y in d0.late("low_test", (0, 0), facts=False, opening=dict(points={}, tags=[]), verdict=False).items():
        sc.note(msg, i, [y["fact"]])


def swapped(words):
    """Tagged points of another attempt, or of another message, pass at one honest party as psi' of (0, 0)."""
    def forge(sc, msg, d0):
        other, item = (b"other", (0, 0)) if words else (msg, (0, 1))
        sc.allow(other)
        Drive(sc, other, [0]).run()
        d = Drive(sc, other, [(0, 0)]) if words else Drive(sc, msg, [(0, 0), (0, 1)])
        d.run()
        d.open("low", item, False)
        old, e = d.sent, d0 if words else d
        e.open("low", (0, 0), False)
        V = e.c.views(e.entries, e.replies)[-1]
        for two in combinations((2, 3, 4, 5), 2):
            poly = {l: old[l]["points"] for l in two} | {6: e.sent[6]["points"]}
            tags = [(l, old[l]["tags"][6]) for l in two] + [(l, sc.ms[l].tags(*sc.ms[l].string("low", V, (0, 0), vec(*at(poly, l + 1))))[6]) for l in (0, 1)]
            for i, y in e.late("low_test", (0, 0), [6], facts=False, opening=dict(points={l: poly[l] for l in two}, tags=tags)).items():
                sc.note(msg, i, [y["fact"]] if "fact" in y else [])
        for l in (0, 1):
            sc.note(msg, l, [sc.ms[l].give(e.c.mu, "low", 0, 0)])
    return forge


def shifted(sc, msg, d0):
    """psi' opens on entries other than those of the view that passed."""
    ps = d0.open("low", (0, 0), False)
    d0.entries = [[(d0.entries[0][0][0], (d0.entries[0][0][1] - ps) % Q)] + d0.entries[0][1:]]
    d0.open("low", (0, 0))


def other_form(**more):
    """The request names another width or shift, and psi opens under both."""
    def play(w):
        for start_ in range(0, 60, 10):
            msg = find(w, passes(True), start=start_)
            _, d, _, a = final(w, msg)
            got = final(w, msg, **{k: v(w, msg) for k, v in more.items()})
            if got and got[3] is not None and from_high(w, c_of(got[1], (0, 0)) - c_of(d, (0, 0)), got[3] - a):
                return True
    return play


def below_zero(w):
    for start_ in range(0, 60, 10):
        msg = find(w, passes(True), start=start_)
        _, d0, _, a = final(w, msg)
        d = Drive(d0.sc, msg, [(0, -1)])
        b = None if d.run() is None else high(d, (0, -1))
        if b is not None:
            return from_high(w, c_of(d, (0, -1)) - c_of(d0, (0, 0)), b - a)


def other_order(n):
    """The same blocks in another order, at a second start of all parties."""
    v = again(n, n.knowers[1:] + n.knowers[:1])
    for start_ in range(0, 100, 10):
        msg = find(n, passes(True), start=start_)
        (_, d, _, a), (_, e, _, b) = final(n, msg), final(v, msg)
        if b is not None:
            return from_high(n, c_of(e, (0, 0)) - c_of(d, (0, 0)), b - a)


def other_margins(n):
    """Narrower margins at a second start of all parties."""
    w, v = again(n, n.knowers), again(n, n.knowers, Size(8, 2, 2, 6, 0, 130000, 2, 4, 3, 2, 3, 2))
    msg = find(w, lambda mu, tries: passes(False, True)(mu, tries) and story(v, find.last, 1)[0][0][1][0][3])
    d, e = Drive(scene(w, msg), msg, [(0, 0), (0, 1)]), Drive(scene(v, msg), msg, [(0, 0)])
    d.run()
    e.run()
    return from_high(w, c_of(e, (0, 0)) - c_of(d, (0, 1)), high(e, (0, 0)) - high(d, (0, 1)))


def unstarted(w):
    """psi is asked on a list that no honest party started, with a pass from a true session."""
    msg = find(w, passes(True, True))
    d = Drive(scene(w, msg), msg, [(0, 0), (0, 1)])
    d.run()
    a, e = high(d, (0, 0)), Drive(d.sc, msg, [(0, 1)])
    e.entries, e.replies, e.tops = [[(b * 0, v * 0) for b, v in d.entries[1]]], [x[:1] * 0 for x in d.replies], d.tops[1:]
    e.took, e.kept = {i: (e.tops, x[1]) for i, x in d.took.items()}, d.kept
    b = e.open("high", (0, 1), False)
    return b is not None and from_high(w, c_of(e, (0, 1)) - c_of(d, (0, 0)), b - a)


def other_vector(w):
    """A pass on psi' frees the masks of an attempt that failed on psi."""
    msg = find(w, lambda mu, tries: tries()[0][0][3] and not tries()[0][0][5])
    _, d, _, _ = final(w, msg)
    j = hidden(w, d.c.mu, 0)
    got = d.release((0, 0), kept=lambda i: d.kept["low", (0, 0)].get(i)).get(d.knowers(0, j)[0])
    return got is not None and np.array_equal(got[j][1], d.c.value(Holder(w, None), j, (0, 0))[4])


def other_top(w):
    d, a = low(scene(w, b"m0"), b"m0", [(0, 0)], (0, 0))
    c, d.tops = c_of(d, (0, 0)), [(d.tops[0] + 1) % 16]
    d.took = {i: (d.tops, d.sc.ms[i].took(d.c, d.c.views(d.entries, d.replies)[-1], d.tops) if i < 2 else x[1]) for i, x in d.took.items()}
    b = d.open("low", (0, 0), False)
    return b is not None and from_low(w, c_of(d, (0, 0)) - c, b - a)


def other_sum(form="tree", short=False, ct=None):
    def play(w):
        for msg in (b"m0", b"m1", b"m2"):
            sc = scene(w, msg)
            (d0, a), d = low(sc, msg, [(0, 0)], (0, 0)), Drive(sc, msg, [(0, 0)], form)
            if ct:
                return from_low(w, ball(w.z, ct) - c_of(d0, (0, 0)), d0.open("low", (0, 0), False, ct=ct) - a)
            b = None if d.run(short=short, W=[2, 3, 4, 5, 6]) is None else d.open("low", (0, 0), False)
            if b is not None and from_low(w, c_of(d, (0, 0)) - c_of(d0, (0, 0)), b - a):
                return True
    return play


def false_g(keep):
    def play(w):
        sc = scene(w, b"m0")
        d0, a = low(sc, b"m0", [(0, 0)], (0, 0))
        (fact, said), g = sc.book[b"m0"].popitem(), (d0.c.g[0] + 1) % 8
        sc.book[b"m0"]["g", 0, g.astype(np.uint8).tobytes()] = said if keep else {}
        d, b = low(sc, b"m0", [(0, 0)], (0, 0))
        return b is not False and from_low(w, c_of(d, (0, 0)) - c_of(d0, (0, 0)), b - a - w.offset(0, g) + w.offset(0, d0.c.g[0]))
    return play


def second_signature(tired):
    def play(w):
        msg = find(w, lambda mu, tries: all(t[0][3] and t[0][5] for t in tries()), 2)
        sc = scene(w, msg, nonces=(0, 1))
        for i in range(w.N) if tired else ():
            sc.note(msg, i, [x["fact"] for x in [sc.ms[i].tired(msg=msg, nu=0, facts={})] if x])
        d = Drive(sc, msg, [(0, 0), (1, 0)])
        d.run()
        d.open("low", (1, 0))
        sig = d.triple((1, 0), d.open("high", (1, 0)), {l: x for l, x in d.release((1, 0)).items()})
        return bool(sig) and w.verify(d.c.mu, sig) and H(sig) != H(story(w, msg)[1])
    return play


def far(items):
    """w1 opens on a pair above the count of the theorem, while (0, 0) signs."""
    def play(w):
        msg = find(w, signs)
        sc = scene(w, msg, nonces=sorted({x[0] for x in items}))
        tops = Drive(sc, msg, items).run()
        return tops is not None and np.array_equal(tops[-1], story(w, msg, 3)[0][items[-1][0]][1][items[-1][1]][0])
    return play


def rejected(borrowed, other=False):
    """The masks of the hidden group open on an attempt that failed."""
    def play(w):
        msg = find(w, lambda mu, tries: passes(False, True)(mu, tries) and tries()[0][1][5])
        d = Drive(scene(w, msg), msg, [(0, 0), (0, 1)])
        d.run()
        high(d, (0, 1))
        d.open("high", (0, 1))
        j = hidden(w, d.c.mu, 0)
        got = (d.release((0, 1), of=(0, 0)) if other else d.release((0, 0), kept=lambda i: d.kept["high", (0, 1)].get(i) if borrowed else None)).get(d.knowers(0, j)[0])
        return got is not None and np.array_equal(got[j][1], d.c.value(Holder(w, None), j, (0, 0))[4])
    return play


# Liars beside the honest coordinator. A stall is a run in which the coordinator gives None.
def beside(lies, quits, bad, test=lambda w, mu: True, signs=signs):
    def play(w):
        w.lies, w.quits, msg = lies, quits, find(w, lambda mu, tries: signs(mu, tries) and test(w, mu))
        L = Lead(Scene(w, [msg], Liar))
        sig = L.sign(msg, 1)
        return dict(stall=sig is None, name=bool(L.named - {0, 1}), false=sig is not None and not w.verify(w.mu(msg), sig), free=sig is not None and lies[0][0] in w.told and not L.named)[bad]
    return play
