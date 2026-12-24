"""Gyre through a coordinator: with T + f + 1 members in a batch, a second view gives the key.

Run: python3 adaptive-gyre-split-view.py
Real: an ML-DSA-65 key, Shamir shares of degree f mod q, the circuit of specs/gyre.md (A.3 and A.5 to A.7) on each
member's own shares, the test on the list (B.2), groups, parts, pads and views (B.3, B.10), echoes on tags (B.4) and
robust openings (B.6). SHAKE256 stands for each hash.
Ideal: a dealer gives the shares of the key and of the tape and the keys of each pair, in place of key generation and
B.2. The check of B.4 is one call after the echo. It locks a view only if each value opened in that view is true.
The move: the coordinator and f corrupt members run a first view on true sums. A second set of honest members gets
false squares, for the bits of R or for the high bits of xi, and opens D' beside D = x - R. The difference gives R or
these bits. The first view locks and runs an approved message, and psi' or psi of its first attempt gives the key. A
batch of 16 attempts also signs. The attacker reads all messages and the state of the corrupt members. The judge
compares its s1 with the true one and has the stock verifier test a signature on a message that nobody approved.
"""
from _gyre_model import *

HALF, Y0, V0, M = (Q + 1) // 2, 523776, 261880, K * N
TAPE = [80453, 5635, 5635, 2830, 5660, 24 * M]
cat = lambda *v: np.concatenate([np.reshape(x, -1) for x in v]) % Q
number = lambda bits: (bits << np.arange(bits.shape[-1])).sum(-1) % Q
H = lambda *parts: shake256(b"".join(len(p).to_bytes(8, "little") + p for p in parts), 32)
raw = lambda v: np.asarray(v, dtype=np.int64).tobytes()
MEMO = {}
TRIED = np.random.default_rng(0).integers(1, HALF - 1, 1 << 21)
PLUS, MINUS = inverse(1 + 2 * TRIED), inverse((1 - 2 * TRIED) % Q)


def public(rule, g):
    """A function of opened values alone, computed once for all members that hold these values."""
    name = rule.__name__, H(raw(g))
    if name not in MEMO:
        MEMO[name] = rule(g)
    return MEMO[name]


def stream(key, n):
    b = np.frombuffer(shake256(key, 3 * (n + n // 200 + 24)), dtype=np.uint8).astype(np.int64)
    v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
    return v[v < Q][:n]


# Part A, on the shares of one member. A round yields gates (x, y, l) and takes the opened values x y - l.
def roots(g):
    keep = np.flatnonzero(g)[:80450]
    s = root(g[keep])
    assert len(keep) == 80450 and (s * s % Q == g[keep]).all(), "void"
    return keep, s, inverse(2 * s)


def cubes(g):
    keep = np.flatnonzero(g)[:5632]
    s = power(g[keep], 1862315)
    assert len(keep) == 5632 and (s * s % Q * s % Q == g[keep]).all(), "void"
    return keep, inverse(s * 1898495 % Q), inverse(s * s % Q * 1898495 % Q)


def slots(g):
    keep = np.flatnonzero(power(g, (Q - 1) // 2) == Q - 1)[:2816]
    assert len(keep) == 2816, "void"
    return keep


def prepare(tape, A):
    """A.5 and A.6."""
    a, tr, tm, scale, pm, gm = np.split(tape.astype(np.int64), np.cumsum(TAPE)[:-1])
    g = yield cat(a, tr), cat(a, tr), cat(0 * a, tm)
    keep, _, w = public(roots, g[:len(a)])
    bit, square = (HALF + a[keep] * w) % Q, (g[len(a):] + tm) % Q
    slot = bit[:65090].reshape(-1, 23)
    S = slot[:, 13:].sum(1)
    factors = np.stack([296 + S, 941781 + S + 13 - slot[:, :13].sum(1)], 1)
    g = yield cat(np.repeat(scale, 2), tr), cat(factors, square), cat(pm, 0 * tr)
    product, (keep, w1, w2) = (g[:len(pm)] + pm) % Q, public(cubes, g[len(pm):])
    trit = (tr[keep] * w1 - square[keep] * w2) % Q
    small = 3 * trit[0::2] + trit[1::2]
    keep = public(slots, (yield product[0::2], product[1::2], 0 * scale))
    xi, b, u = slot[keep[:1280]], slot[keep[1280:]].T, bit[74306:].reshape(-1, 4).T
    m = (small[:1280] + 9 * number(bit[65090:72770].reshape(-1, 6)) - 284) % Q
    y = (number(xi[:, 3:]) - Y0 - m) % Q
    x = (16 * (apply(A, y.reshape(L, N)).reshape(-1) + small[1280:] + 9 * bit[72770:74306] - 5 + V0) + number(u.T)) % Q
    masks = iter(gm.reshape(24, M))

    def times(pairs, plain=()):
        l = [next(masks) for _ in pairs]
        g = yield (cat(*[p for p, _ in pairs], *[0 * v for v in plain]), cat(*[p for _, p in pairs], *[0 * v for v in plain]),
                   cat(*l, *[-v for v in plain]))
        g = list(g.reshape(-1, M))
        return [(v + w) % Q for v, w in zip(g, l)] + g[len(l):]

    *p, D = yield from times([(u[i], b[i]) for i in (1, 2, 3)] + [(b[2 * j + 10], b[2 * j + 9]) for j in range(7)], [x - number(b.T)])
    theta, eq, gt = (Q - D) >> 8, [], []
    for j in range(7):
        hi, lo, both, t = b[2 * j + 10], b[2 * j + 9], p[3 + j], theta >> (2 * j + 1) & 3
        pick = [1 - hi - lo + both, lo - both, hi - both, both]
        eq.append(np.choose(t, pick))
        gt.append(sum(np.where(t < k, pick[k], 0) for k in (1, 2, 3)))
    same, gap = [None] + [1 - u[i] - b[i] + 2 * p[i - 1] for i in (1, 2, 3)], b[:4] - u
    low = np.where(theta % 2 == 0, 1, b[8])
    e0, e43, q43, e65, q65, s1 = yield from times([(eq[0], low), (eq[4], gt[3]), (eq[4], eq[3]), (eq[6], gt[5]), (eq[6], eq[5]), (same[1], gap[0])])
    wr, sg = gt[0] + e0, gap[1] + s1
    for j in (1, 2):
        e, s = yield from times([(eq[j], wr), (same[j + 1], sg)])
        wr, sg = gt[j] + e, gap[j + 1] + s
    e, sg2 = yield from times([(q43, wr), (sg, sg)])
    e, = yield from times([(q65, gt[4] + e43 + e)])
    wrap = gt[6] + e65 + e
    e, = yield from times([(1 - sg2, 1 - wrap)])
    return number(xi), m, x, (number(u.T) - number(b[:4].T) + wrap + 8 * (sg2 + sg) + 16 * e) % Q, D


def digits(v, base, count, n):
    return (v[:, None] // base ** np.arange(count) % base).reshape(-1)[:n]


def finishing(state, s1, key, mu):
    """A.7. It yields vectors to open, and returns the share of step 4 if the public test passes."""
    xi, m, x, E, D = state
    E = 1 + digits((yield np.append(E - 1, [0] * 4).reshape(-1, 5) @ 16 ** np.arange(5) % Q), 16, 5, M)
    w1 = (E - D) % 16
    c = challenge(mu, w1)[1]
    psi = yield cat(xi + 8 * mul(c, s1).reshape(-1), x - 16 * mul(c, key.t - apply(key.A, s1)).reshape(-1))
    v, e = (psi[1280:] + w1) // 16 - V0, centre(mul(c, key.t0)).reshape(-1)
    hints = ((v + 9 + e > GAMMA2) | (v - 8 + e <= -GAMMA2)).sum()
    if 8 * BETA <= psi[:1280].min() and psi[:1280].max() < Q - 8 * BETA and -261683 <= v.min() and v.max() <= 261682 and hints <= OMEGA:
        return (m + 288).reshape(-1, 2) @ np.array([1, 1024]) % Q


# Part B. A corrupt member runs the same code, and may key each pad by the view of the peer.
class Member:
    def __init__(self, i, T, f, key, s1, tapes, drew, got, drop, approved):
        self.i, self.T, self.f, self.key, self.s1, self.tapes = i, T, f, key, s1, tapes
        self.drew, self.got, self.drop, self.approved = drew, got, drop, approved
        self.locked, self.closed, self.claims, self.ready, self.round, self.share = False, False, [], [], 1, None

    def join(self, members):
        if self.i not in members or members != sorted(set(members)) or len(members) < self.T:
            return False
        if len(members) > self.T + self.f and "cap" not in self.drop:
            return False
        self.members, self.V = members, H(raw(members), raw(self.key.A), raw(self.key.t))
        self.runs = [prepare(tape, self.key.A) for tape in self.tapes]
        self.gates = [next(run) for run in self.runs]
        return True

    def parts(self, active, views=None):
        out, i, m = {}, self.i, len(self.members)
        if self.ready or active != sorted(set(active) & set(self.members)) or len(active) < 2 * self.f + 1:
            return out
        x, y, l = (np.concatenate(v) for v in zip(*self.gates))
        value = (x * y - l) % Q
        for block in range(m):
            group = sorted(active[(block + k) % len(active)] for k in range(2 * self.f + 1))
            if i in group:
                v = value[block * len(x) // m:(block + 1) * len(x) // m] * lagrange(group, 0)[group.index(i)] % Q
                for j in set(group) - {i}:
                    pair = bytes(p ^ r for p, r in zip(H(self.drew[j], raw([i, j])), H(self.got[j], raw([j, i]))))
                    view = raw(self.round) if "view" in self.drop else views[j] if views else self.V
                    v = v + (1 if i < j else -1) * stream(H(pair, view, raw(group), raw(block)), len(v))
                out[block] = v % Q
        return out

    def sums(self, g):
        cuts = np.cumsum([len(x) for x, _, _ in self.gates])
        assert len(g) == cuts[-1] and not self.ready
        self.V, self.round, gates = H(self.V, raw(g)), self.round + 1, []
        for run, (x, y, l), v in zip(self.runs, self.gates, np.split(g, cuts[:-1])):
            self.claims.append(np.array([x, y, (v + l) % Q], dtype=np.int32))
            try:
                gates.append(run.send(v))
            except StopIteration as end:
                self.ready.append(end.value)
        self.gates = gates

    def tags(self, kind, body=b""):
        return {l: H(self.got[l], raw([self.i, l]), kind, self.V, body) for l in self.members if l != self.i}

    def valid(self, j, tag, kind, body=b""):
        return j != self.i and tag == H(self.drew[j], raw([j, self.i]), kind, self.V, body)

    def echoed(self, kind, tags):
        if 1 + sum(self.valid(j, tag, kind) for j, tag in tags.items()) < self.T:
            return False
        self.V = H(self.V, kind)
        return True

    def echo_view(self):
        return self.tags(b"view") if self.ready else {}

    def close_view(self, tags):
        self.closed = bool(self.ready) and self.echoed(b"view", tags)

    def echo_use(self, message):
        if not self.locked or message not in self.approved:
            return {}
        self.message, self.V = message, H(self.V, message)
        return self.tags(b"use")

    def close_use(self, tags):
        if self.locked and self.echoed(b"use", tags):
            self.next_attempt()

    def next_attempt(self):
        self.share = None
        if self.ready:
            self.use = finishing(self.ready.pop(0), self.s1, self.key, message_hash(self.key.pk, self.message))
            self.share = next(self.use)

    def release(self):
        return None if self.share is None else (self.share, self.tags(b"open", raw(self.share)))

    def opened(self, vectors, tags):
        """A robust opening. It returns the share of step 4 of A.7 after an accepted attempt."""
        xs, ys = [self.i, *vectors], [self.share, *vectors.values()]
        if len(vectors) != self.f or 1 + sum(self.valid(j, tag, b"open", raw(interpolate(xs, ys, j))) for j, tag in tags.items()) < 2 * self.f + 1:
            return None
        value = interpolate(xs, ys, 0)
        self.V = H(self.V, raw(value))
        try:
            self.share = self.use.send(value)
        except StopIteration as end:
            if end.value is not None:
                self.share = None
                return end.value
            self.next_attempt()


def check(members, corrupt):
    """The ideal check. The members of one view lock if 2f + 1 of them closed the echo and each claim holds."""
    for view in {p.V for p in members if p.closed}:
        ends = [p for p in members if p.closed and p.V == view]
        honest = [p for p in ends if p.i not in corrupt][:ends[0].f + 1]
        if len(ends) >= 2 * ends[0].f + 1:
            claims = (interpolate([p.i for p in honest], [p.claims[r].astype(np.int64) for p in honest], 0) for r in range(len(ends[0].claims)))
            if all((x * y % Q == z).all() for x, y, z in claims):
                for p in ends:
                    p.locked = True


def deal(values, n, f, rng):
    rows = [np.asarray(values) % Q] + [rng.integers(0, Q, np.shape(values)) for _ in range(f)]
    out = {}
    for i in range(1, n + 1):
        v = 0
        for row in reversed(rows):
            v = (v * i + row) % Q
        out[i] = v.astype(np.int32)
    return out


# The coordinator.
def gather(members, corrupt=()):
    """The sums of one round. A view is a hash of the messages that the coordinator has sent."""
    active, views = sorted(p.i for p in members), {p.i: p.V for p in members}
    parts = [p.parts(active, views if p.i in corrupt else None) for p in members]
    return np.concatenate([sum(q[block] for q in parts if block in q) % Q for block in range(len(members[0].members))])


def relay(senders, receivers, send, take):
    sent = {p.i: send(p) for p in senders}
    for p in receivers:
        take(p, {j: tags[p.i] for j, tags in sent.items() if p.i in tags})


def robust(members, f):
    """The opened vector and the replies, or None if fewer than f + 1 members release a share."""
    sent = {p.i: p.release() for p in members if p.release()}
    if len(sent) <= f:
        return None, {}
    value = interpolate(list(sent)[:f + 1], [v for v, _ in sent.values()][:f + 1], 0)
    return value, {p.i: p.opened({j: sent[j][0] for j in [j for j in sent if j != p.i][:f]},
                                 {j: tags[p.i] for j, (_, tags) in sent.items() if j != p.i}) for p in members if p.i in sent}


def sign(members, f, key, message, Ds):
    """Runs attempts until one is accepted. It returns c, psi and psi' of the first attempt, and the signature."""
    first = None
    for D in Ds:
        E, _ = robust(members, f)
        if E is None:
            break
        w1 = (1 + digits(E, 16, 5, M) - D) % 16
        ct, c = challenge(message_hash(key.pk, message), w1)
        psi, masks = robust(members, f)
        first = first or (c, psi[:1280], psi[1280:])
        masks = {i: v for i, v in masks.items() if v is not None}
        if masks:
            m = digits(interpolate(list(masks)[:f + 1], list(masks.values())[:f + 1], 0), 1024, 2, 1280) - 288
            return first, finish(key.A, key.t1, w1.reshape(K, N), ct, c, (psi[:1280] // 8 - Y0 - m).reshape(L, N))
    return first, None


def choose(s, free):
    """False roots s / (1 + 2k) or s / (1 - 2k) below q / 2, with one k for a slot and the second form on the free low bits alone.
    The false bit i then exceeds the true one by +-k, so the difference is k times a sum of +-2^i."""
    false, ks, turned = np.zeros_like(s), [], []
    for j, row in enumerate(s):
        for start in range(0, len(TRIED), 1 << 16):
            live = np.arange(start, start + (1 << 16))
            for i in reversed(range(len(row))):
                fit = row[i] * PLUS[live] % Q < HALF
                live = live[fit | (row[i] * MINUS[live] % Q < HALF) if i < free else fit]
            if len(live):
                break
        plus = row * PLUS[live[0]] % Q
        false[j] = np.where(plus < HALF, plus, row * MINUS[live[0]] % Q)
        ks.append(TRIED[live[0]])
        turned.append(number(1 * (plus >= HALF)))
    return false, np.array(ks), np.array(turned)


def values(target, ks, turned, bits):
    """The numbers below q whose bits meet the difference."""
    v = (target * inverse(ks) % Q)[:, None] + Q * np.arange(-2, 2)
    found = (v + (1 << bits) - 1) // 2 ^ turned[:, None]
    fit = (v % 2 == 1) & (np.abs(v) < 1 << bits) & (found < Q)
    return found[np.arange(len(v)), fit.argmax(1)], fit.sum(1)


def through_A(key, right):
    rhs = ntt(right)
    return intt(np.array([solve(key.A[:, :, n], rhs[:, n])[0] for n in range(N)]).T)


class Public:
    def __init__(self, key):
        self.A, self.t, self.t0, self.t1, self.pk = key.A, key.t, key.t0, key.t1, key.pk


def attack(key, honest, make, corrupt, T, f, second, road, notes):
    """The attacker. It steers the honest members by messages alone, and make(i) starts a process of a corrupt party."""
    members = sorted(corrupt + list(honest))
    if not all([p.join(members) for p in honest.values()]):
        notes.append("the list is refused")
        return None
    here, there = [make(i) for i in corrupt], [make(i) for i in corrupt]
    for p in here + there:
        p.join(members)
    two = list(honest.values())[:second]
    one = here + list(honest.values())[second:]
    sums = []
    for _ in range(3):
        sums.append(gather(one))
        for p in one:
            p.sums(sums[-1])
    keep, s, _ = roots(sums[0][:TAPE[0]])
    picked = slots(sums[2][:len(sums[2]) // len(here[0].tapes)])
    places = 23 * picked[1280:, None] + np.arange(23) if road == "R" else 23 * picked[:1280, None] + np.arange(3, 23)
    keep, s = keep[places], s[places]
    false, ks, turned = choose(s, 13 if road == "R" else 20)
    first = sums[0].copy()
    first[keep] = false * false % Q
    for p in two + there:
        for g in (first, sums[1], sums[2]):
            p.sums(g)
    fill = [p for p in one[f:] if lagrange([r.i for r in two] + [p.i], 0)[-1] != 1][:f + 1 - second]  # at weight 1 the difference is void
    other = gather(there + two + fill, corrupt)[10 * M:11 * M]
    own = [(p.gates[0][2] - r.gates[0][2])[10 * M:11 * M] for p, r in zip(here, there)]  # the shares of D' - D at the corrupt members
    while not one[0].ready:
        sums.append(gather(one))
        for p in one + two:
            p.sums(sums[-1])
    Ds = sums[3].reshape(-1, 11, M)[:, 10]

    # A member of the first view in the group changes the opened difference by a known affine map.
    group, scale, gap = sorted(p.i for p in there + two + fill), 1, (other - Ds[0]) % Q
    for p in fill:
        w, (at0, *rest) = lagrange(group, 0)[group.index(p.i)], lagrange([0] + corrupt, p.i)
        scale = (scale - w * at0) % Q
        for r, share in zip(rest, own):
            gap = (gap + w * r % Q * (share % Q)) % Q
    gap = gap * pow(int(scale), -1, Q) % Q
    if road == "R":  # D' - D = R - R'
        found, count = values(-gap % Q, ks, turned, 23)
    else:  # D' - D = 16 A (y' - y)
        found, count = values(through_A(key, (gap * pow(16, -1, Q) % Q).reshape(K, N)).reshape(-1) % Q, ks, turned, 20)
    notes.append(count)

    relay(one + two, one, Member.echo_view, Member.close_view)
    check(one, corrupt)
    notes.append(f"{sum(p.locked for p in one[f:])} honest locks")
    relay(one, one, lambda p: p.echo_use(b"approved"), Member.close_use)
    opened, signature = sign(one, f, key, b"approved", Ds)
    if signature:
        notes.append("the batch signs" if verify(key.pk, b"approved", signature) else "WRONG signature")
    if opened is None:
        return None
    c, psi, psi2 = opened
    if road == "R":  # psi' = D + R - 16 c s2
        s2 = divide(((Ds[0] + found - psi2) * pow(16, -1, Q) % Q).reshape(K, N), c)
        return None if s2 is None else centre(through_A(key, key.t - s2))
    return divide((centre(psi - 8 * found) // 8).reshape(L, N), c)  # psi = xi + 8 c s1


def one_view(key, honest, make, corrupt, T, f, second, road, notes):
    """All members take the same false square, so their echoes close and only the check stands before the lock."""
    members = list(honest.values()) + [make(i) for i in corrupt]
    for p in members:
        p.join(sorted(r.i for r in members))
    while not members[0].ready:
        g = gather(members)
        if members[0].round == 1:
            g[80000] = 4 * g[80000] % Q
        for p in members:
            p.sums(g)
    relay(members, members, Member.echo_view, Member.close_view)
    check(members, corrupt)
    notes.append(f"{sum(p.closed for p in honest.values())} honest echoes close, {sum(p.locked for p in honest.values())} honest locks")
    relay(members, members, lambda p: p.echo_use(b"approved"), Member.close_use)
    notes.append("nothing opens" if robust(members, f)[0] is None else "WRONG, a value opens")


def play(kind, text, T, f, size, second, drop, attempts=1, move=attack, road="R"):
    MEMO.clear()
    rng = np.random.default_rng([T, f, size, second, len(drop)])
    key = Key(rng)
    tapes, s1 = [deal(rng.integers(0, Q, sum(TAPE)), size, f, rng) for _ in range(attempts)], deal(key.s1, size, f, rng)
    k = {(i, j): rng.bytes(32) for i in s1 for j in s1}
    make = lambda i: Member(i, T, f, Public(key), s1[i].astype(np.int64), [t[i] for t in tapes],
                            {j: k[i, j] for j in s1}, {j: k[j, i] for j in s1}, drop, {b"approved"})
    corrupt = sorted(int(i) for i in rng.choice(list(s1), f, replace=False))
    notes = []
    got = move(Public(key), {i: make(i) for i in s1 if i not in corrupt}, make, corrupt, T, f, second, road, notes)
    won = got is not None and (got == key.s1).all() and forges(key.pk, got, rng)
    words = ", ".join(v for v in notes if isinstance(v, str))
    report(kind, f"T = {T}, f = {f}, {size} members, {text}: {words}", won, ("key and forgery", "no key"))
    return [v for v in notes if not isinstance(v, str)]


for T, f in [(3, 1), (4, 1), (7, 2), (7, 3), (17, 7), (17, 8), (5, 2)]:
    count, = play("event", "no cap on the list", T, f, T + f + 1, f + 1, {"cap"}, 16 if T <= 5 else 1)
    print(f"count   | one value of R meets D - D' at {(count == 1).sum()} of {M} coefficients")
    play("control", "all rules", T, f, T + f + 1, f + 1, set())
    play("control", "all rules, f on the second view and one of the first in their group", T, f, T + f, f, set())
    play("event", "the same with no view in the pads", T, f, T + f, f, {"view"})
    if T > 2 * f + 1:
        play("control", "all rules, f + 1 on the second view", T, f, T + f, f + 1, set())
for T, f in [(3, 1), (5, 2)]:
    count, = play("event", "no cap on the list, false squares for xi", T, f, T + f + 1, f + 1, {"cap"}, road="xi")
    print(f"count   | one value of the high bits of xi meets D - D' at {(count == 1).sum()} of {L * N} coefficients")
    play("control", "all rules, false squares for xi, f on the second view and one of the first in their group", T, f, T + f, f, set(), road="xi")
    play("event", "the same with no view in the pads", T, f, T + f, f, {"view"}, road="xi")
play("control", "all rules, one false square for all", 3, 1, 4, 0, set(), move=one_view)
