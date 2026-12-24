"""The statements and consensus rules of the recursive design, as its short account words them.

Also the specification's form of the two statements, and the maps of Appendix B between their witnesses.
Parameters are toys. Proofs are the witnesses themselves, and a signature is valid if the key's holder made it.
A name in OFF switches one check off, so that tests.py can show what that check stops.
"""

import hashlib
from types import SimpleNamespace as NS

LG_E, LAG, D_I, D_H, D_KEY, C = 2, 1, 5, 7, 2, 4
E, N_MAX, ROOM, MAX, MOD = 2**LG_E, 12, 2**D_I, 2**20, 2**64
ONES, ALG, BRANCH = 2**256 - 1, 1, 1
R_CHECKS, PORTS = 2**D_KEY, 8  # the specification's r and m
OFF = set()
SIGNED = set()  # (key, message) pairs that a key's holder signed


def H(tag, *words):
    data = tag.encode() + b"\0" + b"".join(int(w % 2**256).to_bytes(32, "little") for w in words)
    return int.from_bytes(hashlib.blake2s(data).digest(), "little")


def need(name, ok):
    return ok or name in OFF


def whole(*numbers):
    """H truncates its arguments, so a number that is added or compared must be an integer."""
    return need("whole", all(isinstance(x, int) for x in numbers))


def u64(*numbers):
    return whole(*numbers) and ("unsigned" in OFF or all(0 <= x < MOD for x in numbers))


def wordsized(*xs):
    """H reduces its arguments modulo 2^256, so a word that is compared or stored must lie below that."""
    return whole(*xs) and need("words", all(0 <= x <= ONES for x in xs))


def bits(path):
    return whole(*[bit for bit, _ in path]) and need("bits", all(bit in (0, 1) for bit, _ in path))


def fours(blocks, picks):
    return all(len(b) == 4 and wordsized(*b) for b in blocks) and all(q in range(4) for q in picks)


# Trees and paths (Appendix A)


def tree(tag, depth, members):
    if not members:
        return 0
    if depth == 0:
        return members[0]
    half = 2 ** (depth - 1)
    return H(tag, tree(tag, depth - 1, members[:half]), tree(tag, depth - 1, members[half:]))


def path_of(tag, depth, members, i):
    if depth == 0:
        return []
    half = 2 ** (depth - 1)
    left, right = members[:half], members[half:]
    if i < half:
        return path_of(tag, depth - 1, left, i) + [(0, tree(tag, depth - 1, right))]
    return path_of(tag, depth - 1, right, i - half) + [(1, tree(tag, depth - 1, left))]


def climb(tag, x, path):
    for bit, sibling in path:
        x = H(tag, sibling, x) if bit else H(tag, x, sibling)
    return x


def position(path):
    return sum(bit << i for i, (bit, _) in enumerate(path))


class EpochTree:
    def __init__(self, words):
        self.z = [0] + sorted(words)
        self.last = len(words) // 3
        self.level = 0
        while self.last >= 4 ** (self.level + 1):
            self.level += 1

    def leaf(self, a):
        return [self.z[i] if i < len(self.z) else ONES for i in range(3 * a, 3 * a + 4)]

    def node(self, level, a):
        if a * 4**level > self.last:
            return 0
        return H("leaf", *self.leaf(a)) if level == 0 else H("quad", *self.four(level - 1, 4 * a))

    def four(self, level, a):
        return [self.node(level, a + i) for i in range(4)]

    def gap(self, word):
        """Blocks of four words from the leaf up to the top nodes, the index into each upper block, and the gap."""
        i = max(j for j in range(len(self.z)) if self.z[j] < word or j == 0)
        a = i // 3
        up = [(self.four(l, 4 * (a // 4 ** (l + 1))), a // 4**l % 4) for l in range(self.level + 1)]
        return NS(blocks=[self.leaf(a)] + [b for b, _ in up], picks=[q for _, q in up], u=i % 3)


def record(prev, f, lo, fmt, top):
    return H("rec", prev, f + (lo << 24) + (fmt << 48), *top)


# Keys, notes and descriptors


def own(slot):
    return H("k", slot.rcm, H("pk", slot.ak, H("nk", slot.nk)))


def mk_of(slot):
    return H("mk", slot.nk, slot.ak, slot.rcm, slot.psi)


def nf(mk, e):
    return H("nf", mk, e)


def cm_of(slot, rho):
    if slot.spend:
        return H("cm", own(slot), slot.psi, slot.v)
    return H("cm", slot.k, H("pad", rho, slot.s), slot.v)


def descriptor(o):
    return H("desc", o.rk, H("link", o.B, o.rho, o.sigma, o.p, o.emax))


def opening(x, w, shown):
    """Condition 3: what this witness puts under D_j."""
    used = [s for on, s in zip(x.on, w.slots) if on]
    alphas = [
        H("spend" if s.spend else "output", s.theta, cm_of(s, w.rho)) if on else 0 for on, s in zip(x.on, w.slots)
    ]
    fee = H("fee", w.kchg, w.w, w.feemax) if x.last else 0
    net = sum(s.v if s.spend else -s.v for s in used)
    return NS(
        rk=H("rk", w.gamma, *[s.ak for s in w.slots]),
        B=H("acts", *alphas, fee),
        rho=w.rho,
        sigma=(w.prev.sigma + net - x.vbal - x.last * w.w) % MOD,
        p=int((w.new or w.prev.p) and not shown),
        emax=w.emax,
    )


def birth(slot):
    return position(slot.path) >> (D_I + LG_E)


def common(x, w, shown):
    """Conditions 1 to 3, the first half of 4, and 5 to 8. The two forms share them."""
    spends = [s for on, s in zip(x.on, w.slots) if on and s.spend]
    pairs = [
        ((nf(mk_of(s), x.e), nf(mk_of(s), x.e + 1)) if s.spend else (cm_of(s, w.rho), H("pad", w.rho, s.s)))
        for on, s in zip(x.on, w.slots)
        if on
    ]
    return all(
        [
            len(w.slots) == C,
            u64(w.emax, w.w, w.feemax, w.prev.sigma, *[s.v for s in w.slots]),
            all(bits(s.path) for s in spends),
            need("1", x.anchor == H("anchor", x.e, w.rt, w.hist, w.span)),
            need("2", x.prev == descriptor(w.prev)),
            need("3", x.D == descriptor(opening(x, w, shown))),
            need("4 first", w.new or not x.first),
            need("4 owed", not (w.new and w.prev.p)),
            need("4 keep", w.new or w.rho == w.prev.rho),
            need("4 rho", not shown or w.rho == H("rho", w.tau, w.g)),
            need("5 value", all(s.v <= MAX for s in w.slots) and w.w <= MAX),
            need("5 cap", x.fee <= w.feemax),
            need("5 aside", w.feemax <= w.w),
            need("5 emax", x.e <= w.emax),
            need("6", not x.last or x.chg == H("cm", w.kchg, x.D, (w.w - x.fee) % MOD)),
            need("7", pairs == [p for on, p in zip(x.on, x.pairs) if on]),
            need("8", all(len(s.path) == D_I + D_H and climb("node", cm_of(s, w.rho), s.path) == w.rt for s in spends)),
        ]
    )


# The short form


def descends(gap, word):
    """The blocks lead from the top nodes down to a leaf in which word falls between two neighbors."""
    b = gap.blocks
    return (
        len(b) >= 2
        and len(gap.picks) == len(b) - 1
        and gap.u in (0, 1, 2)
        and fours(b, gap.picks)
        and b[0][gap.u] < word < b[0][gap.u + 1]
        and all(H("quad" if l else "leaf", *b[l]) == b[l + 1][q] for l, q in enumerate(gap.picks))
    )


def absent(hist, e, slot):
    """Condition 9 for one spend: one gap for each epoch from e - 1 down to the note's birth."""
    epochs = range(e - 1, birth(slot) - 1, -1)
    if len(slot.gaps) != len(epochs):
        return False
    for f, gap in zip(epochs, slot.gaps):
        if not descends(gap, nf(mk_of(slot), f)) or hist != record(gap.prev, f, f, 0, gap.blocks[-1]):
            return False
        hist = gap.prev
    return True


def action_short(x, w):
    spends = [s for on, s in zip(x.on, w.slots) if on and s.spend]
    ground = w.g in [cm_of(s, w.rho) for s in spends] or w.g == x.u != 0
    return (
        common(x, w, w.shown)
        and need("4 ground", ground or not w.shown)
        and need("9", all(absent(w.hist, x.e, s) for s in spends))
    )


def opens_account(x, w):
    rk = H("rk", w.gamma, *[H("ak", w.avk, b) for b in w.betas])
    msg = H("msg", x.txid, w.lo, w.hi)
    return all(
        [
            len(w.betas) == C,
            u64(w.lo, w.hi, w.t),
            all(bits(k.path) for k in w.keys),
            need("A1 open", x.D == H("desc", rk, w.rest)),
            need("A1 range", w.lo <= x.j < w.hi),
            need("A2", w.avk == H("policy", w.t, ALG, D_KEY, w.root, w.hv)),
            need("A3 signed", all((k.key, msg) in SIGNED for k in w.keys)),
            need(
                "A3 member",
                all(
                    len(k.path) == D_KEY and climb("member", H("keyleaf", k.key, k.tk), k.path) == w.root
                    for k in w.keys
                ),
            ),
            need("A3 rising", all(position(a.path) < position(b.path) for a, b in zip(w.keys, w.keys[1 : w.t]))),
        ]
    )


def authorization_short(x, w):
    return opens_account(x, w) and need("A3 count", len(w.keys) >= max(w.t, 1))


# The specification's form (sections 10, 13 and 15 of its Appendix A), with K reads of depth D


def read_ok(r, under, D):
    if not (len(r.skip) == len(r.q) == D + 1 and len(r.out) == PORTS):
        return False
    if not (0 <= r.f < 2**24 and 0 <= r.lo < 2**24 and 0 <= r.fmt < 256 and len(r.Q) == D + 2 and not r.skip[0]):
        return False
    if not (whole(r.f, r.lo, r.fmt) and r.u in (0, 1, 2) and fours(r.Q, r.q)):
        return False
    if any(r.skip[l] and r.Q[l + 1] != r.Q[l] for l in range(D + 1)):
        return False
    return not r.live or (
        under == record(r.prev, r.f, r.lo, r.fmt, r.Q[D + 1])
        and r.Q[0][r.u] < nf(r.ka, r.f) < r.Q[0][r.u + 1]
        and all(r.skip[l] or H("quad" if l else "leaf", *r.Q[l]) == r.Q[l + 1][r.q[l]] for l in range(D + 1))
    )


def action_full(x, w, K, D):
    spend = [on and s.spend for on, s in zip(x.on, w.slots)]
    clear = w.byU or any(sp and s.byCm for sp, s in zip(spend, w.slots))
    if not common(x, w, clear) or len(w.reads) != K or len(w.ports) != PORTS:
        return False
    if any(len(s.picks) != PORTS for s in w.slots):
        return False
    if w.byU and not (w.g == x.u and x.hasU):
        return False
    if any(sp and s.byCm and w.g != cm_of(s, w.rho) for sp, s in zip(spend, w.slots)):
        return False
    for sp, s in zip(spend, w.slots):
        picked = [p for bit, p in zip(s.picks, w.ports) if bit]
        if sp and birth(s) < x.e and not picked:
            return False
        if any(not p.use or p.ka != mk_of(s) or p.lo > birth(s) for p in picked):
            return False
    before = NS(live=0, ka=0, prev=0)
    for r in w.reads:
        if r.go and not (before.live and before.ka == r.ka):
            return False
        if not read_ok(r, before.prev if r.go else w.hist, D):
            return False
        before = r
    for j, p in enumerate(w.ports):
        out = [r for r in w.reads if r.out[j]]
        if (p.use and not out) or any(not r.live or r.ka != p.ka or r.lo != p.lo for r in out):
            return False
    return True


def authorization_full(x, w):
    return opens_account(x, w) and len(w.keys) == R_CHECKS and w.t <= R_CHECKS


# The maps of Appendix B


def copy(o, **changes):
    return NS(**{**vars(o), **changes})


def idle(D):
    return NS(
        ka=0,
        prev=0,
        f=0,
        lo=0,
        fmt=0,
        Q=[[0] * 4] * (D + 2),
        q=[0] * (D + 1),
        u=0,
        live=0,
        go=0,
        out=[0] * PORTS,
        skip=[0] * (D + 1),
    )


def action_to_full(x, w, K, D):
    spend = [on and s.spend for on, s in zip(x.on, w.slots)]
    by = next((i for i, s in enumerate(w.slots) if w.shown and spend[i] and cm_of(s, w.rho) == w.g), None)
    slots, ports, reads = [], [NS(ka=0, lo=0, use=0)] * PORTS, []
    for i, s in enumerate(w.slots):
        gaps = s.gaps if spend[i] else []
        fill = dict(k=0, s=0) if s.spend else dict(nk=0, psi=0, rcm=0, path=[(0, 0)] * (D_I + D_H))
        slots.append(copy(s, **fill, byCm=int(i == by), picks=[int(j == i and bool(gaps)) for j in range(PORTS)]))
        for n, gap in enumerate(gaps):
            f, extra = x.e - 1 - n, D + 2 - len(gap.blocks)
            reads.append(
                NS(
                    ka=mk_of(s),
                    prev=gap.prev,
                    f=f,
                    lo=f,
                    fmt=0,
                    Q=gap.blocks + [gap.blocks[-1]] * extra,
                    q=gap.picks + [0] * extra,
                    u=gap.u,
                    live=1,
                    go=int(n > 0),
                    out=[int(j == i and n == len(gaps) - 1) for j in range(PORTS)],
                    skip=[0] * len(gap.picks) + [1] * extra,
                )
            )
        if gaps:
            ports = ports[:i] + [NS(ka=mk_of(s), lo=birth(s), use=1)] + ports[i + 1 :]
    return copy(
        w, slots=slots, ports=ports, reads=reads + [idle(D)] * (K - len(reads)), byU=int(bool(w.shown) and by is None)
    )


def action_to_short(x, w):
    spend = [on and s.spend for on, s in zip(x.on, w.slots)]
    slots = []
    for sp, s in zip(spend, w.slots):
        gaps = []
        if sp and birth(s) < x.e:
            end = start = next(i for i, r in enumerate(w.reads) if r.out[s.picks.index(1)])
            while w.reads[start].go:
                start -= 1
            for r in w.reads[start : end + 1][: x.e - birth(s)]:
                kept = [l for l in range(len(r.skip)) if not r.skip[l]]
                gaps.append(
                    NS(prev=r.prev, u=r.u, blocks=[r.Q[0]] + [r.Q[l + 1] for l in kept], picks=[r.q[l] for l in kept])
                )
        slots.append(copy(s, gaps=gaps))
    return copy(w, slots=slots, shown=int(w.byU or any(sp and s.byCm for sp, s in zip(spend, w.slots))))


def authorization_to_full(w):
    keys = w.keys[: max(w.t, 1)]
    return copy(w, keys=keys + keys[-1:] * (R_CHECKS - len(keys)))


# Consensus rules


def ep(length):
    return max(length - 1 - LAG, 0) // E


def end(e):
    return (e + 2) * E - 1


def txid(b):
    return H("txid", b.n, b.vbal, b.branch, b.expiry, len(b.D), b.id, b.memo, *b.D)


def action_instance(b, j, anchor):
    c, pairs = len(b.D), b.pairs[C * j : C * j + C]
    first, last = int(j == 0), int(j == c - 1)
    return NS(
        anchor=anchor,
        e=b.e,
        first=first,
        last=last,
        prev=b.D[j - 1],
        D=b.D[j],
        hasU=b.id != 0,
        u=H("in", b.id) if b.id else 0,
        vbal=first * b.vbal,
        fee=last * b.fee,
        chg=last * b.chg,
        on=[int(i < len(pairs)) for i in range(C)],
        pairs=pairs + [(0, 0)] * (C - len(pairs)),
    )


def authorization_instance(b, j):
    return NS(D=b.D[j], j=j, txid=txid(b), prev=b.D[j - 1])


def unlift(anchor, lifts):
    for l in lifts:
        if not (
            need("lift open", anchor == H("anchor", l.e, l.rt, l.hist, l.span))
            and need("lift path", len(l.path) == LG_E + 2 and climb("span", l.low, l.path) == l.span)
        ):
            return None
        anchor = l.low
    return anchor


def proved(b, anchor):
    """Rule 4 for one bundle. b.wit lists, for each group, its lifts and the witnesses of its two statements."""
    if len(b.wit) != len(b.D):
        return False
    for j, (lifts, v, s) in enumerate(b.wit):
        low = unlift(anchor, lifts)
        if low is None or not action_short(action_instance(b, j, low), v):
            return False
        if not authorization_short(authorization_instance(b, j), s):
            return False
    return True


class Chain:
    """A validator's pruned state (held, T, ids, pool) beside the archive from which wallets take paths and gaps."""

    def __init__(self):
        self.leaves, self.trees, self.hist = [], [], [0]
        self.openings = [(0, 0, 0, 0)]
        self.anchors = [H("anchor", 0, 0, 0, 0)]
        self.held, self.T, self.ids, self.pool = {0}, {}, set(), 0
        self.coins = {}  # transparent coins: id -> value
        self.mined = []

    def of_epoch(self, x, below):
        return [a for l, a in enumerate(self.anchors[:below]) if ep(l) == x]

    def apply(self, stamps, mints=()):
        """stamps: (length of the anchor's chain, bundles); mints: (id, k, v). True if the block is accepted."""
        h, y = len(self.leaves), len(self.leaves) // E
        bundles = [b for _, bs in stamps for b in bs]
        if any(len(p) != 2 for b in bundles for p in b.pairs):
            return False
        leaves = [w for b in bundles for w in [p[0] for p in b.pairs] + [b.chg]]
        leaves += [H("cm", k, H("mint", i), v) for i, k, v in mints]
        order = [[txid(b) for b in bs] for _, bs in stamps]
        rising = lambda l: all(a < b for a, b in zip(l, l[1:]))
        if not (
            all(order)
            and all(map(rising, order))
            and rising([o[0] for o in order])
            and len(leaves) <= ROOM
            and h + 1 < 2**D_H
            and all(l in self.held for l, _ in stamps)
        ):
            return False
        T = {f: set(s) for f, s in self.T.items()}
        ids, out = set(self.ids), 0
        for l, bs in stamps:
            for b in bs:
                words = [w for p in b.pairs for w in p] + [b.chg]
                if not all(
                    [
                        1 <= b.n <= N_MAX,
                        len(b.pairs) == b.n,
                        len(b.D) == -(-b.n // C),
                        u64(b.e, b.fee),
                        wordsized(b.expiry, b.id, b.memo, *b.D, *words),
                        need("R2 distinct", len(set(words)) == len(words)),
                        whole(b.n, b.vbal) and abs(b.vbal) <= MAX,
                        b.branch == BRANCH,
                        need("R2 expiry", b.expiry == 0 or b.expiry >= h),
                        b.e <= ep(l),
                        need("R2 end", h <= end(b.e)),
                    ]
                ):
                    return False
                for tg0, tg1 in b.pairs:
                    if not (
                        need("R3 tg0", tg0 not in T.get(b.e, ())) and need("R3 tg1", tg1 not in T.get(b.e + 1, ()))
                    ):
                        return False
                    T.setdefault(y, set()).add(tg0 if y == b.e else tg1)
                if not proved(b, self.anchors[l]):
                    return False
                if b.id and not (b.id in self.coins and need("R5 once", b.id not in ids)):
                    return False
                if self.coins.get(b.id, 0) + b.vbal < 0 or (b.id == 0 and b.vbal != 0):
                    return False
                ids.add(b.id)
                out += b.vbal + b.fee
        if not (out <= self.pool and all(0 < v <= MAX and wordsized(i, k, v) for i, k, v in mints)):
            return False
        for i, _, _ in mints:
            if ("mint", i) in ids:
                return False
            ids.add(("mint", i))
        self.T, self.ids, self.pool = T, ids, self.pool - out + sum(v for _, _, v in mints)
        self.leaves.append(leaves)
        self.mined += [(h, b) for b in bundles]
        if (h + 1) % E == 0:
            self.trees.append(EpochTree(T.get(y, ())))
            t = self.trees[y]
            self.hist.append(record(self.hist[y], y, y, 0, t.four(t.level, 0)))
        x = ep(h + 1)
        span = H("span", *[tree("span", LG_E + 1, self.of_epoch(i, h + 1)) for i in (x - 1, x)])
        self.openings.append((x, tree("node", D_H, [tree("node", D_I, l) for l in self.leaves]), self.hist[x], span))
        self.anchors.append(H("anchor", *self.openings[-1]))
        self.held = {l for l in self.held | {h + 1} if end(ep(l)) > h}
        self.T = {f: s for f, s in self.T.items() if end(f) > h}
        return True

    def note_path(self, cm, length):
        h = next(i for i, l in enumerate(self.leaves[:length]) if cm in l)
        roots = [tree("node", D_I, l) for l in self.leaves[:length]]
        return path_of("node", D_I, self.leaves[h], self.leaves[h].index(cm)) + path_of("node", D_H, roots, h)

    def gaps(self, slot, e):
        return [
            copy(self.trees[f].gap(nf(mk_of(slot), f)), prev=self.hist[f]) for f in range(e - 1, birth(slot) - 1, -1)
        ]

    def lift(self, high, low):
        x, rt, hist, span = self.openings[high]
        side = ep(low) - (x - 1)
        group = self.of_epoch(ep(low), high)
        other = tree("span", LG_E + 1, self.of_epoch(2 * x - 1 - ep(low), high))
        path = path_of("span", LG_E + 1, group, group.index(self.anchors[low])) + [(side, other)]
        return NS(e=x, rt=rt, hist=hist, span=span, low=self.anchors[low], path=path)
