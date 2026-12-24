"""Section 2 of moulin-block.md: the layout and the program of a block. Slot c of ciphertext j has the number
16,384 j + c, and each formula runs over all attempts at once."""
import functools
import numpy as np
from . import grid, lin, toss
from .encoding import Abort
from .engine import Layout
from .field import P, mul
from .grid import ATTEMPTS as NA, LINES
from .lin import Expr, concat
from .program import MOEBIUS, Ands, Less, bit_of, ext_weights, f_product, interleave3, number, onehot_rounds, products

N, FULL, BITS, SQUARES = 16384, (NA + 2) // 12 + 1, 764, 1165
WIDTH = dict(key=9, prod=2946, test=3201, cell=120, digit=3, cover=1)
span = np.arange


class Built:
    """The rule of section 5.3 of the engine for a batch, with the three changes of a block."""

    def __init__(self):
        start = N * ((span(NA) + 3) // 12) + 1363 * ((span(NA) + 3) % 12)
        at = dict(key=span(2946).reshape(-1, 3), test=start[:, None] + span(1067), cell=start[:, None] + span(1067, 1107),
                  digit=(start[:, None] + span(1107, 1363)).reshape(-1, 1))
        free = np.setdiff1d(span(N * FULL + 429 * NA), np.concatenate([p.ravel() for p in at.values()]))
        at["prod"], at["cover"] = free[None, :982], free[982:982 + 429 * NA, None]
        wd = np.where(span(at["cover"].max() // N + 1) < FULL, 3, 1)
        base = np.concatenate([[0], np.cumsum(3 + wd)])
        slot = lambda place, c: N * (base[place // N] + c) + place % N
        self.places = at
        self.keys = {k: slot(p[..., None], span(3)) for k, p in at.items()}
        self.masks = {k: slot(p[:, span(WIDTH[k]) // 3], 3 + span(WIDTH[k]) % 3) for k, p in at.items()}
        # Copies, one triple for six full stacks
        served = at["test"][:, span(2816) // 3]
        self.copy_of = N * (base[-1] + 3 * (served // N // 6) + span(2816) % 3) + served % N
        self.copies, first, self.copy_number = np.unique(self.copy_of, return_index=True, return_inverse=True)
        self.copy_entries = first % 2816
        # Twins for lines, in spare positions while they last, and then those of BySign
        spare = np.setdiff1d(span(N * len(wd)), np.concatenate([p.ravel() for p in at.values()]))
        place, l = np.nonzero(span(3) < wd[spare // N][:, None])
        place, l = spare[place][:LINES], l[:LINES]
        twins, rest = base[-1] + 3 * -(-FULL // 6), span(LINES + grid.COORDINATES - len(place))
        nc, more = twins + 2 * -(-len(rest) // N), N * (twins + 2 * (rest // N)) + rest % N
        self.left, self.right = np.concatenate([slot(place, l), more]), np.concatenate([slot(place, 3 + l), more + N])
        empty = np.ones(N * nc, dtype=bool)
        for x in [*self.keys.values(), *self.masks.values(), self.copies, self.left, self.right]:
            empty[x] = False
        self.m2 = np.flatnonzero(empty)[:2946]
        empty[self.m2] = False
        # Squared ciphertexts and the runs
        lines = grid.POINTS + 2 * LINES
        need, have, squared, holds = lines + NA * (BITS + SQUARES), 0, [], set(self.left[LINES:] // N)
        for j, count in enumerate(empty.reshape(nc, N).sum(axis=1)):
            if j in holds or (count >= 5461 and have < need):
                squared.append(j)
                have += count
        new = span(nc, nc - (have - need) // N)
        free = np.concatenate([N * j + np.flatnonzero(empty[N * j:N * j + N]) for j in squared] + [span(N * nc, N * (nc + len(new)))])
        runs = free[lines:need].reshape(NA, -1)
        self.sources, self.bits, self.squares = free[:lines], runs[:, :BITS], runs[:, BITS:]
        self.nc, squared = nc + len(new), squared + list(new)
        pairs = [(base[s] + l, base[s] + 3 + g) for s, w in enumerate(wd) for g in range(w) for l in range(3)]
        pairs += [(base[s] + 3 + g, base[-1] + 3 * (s // 6) + g) for s in range(FULL) for g in range(3)]
        self.pairs = pairs + [(j, j + 1) for j in range(twins, nc, 2)] + [(j, j) for j in squared]
        self.opened = np.zeros((len(self.pairs), N), dtype=bool)
        signs = np.concatenate([self.sources, self.left[LINES:], self.bits.ravel()])
        self.opened[len(self.pairs) - len(squared) + np.searchsorted(squared, signs // N), signs % N] = True
        self.layout = Layout(self.nc, self.pairs, self.opened)


build = functools.cache(Built)


def public_signs(sid, total):
    """bytes_0 to bytes_17 of toss 1."""
    return [toss.stream(sid, 1, total, 64 + a, 0).read(grid.SIGN_BYTES) for a in range(grid.DIRECTIONS)]


class Slots:
    """The variables of a context by the numbers of their slots, and the square masks of all attempts."""

    def __init__(self, cx):
        self.B, self.table, self.inv, self.used = cx.B, cx.table, np.concatenate(list(cx.inv.values())), 0
        self.ct = lambda at: Expr.var(at)

    def pair(self, left, right):
        return Expr.var(N * (self.B.nc + self.table[left // N, right // N]) + left % N)

    def inv_root(self, at):
        return self.inv[N * self.table[at // N, at // N] + at % N]

    def signs(self, at):
        return self.ct(at).scale(self.inv_root(at.ravel()))

    def square_masks(self, n):
        self.taken.append(self.plan.pop(0))
        return self.B.squares.ravel()[self.taken[-1]]

    def entry(self, *groups):
        """One entry of Ands. A group gives the numbers that an attempt holds, the Ands on each and the function that
        makes them. Returns the ties in the order of their masks, and a map from opened ties to results by group."""
        taken, made = [], []
        self.taken = taken
        for numbers, each, make in groups:
            k = SQUARES * span(NA)[:, None, None] + self.used + span(numbers * each).reshape(numbers, each)
            self.plan, self.used = [k[..., t].ravel() for t in range(each)], self.used + numbers * each
            made.append(make())
        order = np.argsort(np.concatenate(taken))

        def results(t):
            parts = iter(np.split(t[np.argsort(order)], np.cumsum([len(x) for x in taken])))
            return [[a.result(next(parts)) for a in ands] for ands in made]
        return concat([a.open for ands in made for a in ands]).take(order), results


class RowSet:
    """All rows of one kind."""

    def __init__(self, cx, kind):
        self.cx, self.keys, self.at = cx, cx.B.keys[kind], cx.B.masks[kind]
        self.shape, self.d = self.at.shape, np.zeros(self.keys.shape, dtype=np.int64)

    def masks(self, low, high):
        return self.cx.ct(self.at[:, low:high])

    @functools.cached_property
    def formulas(self):
        """First keys, masks, and for each coordinate the first key times each mask."""
        place, m = span(self.shape[1]) // 3, self.cx.ct(self.at)
        return [self.cx.ct(self.keys[:, 0]), m] + [self.cx.pair(self.keys[:, place, c], self.at) + m.scale(self.d[:, place, c].ravel()) for c in range(3)]


def program(cx, ps, sid, coin):
    """Yields the fields of rounds 4 to 11, and returns what the program of a batch returns."""
    cx, B, sums = Slots(cx), cx.B, grid.Sums(public_signs(sid, coin))
    rows = {k: RowSet(cx, k) for k in WIDTH}
    key, prod, test, cell, cover = (rows[k] for k in ("key", "prod", "test", "cell", "cover"))
    m, m1, m2 = key.masks(0, 3), cx.ct(prod.keys[0, 0]), cx.ct(B.m2)
    by = lambda e, at: e.take(e.n // NA * span(NA)[:, None] + at)          # the same places in each attempt
    lanes = lambda f: lambda g: np.stack([f(x) for x in g])
    bits = bit_of(cx.signs(B.bits))
    U = [by(bits, 46 * span(12) + j) for j in range(46)]
    V = number([by(bits, 552 + 31 * span(4) + j) for j in range(31)])
    C = [by(bits, 676 + 44 * span(2) + j) for j in range(44)]

    def opens(*entries):
        got = (yield [concat(entries)])[0]
        return np.split(got, np.cumsum([e.n for e in entries])[:-1])

    # Round 4
    later = np.argsort(np.concatenate([B.places[k][:, 1:].ravel() for k in rows]))
    ends = [np.concatenate([np.broadcast_to(pick(r.keys), r.d[:, 1:].shape).reshape(-1, 3) for r in rows.values()])[later]
            for pick in (lambda k: k[:, :1], lambda k: k[:, 1:])]
    e11 = lin.ntt_blocks(m[:2816]).take(B.copy_entries + 255 - 2 * (B.copy_entries % 256)) - cx.ct(B.copies)
    both = cx.signs(B.sources).linear(sums, lanes(sums.transposed), 2 * LINES)
    e12, entries = products(cx, B.left[:LINES], B.right[:LINES], both[:LINES], both[LINES:])
    phi, ext = cx.ct(cover.at), np.array([ext_weights(j) for j in range(4, 430)])
    e13 = concat([m.take(np.tile(span(2816, 2944), NA)) - test.masks(3072, 3200),
                  lin.ssum([by(phi, np.full(426, b)).scale(np.tile(ext[:, b], NA)) for b in range(3)]) - by(phi, span(3, 429))])
    adjacent = lambda x: lambda: [Ands(cx, x[d + 1], x[d]) for d in range(0, len(x), 2)]
    e14, took = cx.entry((12, 23, adjacent(U)), (2, 22, adjacent(C)))
    t3, t9, t10, t11, t12, t13, t14 = yield from opens(cx.ct(ends[0]) - cx.ct(ends[1]), m1.take(np.tile(span(3), 982)) - key.masks(3, 6),
                                                       m - prod.masks(0, None), e11, e12, e13, e14)
    d = t3.reshape(-1, 3)[np.argsort(later)]
    for r in rows.values():
        r.d[:, 1:], d = d[:r.d[:, 1:].size // 3].reshape(r.d[:, 1:].shape), d[r.d[:, 1:].size // 3:]
    pU, pC = took(t14)
    twice = lambda xs: [by(x, np.minimum(span(13), 11)) for x in xs]
    less = [Less(cx, twice(U), twice(pU), np.tile(ps.th, NA)), Less(cx, C, pC, np.full(2 * NA, P))]
    mono = {1 << k: C[37 + k] for k in range(7)} | {6: pC[19], 24: pC[20], 96: pC[21]}

    def with_ands(head, sets=()):
        """A round with these entries, then entry 21 and entry 22."""
        e21, merged = cx.entry(*[(x.m // NA, len(x.segs) - 1, x.step) for x in less])
        more = [cx.entry((2, len(sets), lambda: [Ands(cx, mono[x], mono[y]) for x, y in sets]))] if sets else []
        got = yield from opens(*head, e21, *[e for e, _ in more])
        for x, r in zip(less, merged(got[len(head)])):
            x.take(r)
        for _, f in more:
            mono.update({x | y: r for (x, y), r in zip(sets, f(got[-1])[0])})
        return got

    # Round 5
    carried = [km + m1.take(np.full(2946, c)).scale(t10) for c, km in enumerate(prod.formulas[2:])]
    e17 = interleave3(*f_product(carried, [3 * span(982) + b for b in range(3)])) - m2 - key.masks(6, 9)
    out, mask = B.left[LINES:], B.right[LINES:]
    e18 = entries(t12).linear(grid.mixer, lanes(grid.mixer_transposed), grid.COORDINATES) - cx.ct(mask)
    first, second = onehot_rounds()
    t17, t18 = (yield from with_ands([e17, e18], first))[:2]
    # Rounds 6 to 9
    x = (cx.ct(out).scale(t18) + cx.pair(out, mask)).scale(cx.inv_root(out))
    t19 = (yield from with_ands([lin.ntt_blocks(x) - test.masks(0, 2816)], second))[0]
    tc = t11[B.copy_number.ravel()]
    u = cx.ct(B.copy_of).scale(t19) + test.masks(0, 2816).scale(tc) + cx.pair(test.at[:, :2816], B.copy_of) + mul(t19, tc)
    u = lin.ssum([by(u, span(256 * b, 256 * b + 256)).scale(ps.g[b >= 5]) for b in range(11)])
    t20 = (yield from with_ands([u - test.masks(2816, 3072)]))[0]
    for _ in (8, 9):
        yield from with_ands([])
    # Rounds 10 and 11
    below = (yield from opens(less[1].result))[0].reshape(NA, 2)
    if (below > 1).any():
        raise Abort("C7", "an opened bit is not 0 or 1")
    live = np.flatnonzero(below.any(axis=1))
    chosen = 2 * live + below.argmax(axis=1)[live]
    E = lin.ssum([by(less[0].result, [i]).scale(2**min(31 + i, 42)) for i in range(13)] + [by(V, [i]) for i in range(4)])
    monos = concat([Expr.public(np.ones(2 * NA))] + [mono[s] for s in range(1, 128)]).take(chosen[:, None] + 2 * NA * span(128))
    e, cells = yield from opens(E.take(live) + number(C).take(chosen) - cx.ct(test.at[live, 3200]), lin.dense_blocks(monos, MOEBIUS) - cx.ct(cell.at[live]))
    return dict(keyrows=key, test=test, cell=cell, digits=rows["digit"], cover=cover, m=m, m1=m1, m2=m2, live=live,
                ties=dict(k9=t9, k17=t17, t13=t13, t19=t19, t20=t20, e=dict(zip(live, e)), cell=dict(zip(live, cells.reshape(-1, 120)))))
