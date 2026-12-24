"""Resharing onto new seeds: what the labels of the masks of step R1 must read (proofs/stateless-keygen.md, sections 4 and 6).

Run: python3 attacks-stateless-reshare-masks.py   (one to two minutes)
Part 1 is a rank test on the values of R1 and R2 alone. Part 2 plays parties at full size, and _stateless_reshare.py says what is real and what is ideal there.
Sizes are written (N, f, N', f').
"""
from itertools import product

from _stateless_reshare import *

P = 10007


def fixed(N, f, C, moves, shared):
    """One coefficient over F_10007. Unknowns are the coefficients of each sharing. Rows are what f old cheaters at C and the new cheaters of each move see,
    with all points of R2. True if the rows fix the value s at 0. With shared, all moves take the same masks."""
    count = [1]      # column 0 is s

    def sharing(degree, first=None):
        cols = ([] if first is None else [first]) + list(range(count[0], count[0] + degree + (first is None)))
        count[0] = cols[-1] + 1
        return lambda x, w=1: [(c, w * pow(x, e, P)) for e, c in enumerate(cols)]
    s, rows, masks_ = sharing(f, 0), [], None
    rows += [s(c) for c in C]
    for D in moves:
        masks_ = masks_ if shared and masks_ else [sharing(f) for _ in range(f)]
        point = lambda i, j: s(i) + [t for e, r in enumerate(masks_, 1) for t in r(i, pow(j, e, P))]
        new = sharing(f)
        rows += [r(c) for r in masks_ for c in C] + [point(i, j) for i in range(1, N + 1) for j in D]
        rows += [new(j) for j in D] + [point(0, k) + new(k, -1) for k in range(1, N + 1)]
    M = np.zeros((len(rows), count[0]), np.int64)
    for a, row in enumerate(rows):
        for c, v in row:
            M[a, c] = (M[a, c] + v) % P
    for c in range(count[0] - 1, 0, -1):      # all other unknowns go first
        at = np.flatnonzero(M[:, c])
        if len(at):
            pivot = M[at[0]] * pow(int(M[at[0], c]), -1, P) % P
            M[at] = (M[at] - M[at, c][:, None] * pivot) % P
    return bool(M[:, 0].any())


print("1. Rank test, on all sets of f' corrupt new places, with N = N' and f = f'")
for N, f in ((4, 1), (7, 2), (10, 3)):
    C, every = range(N - f + 1, N + 1), list(combinations(range(1, N + 1), f))
    pairs = list(product(every, repeat=2))
    once, fresh, shared = (sum(fixed(N, f, C, m, sh) for m in ms) for ms, sh in (([[D] for D in every], True), (pairs, False), (pairs, True)))
    print(f"N' = {N}, f' = {f}: s1 is fixed by one resharing in {once} of {len(every)} cases, and by two in {fresh} of {len(pairs)};"
          f" with masks that do not read the purpose, by two in {shared} of {len(pairs)}, where {len(every)} pairs have equal sets", flush=True)
    if (once, fresh, shared) != (0, 0, len(pairs) - len(every)):
        sys.exit("unexpected result")


def twice(net, N, f, M, g):
    """Two purposes move one key, each with f' corrupt places, and one corrupt point differs. The first move ends. The cheaters join their values of R1."""
    A, B = pair(net, N, f, M, g)
    B.send(), B.move(B.list, B.sigs)
    D = Com(net, M, g, range(M - g, M), old=A).greet()
    D.approve(), D.send()
    seen = lambda: {K.x(c): K.P[c].valued(K.moves[c]) for K in (B, D) for c in K.C}
    return the_key(net, B.p, lambda: net.read(list(seen().items()), 0), A, B, D)


def upgrade(net, N, f, M, g):
    """The old parties are asked for their items of R1 before and after a change of their version. Each guess of a coefficient of s1 gives the share of an old party i,
    then, with the points of the corrupt newcomers, both points for an honest newcomer j, and so the XOR of the two masked items.
    The move rests on this XOR and on the nine values of a coefficient, so it has no run on forms."""
    A, B = pair(net, N, f, M, g)
    B.send()
    before, B.moves = B.moves, {k: [] for k in B.all}
    for p in A.P.values():
        p.ver = 2
    B.send()

    def compute():
        fits, item = np.ones((9, net.width), bool), lambda moves, i, j: next(m for m in moves[j] if m["i"] == ("old", i))
        number = lambda box: np.frombuffer(box, np.uint8).reshape(-1, 3).astype(np.int64) @ np.array([1, 256, 65536])
        for i in A.good:
            known = [[(B.x(c), by_receiver(B, B.P[c], item(moves, i, c))) for c in B.C] for moves in (before, B.moves)]
            for j in B.good:
                seen = number(item(before, i, j)["item"]["box"]) ^ number(item(B.moves, i, j)["item"]["box"])
                for guess in range(-4, 5):
                    share = net.read([(0, np.full(net.width, guess % Q))] + own_shares(A), A.x(i))
                    u, v = (net.read([(0, share)] + pts, B.x(j)) for pts in known)
                    fits[guess + 4] &= (u ^ v) == seen
        counts.append(int((fits.sum(0) == 1).sum()))
        return fits.argmax(0) - 4
    return the_key(net, B.p, compute)


print("2. Parties at full size")
sizes = [(4, 1, 4, 1), (4, 1, 7, 2), (7, 2, 4, 1), (4, 1, 10, 3)]
table([("event", "two resharings of one key, at " + ", ".join(map(str, sizes)), ["masks purpose"], twice, sizes), ("control", "the same", [], twice, sizes)])
for kind, drop in (("event", ["masks version"]), ("control", [])):
    counts = []
    table([(kind, "two points under one pad across an upgrade, at " + ", ".join(map(str, sizes[:3])), drop, upgrade, sizes[:3])], ranks=False)
    print(f"        | coefficients of s1 on which one guess alone fits, of 1280: {', '.join(map(str, counts))}")
