"""Search for two-level proof shapes with 132 bits in every round.

    python3 search.py NB ROWS HIDING BLOCKS LEAVES [open]

lists the shapes with the fewest verifier calls, for at most LEAVES leaves at
the first level. With no arguments it prints the searches that the page quotes.
"""
import sys
from functools import lru_cache
from math import ceil, log2

from model import Shape, elements, johnson, listed, log2_binomial, object_bytes, statement, step

BITS, SEED_BITS, GRIND = 132, 133, 21


def open_level(n, D, t):
    """Grinding bits that an unpinned level needs, or None."""
    best = 0
    for M in (1 << e for e in range(2, 11)):
        A, L, B = johnson(n, D, M)
        if A <= n and 192 - log2(B + L * 2 ** 31) >= BITS:
            best = max(best, -t * log2((A - 1) / n))
    g = max(0, ceil(BITS - best))
    return g if g <= GRIND else None


def fewest(D, leaves, most=1024):
    """For each depth, the fewest queries that reach the target: (d, t, g)."""
    for d in range(6, 17):
        for t in range(8, min(most, leaves >> d) + 1):
            g = open_level(t << d, D, t) if t << d >= D + 3 else None
            if g is not None:
                yield d, t, g
                break


@lru_cache(None)
def threshold(n, k, w, seeds):
    """The least threshold at which the seeds' error is below 2^-133."""
    def bits(A):
        return (seeds * (64 - log2(w)) + log2_binomial(A - seeds, k + seeds - 1)
                - log2_binomial(n, k + 2 * seeds - 1))
    lo, hi = k + 3 * seeds - 2, n
    if lo > n or bits(n) < SEED_BITS:
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if bits(mid) >= SEED_BITS else (mid + 1, hi)
    return lo


def pinned_levels(dim, k, leaves):
    """Pinned last levels: for each depth and number of queries, the fewest seeds."""
    for d in range(7, 16):
        for t in range(8, min(48, leaves >> d) + 1):
            n = t << d
            for mm in (m for m in range(1, 7) if dim % (1 << m) == 0):
                for seeds in range(8, 200):
                    A = threshold(n, dim, 3 << k, seeds)
                    if A is None:
                        continue
                    g = ceil(BITS + t * log2((max(A, dim + (3 << mm) + seeds - 2) - 1) / n))
                    if g <= GRIND:
                        yield f"{d},{t},{max(g, 0)}/{seeds},{A},{mm}"
                        break


def search(nb, rows, zk, blocks, leaves, pinned=True, last_words=None):
    """Shapes in order of verifier calls, then bytes. last_words bounds the last table."""
    k0 = 7 if rows > 64 else 6
    dim0, found = blocks << (8 - k0), []
    last_words = last_words or 12 << 20
    for k1 in (3, 4, 5):
        if dim0 % (1 << k1):
            continue
        dim, room = dim0 >> k1, last_words // (3 << k1)
        last = (list(pinned_levels(dim, k1, room)) if pinned
                else [f"{d},{t},{g}" for d, t, g in fewest(dim - 1, room)])
        for d, t, g in fewest(dim0 - 1, leaves, 64 if zk else 1024):
            for tail in last:
                s = Shape(f"{nb},{rows},1,{zk},{8 * zk},1,{dim},{k0},{d},{t},{g},{k1},{tail}")
                if all(s.conditions().values()):
                    found.append(s)
    return sorted(found, key=lambda s: (s.calls(), s.words()))


def table(s):
    return s.n[-1] * (3 << s.k[-1])


def show(label, s, ib=None, nb=None):
    size = f", object {object_bytes(s, ib, nb)}" if ib else ""
    print(f"  {label}: {s.text}\n    room {s.room()}, proof {8 * s.words()}{size},"
          f" calls {s.calls()}, bits {s.worst():.2f}")


def fit(nb, rows, zk, need, leaves, pinned, last_words, grain=32):
    """The best shape whose room holds need(shape) calls."""
    blocks = grain
    while True:
        best = search(nb, rows, zk, blocks, leaves, pinned, last_words)[:1]
        if best and best[0].room() >= need(best[0]):
            return best[0]
        want = need(best[0]) + 64 * zk + 1 if best else blocks + grain
        blocks = max(blocks + grain, -(-want // grain) * grain)


def main():
    S = listed()
    print("The best shapes at the blocks, leaves and last table of the two-level shapes in use")
    for name in ("C_S", "C_L", "RF_S", "fast", "B", "D", "A", "S"):
        s, ib, nb = S[name]
        best = search(s.nb, s.R, s.zk, s.blocks(), s.n[0], True, table(s))[0]
        print(f"  {name}: in use {s.calls()} calls, {8 * s.words()} bytes;"
              f" best {best.calls()}, {8 * best.words()} ({best.text})")

    print("\nWithout the pin: up to a tenth more leaves where the room grows, and a last table up to twice as large")
    c, a, seal, d = (S[n][0] for n in ("C_S", "A", "S", "D"))
    same = search(12, 52, 1, c.blocks(), c.n[0], False, 2 * table(c))[0]
    show("C_S at the same room", same, 4, 12)
    own = fit(12, 52, 1, lambda s: s.calls() + statement(44) + step(1, 44, 1) + 616,
              c.n[0] * 11 // 10, False, 2 * table(c))
    show("C_S with room for its own verifier and 616 calls", own, 4, 12)
    d2 = search(14, 106, 0, d.blocks(), d.n[0], False, 2 * table(d))[0]
    show("D at the same room", d2, 5, 17)
    a2 = fit(12, 52, 1, lambda s: d2.calls() + statement(55) + step(1, 55, 1), a.n[0] * 11 // 10, False, 2 * table(a))
    show("A over that D", a2, 5, 17)
    s2 = fit(12, 52, 0, lambda s: a2.calls() + statement(55) + step(1, 56, 0), seal.n[0] * 11 // 10, False, 2 * table(seal))
    show("S over that A", s2, 6, 17)
    for label, new, old, ib, nb in (("wallet proof", own, c, 4, 12), ("block proof", s2, seal, 6, 17)):
        print(f"  the {label} grows by {100 * (object_bytes(new, ib, nb) / object_bytes(old, ib, nb) - 1):.0f}%")

    print("\nSection E.2: a wallet proof with no child, and the cheapest child")
    alone = fit(10, 52, 1, lambda s: 620, 42 << 12, True, table(c))
    show("620 calls, no child, at the cell design's leaves", alone)
    for leaves in (c.n[0], 1 << 20, 1 << 21):
        kid = search(12, 52, 0, c.blocks(), leaves, True)[0]
        show(f"a plain child of {c.blocks()} blocks, at most {leaves} leaves", kid, 4, 12)
        print(f"    it costs its parent {kid.calls() + statement(44) + step(1, 44, 1)} calls")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for s in search(*map(int, sys.argv[1:6]), "open" not in sys.argv)[:10]:
            show("found", s)
    else:
        main()
