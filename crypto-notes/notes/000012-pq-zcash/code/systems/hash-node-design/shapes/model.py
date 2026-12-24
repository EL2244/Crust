"""A proof shape's conditions, length, verifier calls and round errors.

A shape is the parameter string of ../../../shared/cell-prototype/prover. The
conditions, lengths and errors are those of Theorem I in Appendix G of the
standard-parts design. run.sh compares lengths and calls with the prover's.
"""
from functools import lru_cache
from math import ceil, comb, lgamma, log, log2, sqrt

Q = 2.0 ** 192


def lg(x):
    return (x - 1).bit_length()


def absorb(words):
    """Hash calls to absorb a message: steps of at most 124 words after the state."""
    full, rest = divmod(words, 124)
    return 16 * full + (ceil((rest + 4) / 8) if rest else 0)


def squeeze(words):
    """Further output blocks, beyond the four words of the state."""
    return ceil(max(0, words - 4) / 8)


def log2_binomial(n, k):
    """A fast approximation, for the search only."""
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def johnson(n, D, M):
    """Agreement, list size and bad challenges at an unpinned level."""
    A = ceil(sqrt(n * D) * (1 + 1 / (2 * M)))
    return A, n * (A - D) / (A * A - n * D), 8 / 3 * n * n * (M + 0.5) ** 3 / D


@lru_cache(None)
def best_M(n, D, t, g, folds=0):
    """The M in 4..1024 that minimizes the worse of queries and folds, or, if
    folds > 0, the sum of the query round and that many folding rounds."""
    def cost(M):
        A, L, B = johnson(n, D, M)
        if A > n:
            return 1.0
        query, fold = 2.0 ** -g * ((A - 1) / n) ** t, (B + 2 * L) / Q
        return query + folds * fold if folds else max(query, fold)
    return min(range(4, 1025), key=cost)


class Shape:
    def __init__(s, text, e=0):
        """e is the log size of the region, for a shape with the ML-DSA lanes."""
        s.text = text.partition("@")[0]
        head, _, pin = s.text.partition("/")
        v = [int(x) for x in head.split(",")]
        s.nb, s.R, s.Ln, s.zk, s.ns, _, s.dim = v[:7]
        s.k, s.d, s.t, s.g = (v[7 + i::4] for i in range(4))
        s.J, s.ng, s.wide, s.e = len(s.k) - 1, s.nb + 2, s.k[0] == 7, e
        s.ex = max(0, e - s.ng)
        s.m = [s.nb + 8 - sum(s.k[:l + 1]) for l in range(s.J + 1)]
        s.n = [t << d for t, d in zip(s.t, s.d)]
        s.D = [(s.dim << (m - s.m[-1])) - 1 for m in s.m]
        s.pinned = bool(pin)
        if pin:
            s.seeds, s.A, s.mm = (int(x) for x in pin.split(","))
            s.w, s.K2 = 3 << s.k[-1], s.dim + (3 << s.mm) - 1
            s.mp = max(s.m[-1], lg(max(s.dim + s.seeds - 1, s.K2)))

    def blocks(s):
        return (s.D[0] + 1) >> (8 - s.k[0])

    def room(s):
        """Hash calls available: the blocks less the masks and the public block."""
        return s.blocks() - s.mask_blocks() - 1

    def mask_blocks(s):
        return (256 >> (8 - s.k[0])) if s.zk else 0

    def conditions(s):
        """Theorem I's conditions that read only the shape, by name."""
        c = {
            "3 <= k0 <= 7, nb in range": 3 <= s.k[0] <= 7 and max(6, s.k[0] + 1) <= s.nb <= 19,
            "lanes, later folds, leaf in one chunk":
                s.Ln in (1, 2) and max(s.k[1:]) <= 5 and s.R + 11 * s.zk < 128,
            "final dimension, salt": 2 <= s.dim <= 1 << s.m[-1] and s.ns == 8 * s.zk,
            "domains and grinding": all(
                D + 3 <= n < 1 << 28 and g <= 28 and 4 <= d <= 24 and 2 <= t <= 1024
                for n, D, g, d, t in zip(s.n, s.D, s.g, s.d, s.t)),
        }
        if s.zk:
            c["hiding: rows, queries, grinding"] = (
                s.R >= 16 and s.t[0] <= 64 and max(s.g) <= 24 and not s.wide)
            c["hiding: room for pads"] = s.nb + s.Ln + s.k[0] <= 22
            c["hiding: masks"] = s.D[0] >= 255 and (166 >> (8 - s.k[0])) + 1 < s.R
        if s.pinned:
            c["pin: A >= k + 3r + 1"] = s.J > 0 and s.A >= s.dim + 3 * s.seeds - 2
            c["pin: final vector"] = s.dim % (1 << s.mm) == 0 and s.mm < s.m[-1]
            c["pin: index space"] = s.mp <= s.m[-1] + 1 and max(s.A, 1 << s.mp) <= s.n[-1]
        if s.e:
            c["region"] = 6 <= s.e <= 20 and s.k[0] == 6 and s.R >= 48
            c["region: first-level queries"] = (
                s.t[0] <= min(63, 121 - 2 * (2 * s.nb + s.Ln + s.k[0])))
        if s.wide:
            c["wide: tiles"] = s.nb >= 12 and s.blocks() % 2048 == 0
            c["wide: first level"] = (s.n[0] <= 1 << 19 and 6 <= s.d[0] <= 12 and s.R == 106
                                      and (s.D[0] + 1) >> s.d[0] <= 1024)
        return c

    def leaf(s, l):
        return 3 << s.k[l] if l else s.R + 11 * s.zk

    def words(s):
        n = 4 + s.zk * (s.R + 10)
        if s.e:
            n += 15 * s.e + 30 + 24 * (4 + s.ex) + 18 * (s.e - s.ex) + 27 + 6 * s.nb
        if s.wide:
            n += 6 * (s.nb + 5) + 21 + 2295 + 9 * (s.nb + 4) + 3 * (5 + 2 * s.Ln)
        else:
            n += 189 + 6 * (s.nb + 8) + 6 * s.zk + 3 * (4 + 2 * s.Ln)
        n += 6 * 8 + 3 * s.zk + 192 + 6 * s.k[0] + 6 * s.zk
        for l in range(s.J + 1):
            n += 1 + s.t[l] * (s.leaf(l) + 4 * s.d[l])
            if l < s.J:
                to_pin = s.pinned and l + 1 == s.J
                n += 4 + (s.dim + s.seeds - 1 if to_pin else 3) + 6 * s.k[l + 1]
            elif s.pinned:
                n += 3 * (s.dim >> s.mm) + s.K2 + 6 * (lg(s.w) + s.mp)
            else:
                n += 3 * s.dim + 6 * s.m[l]
        return n

    def calls(s):
        """Hash calls of the verifier, for a shape without a region."""
        n = 1 + absorb(8) + absorb(4 + s.zk * (s.R + 10))
        if s.wide:
            n += (3 + 2 * (s.nb + 5) + absorb(21) + absorb(2295) + 2 * (s.nb + 4)
                  + absorb(3 * (5 + 2 * s.Ln)))
        else:
            n += absorb(189) + 2 * (s.nb + 8) + 2 * s.zk + absorb(3 * (4 + 2 * s.Ln))
        n += 16 + s.zk + absorb(192) + 1 + 2 * s.k[0] + 2 * s.zk
        for l in range(s.J + 1):
            if l < s.J:
                to_pin = s.pinned and l + 1 == s.J
                n += 1 + (squeeze(2 * s.seeds) if to_pin else 0) + 2 * s.k[l + 1]
                sent = s.dim + s.seeds - 1 if to_pin else 3
            elif s.pinned:
                n += 2 * s.mm + absorb(3 * (s.dim >> s.mm)) + 2 * (lg(s.w) + s.mp - s.mm)
                sent = s.K2
            else:
                n += 2 * s.m[l]
                sent = 3 * s.dim
            n += absorb(sent + 1) + squeeze(ceil((s.g[l] + s.t[l] * s.d[l]) / 64) + 3)
            n += s.t[l] * (s.leaf(l) // 8 + 1 + s.d[l]) + ceil(s.t[l] / 16) - 1
        return n

    def errors(s, for_sum=False):
        """The error of every round: name -> (error of one round, number of rounds)."""
        folds = [s.k[l] + s.zk * (l == 0) for l in range(s.J + 1 - s.pinned)]
        lv = [johnson(s.n[l], s.D[l], best_M(s.n[l], s.D[l], s.t[l], s.g[l], f * for_sum))
              for l, f in enumerate(folds)]
        L = [x[1] for x in lv] + [1, 1]
        glue = (s.Ln + 2) << s.ng
        if s.wide:
            front = {"W0": (max(2 ** (3 * (s.nb - 5)) + 2 ** 13, glue), 1), "W1": (2, s.nb + 5),
                     "W2": (7, 1), "W3": (765, 1), "W4": (3, s.nb + 4), "W5": (3 * s.Ln + 6, 1)}
        elif s.e:
            front = {"rho": (2 ** s.e, 1), "X1": (5, s.e), "X2": (16, 1), "X3": (8, s.e),
                     "last X3": (8 + ((s.Ln + 2) << max(0, s.ng - s.e)), 1),
                     "N1": (126, 1), "N2": (8, s.nb + 8), "N4": (3 * s.Ln + 14, 1)}
        else:
            front = {"rho": (glue, 1), "N1": (126, 1), "N2": (2, s.nb + 8), "N4": (3 * s.Ln + 5, 1)}
        front.update({"L1": (2, 8 + (s.nb if s.e else 0)), "L3": (2 ** 31, 1)})
        if s.zk:
            front.update({"N3": (2, 1), "L2": (1, 1)})
        err = {name: (L[0] * x / Q, count) for name, (x, count) in front.items()}
        for l, (A, _, B) in enumerate(lv):
            err[f"fold {l}"] = ((B * Q / (Q - 1) + 2 * L[l]) / Q, folds[l])
            err[f"queries {l}"] = (2.0 ** -s.g[l] * (
                ((A - 1) / s.n[l]) ** s.t[l] + (s.t[l] + 1) * L[l + 1] / Q), 1)
            if l + 1 < len(lv):
                err[f"point {l}"] = (L[l + 1] * (L[l + 1] - 1) / 2 * 2 ** s.m[l] / Q, 1)
        if s.pinned:
            n, k, p, t = s.n[-1], s.dim, s.seeds, s.t[-1]
            err["seeds"] = (2.0 ** -min(s.seed_bits(), 1000), 1)
            err["pinned point"] = ((p - 1 + (k >> s.mm)) / (1 - 2.0 ** -64) / Q, 1)
            err[f"queries {s.J}"] = (2.0 ** -s.g[-1] * (
                ((max(s.A, s.K2 + p - 1) - 1) / n) ** t + t / Q), 1)
            err["last folds"] = (2 / Q, s.k[-1] + lg(s.w) + s.mp)
        else:
            err["last folds"] = (2 / Q, s.m[-1])
        return err

    def seed_bits(s):
        """The seeds' error in Theorem A of the pinned last level, with exact binomials."""
        n, k, p = s.n[-1], s.dim, s.seeds
        return (p * (64 - log2(s.w)) + log2(comb(s.A - p, k + p - 1))
                - log2(comb(n, k + 2 * p - 1)))

    def worst(s):
        return -log2(max(e for e, _ in s.errors().values()))

    def total(s):
        """Bits of the sum over all rounds, each counted as often as it occurs."""
        return -log2(sum(e * c for e, c in s.errors(True).values()))

    def code_bits(s):
        """Shape::bits of the prover, which tries only M = 4, 8, .., 1024."""
        out = []
        for l in range(s.J + 1):
            n, D, t, g = s.n[l], s.D[l], s.t[l], s.g[l]
            if s.pinned and l == s.J:
                out += [g - t * log2((max(s.A, s.K2 + s.seeds - 1) - 1) / n), s.seed_bits()]
                continue
            best = 0
            for M in (1 << e for e in range(2, 11)):
                A, L, B = johnson(n, D, M)
                front = 2.0 ** max(31, 3 * (s.nb - 5) * s.wide) if l == 0 else L * 2 ** s.m[l - 1]
                best = max(best, min(g - t * log2((A - 1) / n), 192 - log2(B + L * front)))
            out.append(best)
        return min(out)


def elements(ib, nb):
    """Field elements in an accumulator: rows, blocks, words, slots, ids and the value."""
    return max(nb + 2, 14) + nb + 8 + 5 + ib + 1


def object_bytes(shape, ib, nb):
    """An object on the wire: id (1), rank (2), accumulator and proof."""
    return 3 + 24 * elements(ib, nb) + 8 * shape.words()


def keyed(words):
    """Hash calls of keyed_hash on whole words."""
    return ceil(words / 8) + ceil(words / 128) - 1


def statement(elems):
    """Calls for St = KH_agg([id, rank], reg, root, acc)."""
    return keyed(10 + 3 * elems)


def step(children, elems, hiding):
    """Calls that a step adds to its children's verifiers and statements (Section A.1)."""
    rounds, claims = elems - 1, 11 * children
    n = 1 + 2 * rounds + statement(elems)
    if hiding:  # The pads' two hashes, (T', k', d') in the transcript, and the trapdoor.
        return n + keyed(3 * rounds) + keyed(12) + absorb(claims + 19) + 1
    return n + absorb(claims)


def listed():
    """The shapes of shapes.txt: name -> (shape, id bits, block bits)."""
    import os
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "shapes.txt")
    rows = (line.split() for line in open(path) if not line.startswith("#"))
    return {name: (Shape(text), int(ib), int(nb)) for name, ib, nb, text in rows}
