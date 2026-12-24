"""The adder of the stateless signer for four parties, on a plan (proofs/stateless-four.md, section 3, and specs/nunatak-stateless.md, section 7).

A wire holds one bit for each coordinate, in two halves. The dealer deals the carries of a = I_A + I_B, the monomials of each digit and the products on masks.
The plan "turn" takes the digits in turn, and the plan "pairs" joins neighbouring digits and then the groups.
"""
from itertools import combinations

from _four_proof import *

SHAPES = {("turn", "nonces"): (17, 3, (2, 3, 3, 3, 3, 3), ((0, 1), (6, 2), (7, 3), (8, 4), (9, 5))), ("turn", "attempts"): (15, 4, (3,) * 5, ((0, 1), (5, 2), (6, 3), (7, 4))),
          ("pairs", "nonces"): (17, 3, (2, 3, 3, 3, 3, 3), ((0, 1), (2, 3), (4, 5), (6, 7, 8))), ("pairs", "attempts"): (15, 4, (3,) * 5, ((0, 1), (2, 3), (5, 6, 4)))}


def bits(count, size, *label): return np.unpackbits(np.frombuffer(flow((count * size + 7) // 8, *label), np.uint8))[:count * size].reshape(count, size)
def planes(v, count): return [((v >> i) & 1).astype(np.uint8) for i in range(count)]
def number(ps): return sum(p.astype(np.int64) << i for i, p in enumerate(ps))
def join(ps): return np.packbits(np.concatenate(ps)).tobytes() if len(ps) else b""
def read(x, count, size): return list(np.unpackbits(np.frombuffer(x, np.uint8))[:count * size].reshape(count, size))


@lru_cache(maxsize=None)
def normal(u):
    """The coefficients of G and of P in the monomials of a digit of u places, for each value of the digit of r."""
    t = np.add.outer(np.arange(1 << u), np.arange(1 << u))
    out = {"G": (t >> u).astype(np.uint8), "P": (t == (1 << u) - 1).astype(np.uint8)}
    for c in out.values():
        for j in range(u):
            for s in range(1 << u):
                if s >> j & 1:
                    c[:, s] ^= c[:, s ^ 1 << j]
    return out


class Plan:
    """deals[r] lists (x, y, z, l) with x = y z + l, where y and z name a wire for each half. opens[r] lists the values that open in round r, each under the mask ("m", value)."""

    def __init__(p, b, top, digits, nodes):
        p.b, p.top, p.digits, p.nodes, p.start, n = b, top, digits, nodes, np.cumsum((0,) + digits), len(digits)
        both, when, need = lambda w: (w, w), {}, {n + len(nodes) - 1: False}
        deal = [(("k", i + 1), (("a", i), ("k", i)), (("k", i), ("a", i)), ("k", i)) for i in range(b + top - 1)]
        deal += [(p.mono(d, s), both(p.mono(d, s & -s)), both(p.mono(d, s & s - 1)), None) for d, u in enumerate(digits) for s in range(1, 1 << u) if s & s - 1]
        deal += [(p.pre(i), both(("a", b + i - 1)), both(p.pre(i - 1)), None) for i in range(2, top)]
        for k, kids in enumerate(nodes):
            when[n + k] = 1 + max(when.get(c, 0) for c in kids)
        for k in reversed(range(len(nodes))):
            need.update({c: i > 0 or need[n + k] for i, c in enumerate(nodes[k])})
        p.E = when[n + len(nodes) - 1] + 1
        p.deals, p.opens, p.lists, made = {r: [] for r in range(p.E + 1)}, {r: [] for r in range(p.E + 2)}, {}, set()
        p.deals[0] = deal
        for k, kids in enumerate(nodes):
            order = [("G", c) for c in kids[:-1]] + [("P", c) for c in kids if need[c]]
            p.opens[when[n + k]] += order
            p.lists["G", n + k] = [[("G", c)] + [("P", x) for x in kids[i + 1:]] for i, c in enumerate(kids[:-1])]
            p.lists["P", n + k] = [[("P", c) for c in kids]] if need[n + k] else []
            for T in p.lists["G", n + k] + p.lists["P", n + k]:
                for S in (S for m in range(2, len(T) + 1) for S in combinations(T, m) if S not in made):
                    made.add(S)
                    p.deals[when[n + k]].append((p.masks(S), both(p.masks(S[:-1])), both(p.masks(S[-1:])), None))
        p.carry = ("G", n + len(nodes) - 1)
        p.opens[p.E], p.opens[p.E + 1] = [p.carry], [("s", i) for i in range(top)]
        p.deals[p.E] = [(("t", i), both(p.pre(i)), both(("m", p.carry)), None) for i in range(1, top)]
        p.dealt, p.opened = [x for r in p.deals.values() for x in r], [o for r in p.opens.values() for o in r]

    def mono(p, d, s): return ("a", int(p.start[d]) + s.bit_length() - 1) if not s & s - 1 else ("mono", d, s)
    def pre(p, i): return ("a", p.b) if i == 1 else ("pre", i)
    def masks(p, S): return ("m", S[0]) if len(S) == 1 else ("mm", S)

    def value(p, o, r, e):
        """The value o as a constant and a list of wires with coefficients, which follow from r and the opened bits e."""
        kind, c = o
        one = np.ones(len(r), np.uint8)
        if kind == "s":
            return (e[p.carry], [(("a", p.b), one), (("m", p.carry), one)]) if c == 0 else (0 * one, [(("a", p.b + c), one), (p.pre(c), e[p.carry]), (("t", c), one)])
        if c < len(p.digits):
            co = normal(p.digits[c])[kind][r >> p.start[c] & (1 << p.digits[c]) - 1]
            return co[:, 0], [(p.mono(c, s), co[:, s]) for s in range(1, 1 << p.digits[c])]
        const, terms = p.value(("G", p.nodes[c - len(p.digits)][-1]), r, e) if kind == "G" else (0 * one, [])
        for T in p.lists[o]:
            times = lambda S: functools.reduce(np.bitwise_and, [e[t] for t in T if t not in S], one)
            const, terms = const ^ times(()), terms + [(p.masks(S), times(S)) for m in range(1, len(T) + 1) for S in combinations(T, m)]
        return const, terms

    def wires(p, o):
        zero = np.zeros(1, np.uint8)
        return [w for w, _ in p.value(o, np.zeros(1, np.int64), {t: zero for t in p.opened})[1]]

    def share(p, eps, o, h, r, e):
        const, terms = p.value(o, r, e)
        return functools.reduce(np.bitwise_xor, [h[w] & co for w, co in terms], h["m", o] ^ (const if eps == 1 else 0))

    def grow(p, h, x, v, index):
        """Files the half v of a dealt wire. The half of a carry gives that of a bit of a."""
        h[x] = v
        if x[0] == "k":
            h["a", x[1]] = index[x[1]] ^ v

    # the tables of the relations, for one verifier or for the prover
    def dealer_side(p, eps, h):
        """The factors and the linear part that the half eps gives in the relations on dealt values."""
        i = eps - 1
        f = [h[w] for _, y, z, _ in p.dealt for w in ((y[0], z[0]) if eps == 1 else (z[1], y[1]))]
        return f, [h[y[i]] & h[z[i]] ^ h[x] ^ (h[l] if l else 0) for x, y, z, l in p.dealt]

    def halves_side(p, h): return [h[w] for o in p.opened for w in p.spans[o]], [h["m", o] for o in p.opened]

    def public_side(p, eps, said, r, e):
        vs = [p.value(o, r, e) for o in p.opened]
        return [co for _, terms in vs for _, co in terms], [said[o] ^ (const if eps == 1 else 0) for o, (const, _) in zip(p.opened, vs)]


PLANS = {k: Plan(*v) for k, v in SHAPES.items()}
for p in PLANS.values():
    p.spans = {o: p.wires(o) for o in p.opened}
    p.shape = {"dealer": [2] * len(p.dealt), "evaluator": [len(p.spans[o]) for o in p.opened]}
