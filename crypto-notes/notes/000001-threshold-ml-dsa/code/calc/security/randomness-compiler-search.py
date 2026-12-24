"""A search for the key of a seal, and why each sealed message needs its own domain (section 7 of security/randomness.md).

Run: python3 randomness-compiler-search.py
Models: the sealed form of _compiler.py with short tags. Party 0 is corrupt, party 2 is good and holds no piece of the key, and
R copies of party 1 seal a response on R branches that never open. Grover's search runs on a vector of amplitudes. A point is marked if the true hash G
at this point opens a sealed message, and a step costs two queries, one to open and one to erase. With one shared domain a
point is a key, and one value of G is tried on all R messages. With own domains a point is a branch and a key. The script
prints the exact chance of a marked point. It then measures this one vector 400 times, opens the message with the last query,
and signs a message that nobody approved.
The bound is the last term of Theorem 10, 4 D q / 2^bits at D = q.
"""
from math import asin, sin

from _compiler import *

M = b"approved"


def branches(seed, bits, R, drop):
    g = Game(seed, Form(Signer(helper=2), "seal", bits=bits, drop=drop))
    net = Net(g)
    P = {0: net.corrupt(0), 1: g.start(1), 2: g.start(2)}
    g.approve(M, 1, 2)
    net.begin(P, M)
    seen = net.session(P, until=1)
    twins, sealed = [g.copy(P[1]) for _ in range(R)], []
    seen = net.session(P, start=2, seen=seen)
    for p in twins:
        _, w, commitment = net.other()
        p.enter([commitment] + seen[1][1:])
        sealed.append((p.enter([w] + seen[2][1:]), net.challenge(M, [w] + seen[2][1:])[1]))
    return g, net, (rows(seen[3][1]), net.challenge(M, seen[2])[1]), sealed


def marks(g, net, sealed):
    """For each point the branch that it opens, or -1."""
    f, keys = g.form, [k.to_bytes(32, "little") for k in range(1 << g.form.bits)]
    want = [xor(out["box"][:16], HEAD) for out, _ in sealed]
    if f.keeps("own domain"):
        return np.array([b if f.pad(out["node"], net.S, 1, k, 16) == want[b] else -1 for b, (out, _) in enumerate(sealed) for k in keys])
    return np.array([want.index(x) if x in want else -1 for x in (f.pad(None, None, None, k, 16) for k in keys)])


def grover(marked, steps):
    a = np.full(len(marked), len(marked) ** -0.5)
    for _ in range(steps):
        a[marked] *= -1
        a = 2 * a.mean() - a
    return a * a


def play(seed, bits, R, drop, queries, runs=400):
    """The chance of a marked point, and the number of measurements that gave a forgery."""
    g, net, true, sealed = branches(seed, bits, R, drop)
    opens = marks(g, net, sealed)
    chance, won = grover(opens >= 0, queries // 2), 0
    for x in g.adversary.choice(len(opens), runs, p=chance / chance.sum()):
        if opens[x] >= 0:
            out, c = sealed[opens[x]]
            pad = g.form.pad(out["node"], net.S, 1, int(x % (1 << bits)).to_bytes(32, "little"), len(out["box"]))
            won += g.forges(quotient(*true, rows(unwrap(xor(out["box"], pad))[1]), c) + net.stores[0]["piece"])
    return chance[opens >= 0].sum(), won


formula = lambda bits, q, R=1: sin((2 * (q // 2) + 1) * asin((R / 2**bits) ** 0.5)) ** 2
for bits, q in ((12, 5), (14, 9), (14, 101)):
    one, won = play(0, bits, 1, (), q)
    bound = 4 * q * q / 2**bits
    print(f"tags of {bits} bits, {q} queries: the bound is {bound:.4f}; one message opens with chance {one:.4f} (formula {formula(bits, q):.4f}), and {won} of 400 measurements give a forgery", flush=True)
    assert abs(one - formula(bits, q)) < 1e-9 and one < bound
    for R in (4, 8, 32) if q < 20 else ():
        (own, few), (common, many) = play(R, bits, R, (), q), play(R, bits, R, "own domain", q)
        print(f"    R = {R}: own domains {own:.4f}, {few} of 400; one domain {common:.4f}, {common / one:.1f} times as often, {many} of 400, {common / bound:.2f} times the bound", flush=True)
        assert abs(own - one) < 1e-9 and (common > bound) == (R > 4)
for bits in (40, 128):
    q = 2 ** (bits // 2 - 6) + 1
    bound = 4 * q * q / 2**bits
    print(f"by the formula, tags of {bits} bits and 2^{bits // 2 - 6} + 1 queries: the bound is {bound / formula(bits, q):.2f} times the chance for one message;",
          f"the least R that passes the bound on one domain is {next(R for R in range(1, 99) if formula(bits, q, R) > bound)}")
