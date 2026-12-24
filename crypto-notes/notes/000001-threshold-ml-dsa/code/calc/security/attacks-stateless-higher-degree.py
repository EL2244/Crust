"""The dropped stateless form with values at a higher degree: one dealt mask meets two challenges (ideas/test-opened/stateless.md, "A higher degree").

Run: python3 attacks-stateless-higher-degree.py
The form, as far as the play needs it. N = 9 parties, f = 2 of them corrupt, hold shares of degree f of M secret factors modulo q. For the joint check of products, each party deals a mask over the
field of degree 16 from its private seed and the view V, and names the hash of its items in a header. The mask a is the sum of all dealings. The next view V' hashes V and all headers. The check folds
the factors in halves, by challenges r_1, r_2, ... hashed from V', to one value x. Under a last challenge r each party lists its point of the end (1 - r) a + r x.
The move: the coordinator asks again at V. Honest dealings repeat, and a corrupt dealer deals another mask, so V' and all challenges move while a moves by a known amount.
Ideal: links, tags, the values that the levels of the fold open (they are true, and the play does not read them) and the test of a dealing. Control: the challenges are hashed
from V, so they repeat. This is no mend, since a cheater then knows them before it deals. The seeds, the higher degree and the move down to degree f play no part.
"""
from _mldsa65 import *

PARTIES, F, E = range(1, 10), 2, 16
CORRUPT = (8, 9)
H = lambda *label: shake256(repr(label).encode(), 32)
draw = lambda shape, *label: np.random.default_rng(list(H(*label))).integers(0, Q, shape)
ONE = np.eye(1, E, dtype=np.int64)[0]


def times(a, b):
    """The product modulo Z^16 - 5."""
    c = sum(np.append(np.append(np.zeros(i, np.int64), a[i] * b % Q), np.zeros(E - i, np.int64)) for i in range(E))
    return (c[:E] + 5 * c[E:]) % Q


def weights(view, m):
    """The weight of each factor in r x, and that of the mask."""
    w = [ONE]
    for level in range(m.bit_length() - 1):
        r = draw(E, "challenge", view, level)
        w = [times(x, y) for y in ((ONE - r) % Q, r) for x in w]
    r = draw(E, "challenge", view, "last")
    return np.array([times(r, x) for x in w]), (ONE - r) % Q


def dealing(seed, view):
    """The points of a mask of degree f, for 0 and for each party."""
    c = draw((F + 1, E), "mask", seed, view)
    return {j: sum(c[k] * pow(j, k, Q) % Q for k in range(F + 1)) % Q for j in range(10)}


class Party:
    """Keeps no state: each answer is a function of seed, shares and request."""

    def __init__(p, i, shares, from_v):
        p.i, p.seed, p.shares, p.from_v = i, H("seed", i), shares, from_v

    def deal(p, view): return dealing(p.seed, view)

    def end(p, view, headers, items):
        w, u = weights(view if p.from_v else H(view, headers), len(p.shares))
        return (times(u, sum(items) % Q) + (w * p.shares[:, None] % Q).sum(0)) % Q


def play(m, runs, from_v):
    c = draw((F + 1, m), "factors", m)
    parties = {i: Party(i, sum(c[k] * pow(i, k, Q) % Q for k in range(F + 1)) % Q, from_v) for i in PARTIES}
    rows, view = [], H("view")
    for run in range(runs):
        own = {i: dealing(("another", i, run), view) for i in CORRUPT}
        dealt = {i: own.get(i) or parties[i].deal(view) for i in PARTIES}  # the links carry each item to its receiver alone
        headers = [H([dealt[i][j].tobytes() for j in PARTIES]) for i in PARTIES]
        listed = [parties[j].end(view, headers, [dealt[i][j] for i in PARTIES]) for j in (1, 2, 3)]
        w, u = weights(view if from_v else H(view, headers), m)
        end = (interpolate((1, 2, 3), listed, 0) - times(u, sum(own[i][0] for i in CORRUPT) % Q)) % Q
        rows += list(np.concatenate([w.T, np.array([times(u, np.roll(ONE, k)) for k in range(E)]).T, end[:, None]], 1))
    x, _ = solve(np.array(rows)[:, :-1], np.array(rows)[:, -1]) if E * runs >= m + E else (None, False)
    return x is not None and (x[:m] == c[0]).all()


for m in (64, 256):
    report("event", f"{m} factors, {m // E + 1} runs at one view", play(m, m // E + 1, False), ("all factors found", "not found"))
    report("control", f"{m} factors, {m // E + 1} runs, challenges from V", play(m, m // E + 1, True), ("all factors found", "not found"))
print("runs for M factors: M/16 + 1")
