"""Graupel's checked form: if the ciphertext of the MAC key alpha times Gamma is zero, failed attempts show Gamma, and one false v' then passes round 4.

Run: python3 generator-checked-gamma.py   (seconds)
Real: a dealt key with its Gamma, the block in the clear, challenges under the filters, and keys of 21 entries from the unread places of W_8
(security/generator-lock.md, section 3). Ideal: the residues of the generator are uniform. No party is run: the opened sums
are written by formula, entry by entry, so the run shows only that the equations fix Gamma and how little the false value moves.
The coordinator is alone. It sees v in round 2, and the sums on alpha and on alpha v once the openers of round 2 show.
"""
from _graupel import *

deal, rng, PRIME = Deal(2, 2, "checked form", 6), np.random.default_rng(1), 2**31 - 1
s, gamma = deal.secret["s"], np.array(deal.secret["Gamma"])


def blocks():
    """Attempts, each with its key alpha."""
    while True:
        phi = rng.integers(-384, 385, (8, 3, 20, 256))
        w8 = block.step(block.STEP0, phi[2, 2]) + block.step(block.STEP1, phi[5, 2])
        for k, a in enumerate(attempts_of(phi)):
            yield a, [int(w8[m, at] + 32 * w8[m, at + 1]) for m in (10, 12, 13, 14, 16, 18, 19) for at in range(128 + 12 * k, 134 + 12 * k, 2)]


def attempt(source, fault, report):
    """Gives ac(c), v, the two sums, whether round 4 passes at v' = report(ac(c), v), and whether the verdict changes there."""
    (a, alpha), c = next(source), mldsa.sample_in_ball(rng.bytes(48))
    while not samplers.Filters(c):
        c = mldsa.sample_in_ball(rng.bytes(48))
    e, u = block.e_of(c), block.u_of(a["x"], s)
    v = block.v_of(a["Er"], c, u, e, gamma)
    first = [x % P4 for x in alpha]
    second = [(x * a["Er"] - 40 * x * int(c @ u) - (0 if fault else x * int(e @ gamma))) % P4 for x in alpha]
    shown = report(e, v)
    return e, v, first, second, all(x * shown % P4 == y for x, y in zip(first, second)), block.accepts(shown, a["cell"]) != block.accepts(v, a["cell"])


def read(seen):
    """The difference of the two copies of v is <ac(c), Gamma>, and elimination gives Gamma."""
    apart = []
    for _, v, first, second, _, _ in seen:
        n = next(n for n, x in enumerate(first) if x % P)
        apart.append(int(centred((second[n] * pow(first[n], -1, P4) - v) % P4, P4)))
    return centred(solve(np.array([row[0] for row in seen]), np.array(apart), PRIME)[2], PRIME)


for fault in (True, False):
    source, kind = blocks(), "play" if fault else "control"
    seen = [attempt(source, fault, lambda e, v: v) for _ in range(128)]
    print(f"{'the product with Gamma is zero' if fault else 'sound ciphertexts'}: round 4 passes at the true v on {sum(x[4] for x in seen)} of 128 attempts")
    found = read(seen)
    report(kind, f"128 attempts give Gamma ({(found == gamma).sum()} of 128 values)", (found == gamma).all())
    told = found if fault else gamma
    later = [attempt(source, fault, lambda e, v: (v + int(e @ told)) % P4) for _ in range(1000)]
    passed = sum(x[4] for x in later)
    report(kind, f"v' = v + <ac(c), Gamma>, {'with the Gamma that was read' if fault else 'with Gamma told'}, passes round 4 on {passed} of 1000 attempts", passed)
    if fault:
        print(f"verdicts that this move changes: {sum(x[5] for x in later)} of 1000")
