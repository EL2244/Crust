"""Four rules of the three-round online phase of majority Moulin, each broken once. Toy fields: q = 257 and P = 1000003, both
with extensions of degree 2. Intact masks show the attacker sums alone. Each attack runs against a form that breaks the
rule, where it must succeed, and against the form that keeps it, where it must fail.

Run: python3 majority-three-traps.py
"""
import random

Q, P = (257, 3), (1000003, -1)  # a prime and a non-square; an element x0 + x1 Z is a pair
rnd = random.Random(1)
add = lambda x, y, F: ((x[0] + y[0]) % F[0], (x[1] + y[1]) % F[0])
sub = lambda x, y, F: ((x[0] - y[0]) % F[0], (x[1] - y[1]) % F[0])
mul = lambda x, y, F: ((x[0] * y[0] + F[1] * x[1] * y[1]) % F[0], (x[0] * y[1] + x[1] * y[0]) % F[0])
draw = lambda F: (rnd.randrange(F[0]), rnd.randrange(F[0]))


def inv(x, F):
    n = pow(x[0] * x[0] - F[1] * x[1] * x[1], -1, F[0])
    return x[0] * n % F[0], -x[1] * n % F[0]


def inner(x, y, F):
    out = (0, 0)
    for a, b in zip(x, y):
        out = add(out, mul(a, b, F), F)
    return out


def two_replies(broken):
    """b = 0. The coordinator reports v + 1 and then v + 2, on the same cells, and subtracts the two last sums."""
    z, a = draw(Q), draw(P)
    delta = lambda lie: (-lie % P[0], -1 % P[0])
    first = add(z, mul(a, delta(1), P), P)
    second = add(z, mul(a, delta(2), P), P) if broken else draw(P)  # no second answer: nothing to subtract
    return sub(first, mul(sub(first, second, P), delta(1), P), P) == z


def opened_phi(broken):
    """An earlier attempt shows w0 and psi0. With its phi the coordinator knows the key's value on w0."""
    key, w0, phi0 = [draw(Q) for _ in range(4)], [draw(Q) for _ in range(4)], draw(Q)
    psi0 = sub(inner(key, w0, Q), phi0, Q)
    known = add(psi0, phi0 if broken else draw(Q), Q)
    return sub(inner(key, w0, Q), known, Q) == (0, 0)  # delta_w for w' = w - w0 and psi' = psi - known


def reused_verdict_key(broken):
    """A corrupt signer sees a_j delta_w for two false reports, and so the ratio of the key's values on both errors."""
    key, e1, e2 = ([draw(Q) for _ in range(4)] for _ in range(3))
    a1 = draw(Q)
    a2 = a1 if broken else draw(Q)
    ratio = mul(mul(a1, inner(key, e1, Q), Q), inv(mul(a2, inner(key, e2, Q), Q), Q), Q)
    return inner(key, [sub(x, mul(ratio, y, Q), Q) for x, y in zip(e1, e2)], Q) == (0, 0)


def opened_mask_key(broken):
    """Three signers, party 3 corrupt, b = 0 and true reports. One unmasked honest term beside the sum gives both honest terms, and these fix z."""
    line = lambda at0, at3, i, F: add(at0, mul(sub(at3, at0, F), (i * pow(3, -1, F[0]) % F[0], 0), F), F)
    weight = lambda i, F: ({1: 3, 2: -3}[i] % F[0], 0)
    z, z3, a, a3, d3 = draw(Q), draw(Q), draw(P), draw(P), draw(P)
    d = {i: mul(weight(i, P), line((0, -1 % P[0]), d3, i, P), P) for i in (1, 2)}
    lifted = lambda guess, i: mul(weight(i, Q), line(guess, z3, i, Q), Q)
    term = {i: add(lifted(z, i), mul(line(a, a3, i, P), d[i], P), P) for i in (1, 2)}
    if not broken:
        mask = draw(P)
        term = {1: add(term[1], mask, P), 2: sub(term[2], mask, P)}
    point = lambda guess, i, inverse: mul(sub(term[i], lifted(guess, i), P), inverse, P)
    i1, i2 = inv(d[1], P), inv(d[2], P)
    fits = [g for g in ((x, y) for x in range(Q[0]) for y in range(Q[0]))
            if sub(add(point(g, 1, i1), a3, P), mul((2, 0), point(g, 2, i2), P), P) == (0, 0)]  # a1, a2, a3 on one line
    return fits == [z]


good = True
for name, attack, runs in (("two answers to round 3 give a rejected response", two_replies, 200),
                           ("one opened mask of the check lets a false commitment pass", opened_phi, 200),
                           ("a verdict key used twice lets a false commitment pass", reused_verdict_key, 200),
                           ("one unmasked term of round 3 gives a rejected response", opened_mask_key, 3)):
    wins = [sum(attack(broken) for _ in range(runs)) for broken in (True, False)]
    good &= wins == [runs, 0]
    print(f"{name}: rule broken {wins[0]} of {runs}, rule kept {wins[1]} of {runs}")
print("all results are as expected" if good else "UNEXPECTED RESULT")
raise SystemExit(0 if good else 1)
