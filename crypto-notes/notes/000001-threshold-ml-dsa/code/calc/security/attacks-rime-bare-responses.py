#!/usr/bin/env python3
"""Responses of Rime that show without their masks, on the Python reference at full size.
Run: python3 attacks-rime-bare-responses.py

A share is a fraction, so L times a response with no mask shows L times the share modulo L, and so a piece modulo the
number of signers that split it. The first part follows from the response, and the second from the opened cells and the
public image of the share. In the first two tables a fault makes party 1 leave out its masks with the listed partners
in one session. In the last one no fault strikes, and the reader is handed pair keys of party 1. This shows why clear
Rime, whose disputes open pair keys, splits into halves and not into thirds beside them. All other steps and parties are those of the reference.
The reader has the messages and the shares of the corrupt parties. It finds bare responses by their size, and uses one
in each session, at ML-DSA-87 the first whose challenge has rank 255 modulo 2. No lattice problem is solved or priced."""
from itertools import product

from _rime_fractions import *


class Faulty(sign.Signer):
    """The signer of the reference if skip is empty. bare keeps y + c s1 for the judge."""

    def __init__(self, a, skip):
        super().__init__(a)
        self.skip = skip

    def responses(self, s, nonces, wanted):
        P, s1 = self.P, core.share(self.P, self.a.pieces, self.i, s.S)[:self.P.n1]
        self.bare = {k: (y[:P.n1] + core.times(s.picks[k].c, s1) * pow(P.L, -1, q)) % q for k, y in nonces.items()}
        with changed("mask", lambda mask, P, key, i, j, label: 0 if j in self.skip else mask(P, key, i, j, label)):
            return super().responses(s, nonces, wanted)


def run(key, S, skip, name):
    signers = {i: Faulty(key.shares[i], skip if i == 1 else ()) for i in S}
    co, values, _ = session(signers, b"approved", name)
    co.bare = {i: x.bare for i, x in signers.items()}
    return co, {i: responses(key.P, v) for i, v in values.items()}, co.finish(values)


def read(key, corrupt, co, got, keys=None):
    """The pieces that one response of party 1 shows: their set, a modulus and the residues. keys are pair keys of
    party 1 that the reader has learned."""
    P, g, lb = key.P, key.g, label(co)
    own = {l: key.shares[l] for l in corrupt} | {l: Record(g=g, pair={1: x}) for l, x in (keys or {}).items()}
    for k, z in got[1].items():
        c = co.picks[k].c
        x = lift(g, unmasked(own, 1, co.S, lb, k, z), centre(co, 1, k), [(c, share_image(g, 1, co.S))])
        if is_short(x):
            weights, x = hidden_part(P, 1, co.S, held_by(key, corrupt), c, x)
            (U, w), = weights.items()
            if (s := solve_mod(P.L // w, [(c, x // w)])) is not None:
                return U, P.L // w, s
            if P.dsa.tau % 2 == 0 and P.L == 2 * w and (s := solve_bits([(matrix(c), x // w)]))[1] == 255:
                return U, 2, s[0]  # A challenge of even weight leaves open a flip of all bits of a polynomial.


def line(words, key, found):
    if found is None:
        return print(words, "| no response is short")
    U, m, s = found
    true, n1 = pieces(key)[U], key.P.n1
    if (m, key.P.dsa.tau % 2) == (2, 0):
        return print(words, f"| piece of {set(U)} modulo 2, up to a flip of all bits: {right_up_to_ones(s, true)} of {len(s) // 256} polynomials")
    print(words, f"| piece of {set(U)} modulo {m}: first part {right(s[:n1], true[:n1], m)}, second part {right(s[n1:], true[n1:], m)}")


print("One session, suite 1. Size | corrupt | signers | masks left out | signs | what one response shows")
small, large, found = born(1, 2, 3), born(1, 3, 5), {}
for key, corrupt, S, skip in [(small, (), (1, 2), (2,)), (small, (3,), (1, 2), (2,)), (small, (3,), (1, 2), ()),
                              (large, (4, 5), (1, 2, 4), (2,)), (large, (4, 5), (1, 2, 4), ()),
                              (large, (4, 5), (1, 2, 3), (2,)), (large, (4, 5), (1, 2, 3), (2, 3)), (large, (4, 5), (1, 2, 3), ())]:
    co, got, sig = run(key, S, skip, f"{S}/{skip}")
    found[S, skip] = read(key, corrupt, co, got)
    words = f"{key.P.T} of {key.P.N} | {set(corrupt) or 'none'} | {set(S)} | {set(skip) or 'none (control)'} | {'yes' if sig else 'no'}"
    line(words, key, found[S, skip])
    if len(set(S) - set(corrupt)) == 3:
        full = [k for k in got[1] if all(k in got[i] for i in S)]
        sums = {a for a in product((-1, 0, 1), repeat=3) for k in full
                if a > (0, 0, 0) and is_short(core.centred(key.P.L * sum(x * got[i][k] for x, i in zip(a, S)) % q))}
        masks = [got[i][full[0]] - co.bare[i][full[0]] for i in S]
        print(f"    attempts that all answered: {len(full)}; signed sums of their three responses that are short:", sorted(sums) or "none",
              "| for the judge, the rank mod q of the three sent values less their bare values:", rank_mod_q(np.array(masks)))


def joined(key, two, three):
    """Residues modulo 6. At eta = 2 no value is 3 modulo 6, which settles the open flip of each polynomial."""
    six = ((3 * two + 4 * three) % 6).reshape(-1, 256)
    return ((six + 3 * (six == 3).any(1, keepdims=True) * (key.P.dsa.eta == 2)) % 6).flatten()


def left(key, six):
    """What stays unknown of a piece with coefficients in [-eta, eta] whose residues modulo 6 are known."""
    P, eta = key.P, key.P.dsa.eta
    choices = np.array([sum((x - r) % 6 == 0 for x in range(-eta, eta + 1)) for r in range(6)])[six]
    open1, fixed2 = np.flatnonzero(choices[:P.n1] == 2), np.flatnonzero(choices[P.n1:] == 1)
    A = fips.ntt_inverse(fips.expand_a(P.suite.level, key.g.rho).reshape(-1, 256)).reshape(P.dsa.k, P.dsa.l, 256)
    rows = np.block([[matrix(a) for a in row] for row in A])
    rank = rank_mod_q(rows[np.ix_(fixed2, open1)]) if len(open1) else 0
    print(f"    coefficients with two values: {len(open1)} of {P.n1} and {P.n2 - len(fixed2)} of {P.n2}; all others are fixed")
    if len(open1):
        print(f"    the fixed ones of the second part give exact equations of rank {rank} on the first part; {len(open1) - rank} two-valued variables stay free,",
              f"bound by the other {rank} and {P.n2 - len(fixed2)} coefficients with two values")
    return len(open1) + P.n2 - len(fixed2)


def whole(words, key, two, three):
    six, true = joined(key, two[2], three[2]), pieces(key)[4, 5]
    print(words, f"| piece of {{4, 5}} modulo 6: {right(six, true, 6)}")
    if left(key, six):
        return print("    the public image fixes the piece among these values, and the script does not search for it")
    s = sum(held_by(key, (4, 5)).values()) + (six + 2) % 6 - 2
    print("    the key equals the true one:", bool((s == secret(key)).all()), "| parties 4 and 5 sign alone:", signs_alone(key.g, s[:key.P.n1] % q))


print("\nTwo bare responses at 3 of 5, beside the corrupt parties 4 and 5: one among {1, 2, 4} and one among {1, 2, 3}")
whole("suite 1, ML-DSA-65, eta = 4", large, found[(1, 2, 4), (2,)], found[(1, 2, 3), (2, 3)])
wide = born(3, 3, 5)
whole("suite 3, ML-DSA-87, eta = 2", wide, *[read(wide, (4, 5), *run(wide, S, skip, f"87/{S}")[:2]) for S, skip in [((1, 2, 4), (2,)), ((1, 2, 3), (2, 3))]])

print("\nNo fault. The reader keeps two sessions that signed, and then learns pair keys of party 1. An even split has thirds beside halves")
for name, key in (("suite 1", large), ("suite 3", wide)):
    kept = {S: run(key, S, (), f"kept/{S}") for S in ((1, 2, 4), (1, 2, 3))}
    pair = key.shares[1].pair
    for partners in ((), (2,), (2, 3)):
        for S, (co, got, sig) in kept.items():
            found[S] = read(key, (4, 5), co, got, {l: pair[l] for l in partners})
            line(f"{name} | signers {set(S)} | keys with {set(partners) or 'none (control)'}", key, found[S])
    whole(name, key, found[1, 2, 4], found[1, 2, 3])
