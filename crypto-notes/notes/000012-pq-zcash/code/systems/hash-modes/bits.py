#!/usr/bin/env python3
# Evaluates the classical bounds of rows 1, 2, 5, 6 and 8 of notes/systems/hash-modes.md.
# Each pair is log2 of the work at which a bound reaches 1/2 and 2^-20, rounded down.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
import joint_set


def bits(bound):
    out = []
    for target in (0.5, 2.0**-20):
        lo, hi = 40, 140
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if bound(2.0**mid) >= target else (mid, hi)
        out.append(int(lo * 100) / 100)
    return tuple(out)


def flat(slow=1, digest=52, margin=0.5):
    """First bound of Theorem A in flat-ledger-theorems, at the sizes of its Section 7, with Q = T.

    slow multiplies the running time of every collision finder: 1 for ideal oracles, 4 for the chain.
    The work factor for collisions on n bits is 2^(n/2 - margin).
    """
    errors = [96.0, 119.7, 120.72, 118.69, 117.3, 93.86]  # -log2 of each round's error
    ground = [19, 18, 18, 18, 18, 20]  # grinding bits of each round
    columns, types = 2**16, 2**10
    W = lambda n: 2.0 ** (n / 2 - margin) / slow
    Wd, Wc, Wn = W(8 * digest), W(8 * 57), W(254)  # digests, commitments, short names

    def bound(T):
        block_proof = T * 2.0**-116 + 2 * T * T * 2.0**-256
        rounds = max(
            2.0**-b * (2.0**-e + T / Wd + (T * (columns + 1) / Wc if i == 0 else 0))
            for i, (e, b) in enumerate(zip(errors, ground))
        )
        chain = 2.0**-69 if slow > 1 else 0
        return block_proof + 2.25 * T * T * 2.0**-256 + T * rounds + 6 * types * T / Wd + 2 * T / Wc + T / Wn + chain

    return bits(bound)


print('Row 1: the flat design')
print('  ideal oracles', flat(), ' chain', flat(4))
print('  chain, 53-byte digests', flat(4, 53))
print('  work factor 2^(n/2 - 1): ideal oracles', flat(1, 52, 1), ' chain', flat(4, 52, 1))

print('Row 2: other flat parameter sets, as in ../flat-parameter-set/classical_cells.py')
common = dict(b=joint_set.B7, d=[472] * 7, K=[1] * 7, om=480, nb=512, late=(0,))
set366 = dict(common, ty=[dict(ep=[119.46, 125, 119.7, 120.7, 115.6, 113.2, 110.95], l=63488)], kap=134, nm=254)
set287 = dict(common, ty=joint_set.T, kap=133, nm=255, sh=1)


def chained(S):
    "The same bound with every work factor divided by 4."
    counts = joint_set.opt
    log_work = counts.Wp
    counts.Wp = lambda n: log_work(n) - 2
    counts.Wm.cache_clear()
    result = joint_set.two(S)
    counts.Wp = log_work
    counts.Wm.cache_clear()
    return result


for name, S in (('366 kB', set366), ('287 kB', set287), ('287 kB, 61-byte commitments', dict(set287, om=488))):
    print(' ', name + ': ideal oracles', joint_set.two(S), ' chain', chained(S))

print('Rows 5 and 6: one proof of the recursive design, checked outside any circuit')
p = 2.0**-256
for name, e in (('recursive step', 2.0**-132), ('history proof', 2.0**-160), ('service proof', 2.0**-140)):
    print(' ', name)
    if name == 'recursive step':  # Theorem 3 of self-verifying-proof-format
        for u in (2, 3):
            print('    keyed, random slice, u =', u, bits(lambda c: c * (e + 2.0**-244 + 2 * p) + u * c * c * p / 2))
    else:  # Theorem 2 of recursive-inner-proofs
        print('    keyed, random slice', bits(lambda c: c * (e + 2.0**-208) + c * c * p / 2))
    # The theorem on plain calls and the lemma on cipher calls of plain-hash-calls
    print('    plain, random function', bits(lambda c: c * e + c * c * p / 2))
    print('    plain, ideal cipher', bits(lambda c: c * (e + 2.0**-213) + 3 * c * c * p / 2 + c * c * 2.0**-513))

print('Row 8: oracle terms of Theorem 3 of aes-proof-signature, 2^30 keys and 2^94 signatures')
U, q = 2.0**30, 2.0**94
print(' ', bits(lambda Q: Q * 2.0**-128 + Q * Q * p / 2 + ((Q + U) * U + 2**15 * (Q + q) * q) * p))
