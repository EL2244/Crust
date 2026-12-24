# Evaluates the quantum bounds of section S2 for an ideal hash, and the estimate of the key term.
from math import ceil, comb, log2, pi, sqrt

from inverter_cost import SETS, added, calls, per_signature


def reaches(bound, target):
    """log2 of the number of queries Q at which bound(Q) reaches the target."""
    lo, hi = 1, 140
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if bound(2**mid) > target else (mid, hi)
    return mid


def show(name, bound):
    print(f'  {name}: {reaches(bound, 1 / 2):.2f}, {reaches(bound, 1):.2f}')


def theorem5(
    Q, U=2**30, q=2**94, ext=0, c=6, eps=2**-128, layers=None, frak_a=2**7, frak_l=2**11, digest=256, spares=256
):
    """The forgery bound. With ext = 0, its oracle terms."""
    d = min(Q, layers or Q)
    D = 2**digest
    a = sqrt(c * d * Q * (eps + q / D)) + 7 * sqrt(Q**3 / D) + 2 * sqrt(frak_l * q * Q / D)
    b = 2 * sqrt(d * Q) * (sqrt(U / 2**256) + 4 / 2 ** (spares / 2) + 2 * frak_a * sqrt(q / D))
    f = (frak_l * q**2 + 2 * 237) / D + U**2 / 2**256
    return (sqrt(ext + f + a**2) + b) ** 2


def key_term(Q, U, q, qram, layers=None, per_query=0):
    """A heuristic: 2U times the inverter's gates times its depth, over 2^285. A query has depth 2^11, and
    the adversary's own gates are taken to be few beside those that the inverter adds. The last argument adds
    gates to each query, at the same depth."""
    gates, depth = added(Q, min(Q, layers or Q), q, qram)
    return 2 * U * (gates + Q * per_query) * (2**11 * (layers or Q) + depth) / 2**285


print('Sums that the constants frak a and frak l must cover, and bytes of nonces')
for more in (0, 2):  # further grinding bits in each round: round error 2^-128, 2^-130
    for name, N, ht, l, g1, cap in (('short', 3328, 7, 15, 10 + more, 107), ('fast', 1024, 6, 20, 0, 98)):
        d = 8 + l - 1
        # (message words, test bits) for each round of S1, part 5. The last test enters neither sum.
        rounds = (
            [(12, g1), (5 * (d + 1), 3 + more), (6, 3 + more)]
            + [(4, 1 + more)] * 5
            + [(2, more), (10, more)]
            + [(2, more)] * 5
            + [(4, 1 + more)] * 3
            + [(2 * d, None)]
        )
        g = [x for words, bits in rounds for x in [0] * (ceil((words + 1) / 8) - 1) + [bits]][:-1]
        shown = cap + l * (3 + ht) + (N >> ht) // 2  # siblings, leaves and paths, the root's chain
        # the first and last nonces have 3 bytes, the next two 2; the others the fewest that fail below 2^-250
        small = [next(b for b in (1, 2) if 256**b * log2(1 - 2**-x) < -250) if x else 0 for _, x in rounds[3:-1]]
        print(
            f'  error 2^-{128 + more}, {name} set: {5 / 2 + sum(2**(x / 2) for x in g):.1f}, '
            f'{3 + shown + sum(2**x for x in g)}, {3 * (g1 > 0) + 7 + sum(small)}'
        )

print(f'  both sets in one game, for frak a: {3 / 2 + sqrt(78**2 + 51**2):.1f}')

print('log2 Q at which a bound reaches 1/2, and 1 (U = 2^30 and q = 2^94 unless given)')
show('Theorem 5, oracle terms', theorem5)
show('  with 10 in place of 6', lambda Q: theorem5(Q, c=10))
show('  with round error 2^-130', lambda Q: theorem5(Q, eps=2**-130, frak_a=2**8, frak_l=2**13))
for x in (53, 29):
    show(f'  with 2^{x} layers', lambda Q: theorem5(Q, layers=2**x))
for u, x in ((0, 64), (30, 94)):
    show(
        f'  with round error 2^-256 and 384-bit digests, U = 2^{u}, q = 2^{x}',
        lambda Q: theorem5(Q, 2**u, 2**x, eps=2**-256, digest=384, spares=512),
    )
for u in (0, 30):
    show(f'Theorem 6, U = 2^{u}', lambda Q: 2 * Q / 2**128 * (2 ** (u / 2) + 3))
for x in (94, 64):
    show(
        f'Lemma S2.4, oracle terms, q = 2^{x}',
        lambda Q: Q / 2**128 * (2 * (2**15 + 4 + 2**8 * 2 ** (x / 2)) + 4 * 2 ** ((11 + x) / 2)),
    )
print(f"  Grover's search for a 128-bit value: {log2(pi / 8) + 64:.2f}, {log2(pi / 4) + 64:.2f}")

print('log2 of layers times Q, at success 1')
print(f'  oracle terms at Q = 2^80: {80 + reaches(lambda d: theorem5(2**80, layers=d), 1):.2f}')
print(f"  Grover's search: {2 * log2(pi / 4) + 128:.2f}")

# Depth 2^64 allows 2^53 layers.
print('The key term: log2 at Q = 2^62.2 and at 2^71.4, and log2 Q at which it reaches 1;')
print('then log2 Q at which Theorem 5 with the key term reaches 1/2, and 1')
for u, x, qram in ((0, 64, False), (30, 94, True), (30, 94, False)):
    U, q = 2**u, 2**x
    for name, layers in (('sequential', None), ('depth 2^64', 2**53)):
        term = lambda Q: key_term(Q, U, q, qram, layers)
        whole = lambda Q: theorem5(Q, U, q, term(Q), layers=layers)
        print(
            f'  U = 2^{u}, q = 2^{x}, {"with" if qram else "no"} QRAM, {name}: {log2(term(2**62.2)):.1f}, '
            f'{log2(term(2**71.4)):.1f}, {reaches(term, 1):.1f}; {reaches(whole, 1 / 2):.2f}, {reaches(whole, 1):.2f}'
        )
for name, layers, x in (('sequential', None, 62), ('depth 2^64', 2**53, 65)):
    print(
        f'  last case, {name}, near Q = 2^{x}: the key term is '
        f'Q^2 / 2^{2 * x - log2(key_term(2**x, 2**30, 2**94, False, layers)):.1f}'
    )

entries, _, _, width = per_signature('C')
bits = max(sum(k * (b + 256 * stored) for b, k, stored in calls('C', *s)[0]) for s in SETS)
print(
    f'Memory at q = 2^94: {1 + width + 256} qubits for each place of the record; '
    f'log2 of the entries and bits of the table: {94 + log2(entries):.1f}, {94 + log2(bits):.1f}'
)

# The price 1.39 * 2^285 is for almost certain success, and Grover's search stopped early gains up to pi^2 / 4.
factor = pi**2 / 4 / 1.39
print(f'The key term raised by {log2(factor):.2f} bits: log2 Q at which Theorem 5 reaches 1/2 in the last case')
for name, layers in (('sequential', None), ('depth 2^64', 2**53)):
    whole = lambda Q: theorem5(Q, ext=factor * key_term(Q, 2**30, 2**94, False, layers), layers=layers)
    print(f'  {name}: {reaches(whole, 1 / 2):.2f}')

print(f'A polynomial for the oracle, at 2^{log2(2 * width**2):.1f} (Q + q) gates a query: log2 of the key term at')
print('Q = 2^62.2 and at 2^71.4, and log2 Q at which Theorem 5 with the key term reaches 1/2')
for u, x, qram in ((0, 64, False), (30, 94, True), (30, 94, False)):
    U, q = 2**u, 2**x
    for name, layers in (('sequential', None), ('depth 2^64', 2**53)):
        term = lambda Q: key_term(Q, U, q, qram, layers, 2 * (Q + q) * width**2)
        whole = lambda Q: theorem5(Q, U, q, term(Q), layers=layers)
        print(
            f'  U = 2^{u}, q = 2^{x}, {"with" if qram else "no"} QRAM, {name}: {log2(term(2**62.2)):.1f}, '
            f'{log2(term(2**71.4)):.1f}; {reaches(whole, 1 / 2):.2f}'
        )

print(f'log2 Pr[seven signatures share their pad rows at a position]: {12 + log2(comb(2**94, 7)) - 768:.1f}')
