# python3 oracle_terms.py > oracle_terms.out
# Evaluates Theorems 5W and 6W (suite P), the estimated key term, and the oracle terms for hidden keys. Exponents are base 2.
import os
import sys
from math import log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../aes-proof-signature-hiding/quantum'))
from inverter_cost import SETS, added, calls, per_signature

DIGEST = 2.0**256
EPS = 2.0**-128         # error of one round, per query
A, L = 2**6, 2**11      # the constants written with a Fraktur a and l on the page
KEY_SEARCH = 2.0**285   # gates times depth of an AES-256 key search (ePrint 2019/1146, Table 12)
QUERY_DEPTH = 2**11     # circuit depth of one query, as in Section S2 of notes/signing/aes-proof-signature-hiding.md
LAYERS = 2**53          # the layers of queries that fit in depth 2^64


def reaches(bound, level):
    """log2 of the number of queries at which an increasing bound reaches the level."""
    lo, hi = 1, 140
    for _ in range(60):
        t = (lo + hi) / 2
        lo, hi = (lo, t) if bound(2**t) > level else (t, hi)
    return t


def forgery(Q, U, q, c=6, key=0, cells=1, layers=None, rule=0):
    """Theorem 5W for Q queries that each return this many cells, sequential unless layers is given.
    rule = 1 adds the terms for the hash signer's constant."""
    d, Q = min(Q, layers or Q), Q * cells
    a = sqrt(c * d * Q * (EPS + q / DIGEST)) + 5 * sqrt(Q**3 / DIGEST) + sqrt(L * q * Q / DIGEST)
    b = 2 * sqrt(d * Q / DIGEST) * (sqrt(U) + 2 + rule + 2 * A * sqrt(q))
    f = (L * q**2 + U**2 + 2 * 225 + rule * (q + 2 * U)) / DIGEST   # a verification makes at most 225 queries
    return (sqrt(key + f + a**2) + b)**2


def simulation(Q, U, q, rule=0):
    """Theorem 6W for Q sequential queries."""
    return 2 * Q / sqrt(DIGEST) * (sqrt(U) + 1.01 + rule) + (2 * U**2 + 2**7 * q + rule * (q + 2 * U)) / DIGEST


def key_term(Q, U, q, qram, layers=None):
    """The heuristic of that section: 2U times the inverter's gates times the attack's depth (query layers plus the inverter's added depth), over KEY_SEARCH.
    The gates and depth that the inverter adds are counted in inverter_cost.py, for the points of suite P."""
    gates, depth = added(Q, min(Q, layers or Q), q, qram, 'P')
    return 2 * U * gates * (QUERY_DEPTH * (layers or Q) + depth) / KEY_SEARCH


terms = []
for name, l, ht, cap, g1, d in (('short', 15, 7, 107, 10, 22), ('fast', 20, 6, 98, 0, 27)):
    grinding = [g1, 3, 3] + [1] * 5 + [0] * 7 + [1] * 3   # every round but the last
    longest = 5 * (d + 1)
    terms.append([1, longest > 116] + [2**(g / 2) for g in grinding])
    print('%s set: longest message %d words, sum for a %.1f, sum for l %d' % (
        name, longest, 1 + (longest > 116) + sum(2**(g / 2) for g in grinding),
        l * (1 + ht) + cap + 2 + sum(2**g for g in grinding)))
both_sets = sum(map(max, *terms))
print('both sets: sum for a %.1f; a = 2^6 serves refusal rates up to %.3f' % (both_sets, ((A - both_sets) / 16)**2))

U, q = 2.0**30, 2.0**94
both = lambda bound: 'reach 1/2 at %.2f and 1 at %.2f' % (reaches(bound, 0.5), reaches(bound, 1))
print('Theorem 5W at U = 2^30, q = 2^94')
for c in (6, 10):
    print('  oracle terms, c = %d:' % c, both(lambda Q: forgery(Q, U, q, c)))
print('  oracle terms, 2^24 cells per query:', both(lambda Q: forgery(Q, U, q, cells=2**24)))

print('Theorem 6W at q = 2^94')
for u in (0, 30):
    print('  U = 2^%d: reaches 1 at %.2f, constant term %.1f' % (
        u, reaches(lambda Q: simulation(Q, 2.0**u, q), 1), log2(simulation(0, 2.0**u, q))))

Q, q = 2**62, 2**94
g0, g1 = added(Q, 0, q, True, 'P')[0], added(Q, 0, q, False, 'P')[0]
print('The inverter adds Q (2^%.1f Q + 2^%.1f q) gates, and 2^%.1f Q + 2^%.1f d_Q to the depth (2^%.1f with QRAM)' % (
    log2(g0 / Q**2), log2((g1 - g0) / (Q * q)), log2(added(2**64, 0, q, True, 'P')[1] / 2**64),
    log2(added(2, 1, q, False, 'P')[1] - added(2, 0, q, False, 'P')[1]),
    log2(added(2, 1, q, True, 'P')[1] - added(2, 0, q, True, 'P')[1])))
print('The key term at Q = 2^62.2 and at 2^71.4, then Theorem 5W with the key term')
for u, s, qram in ((0, 64, False), (30, 94, True), (30, 94, False)):
    U, q = 2**u, 2**s
    for name, layers in (('sequential', None), ('depth 2^64', LAYERS)):
        term = lambda Q: key_term(Q, U, q, qram, layers)
        print('  U = 2^%d, q = 2^%d, %s, %s: %.1f, %.1f;' % (
            u, s, 'QRAM' if qram else 'no QRAM', name, log2(term(2**62.2)), log2(term(2**71.4))),
            both(lambda Q: forgery(Q, U, q, key=term(Q), layers=layers)))
for name, layers in (('sequential', None), ('depth 2^64', LAYERS)):
    print('  last case, %s: the key term is Q^2 / 2^%.1f' % (name, 124 - log2(key_term(2**62, 2**30, 2**94, False, layers))))

print("Gunsing's simulator, 2^12 2^32 Q^2 queries: Q / 2^128 reaches 1 at %.2f" % reaches(lambda Q: 2**44 * Q**2 * EPS, 1))

points = per_signature('P')[3]
bits = max(sum(k * (b + 256 * stored) for b, k, stored in calls('P', *s)[0]) for s in SETS)
print("The inverter's memory: %d qubits per query, 2^%.1f at Q = 2^62.2; table of 2^%.1f bits at q = 2^94" % (
    1 + points + 256, log2((1 + points + 256) * 2**62.2), log2(bits * 2**94)))

U, q = 2.0**30, 2.0**94
print("With the rule for the hash signer's constant (Part 4)")
for c in (6, 10):
    print('  Theorem 5W, oracle terms, c = %d:' % c, both(lambda Q: forgery(Q, U, q, c, rule=1)))
for u in (0, 30):
    print('  Theorem 6W, U = 2^%d: reaches 1 at %.2f, constant term %.1f' % (
        u, reaches(lambda Q: simulation(Q, 2.0**u, q, 1), 1), log2(simulation(0, 2.0**u, q, 1))))

NS = 2**15
col = lambda Q: (Q**2 + NS * q * (2 * Q + q)) / (2 * DIGEST)
sim = lambda Q, U: (Q * (U + q) + U**2) / DIGEST + NS * q**2 / (2 * DIGEST)
print('Hidden keys (Part 5), classical, at U = 2^30, q = 2^94')
for name, k in (('7(a)', 1), ('S', 3)):
    for where, n in (('n_S', 0), ('Q', 3)):
        # n calls of each request count in Q
        bound = lambda Q: Q * EPS + col(Q) + k * sim(Q, U) + (Q + q) * EPS
        print("  Theorem %s, signers' calls in %s: reaches 1/2 at %.2f, constant term %.1f" % (
            name, where, reaches(lambda Q: bound(max(Q, n * q)) + EPS / 2, 0.5), log2(bound(n * q))))
print('  part (b), n = q: 10 n / 2^128 is %.1f, twice delta_sim at Q = 2^128 is %.1f' % (log2(10 * q * EPS), log2(2 * sim(2.0**128, q))))
pins = lambda Q: (sqrt(q) + 2 * Q)**2 * EPS
print('The pin against quantum queries: 8 (Q + 1)^2 / 2^128 reaches 1 at %.2f; with the switch, constant term %.1f' % (
    reaches(lambda Q: 8 * (Q + 1)**2 * EPS, 1), log2(pins(0))))
