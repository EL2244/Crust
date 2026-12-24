#!/usr/bin/env python3
"""Round errors of the merge proofs and of the group proof's first round, and the second stage's bound
under other widths and grinding bits. The oracles are bridged and collisions have their full cost, unless a row says otherwise."""

from merging_bound import lC, lg, mk, run

grind = lambda b2, b1=10: dict(b=(b1, b2, 14, 14, 14, 9, 18, 17), one=(b1, b2 - 1, 14, 14, 14, 9, 17, 20))
capped = dict(Wb=60, om=60)
if __name__ == '__main__':
    for n in mk()['nodes']:
        print(n['nm'] + ': errors', [int(x * 10) / 10 for x in n['e']], 'grinding bits', n['b'], 'r-bar', n['rb'])
    # The group proof's first round against the largest exponent d in its residue. Lemma S2.1 needs d up to 256.
    # the first tuple in F4 of flat-parameter-set, whose rho is r + 1
    n, mu, k0, A, r, s, ep = 65536, 4, 1624, 9493, 2392, 640, 122
    de = 128 * mu
    d = mu * k0 + de
    lsum = lambda x: max(x) + lg(sum(2 ** (y - max(x)) for y in x))
    b = [lC(n, d + v) - lC(A - v, d) for v in range(1, r + 2)]
    for dd in (57, 105, 201, 256, 257, 280):
        e1 = lsum([s * (lg(dd) - 128), lC(d + de + 2 * r + s - 1, s) - 128 * s]) + 2 * (
            lsum(b) + ep + lg(65536 / 65535)
        )
        print('group, round 1: exponent', dd, 'error %.1f' % -e1, flush=True)
    J = [('digests of %d bytes' % s, dict(sig=s, ap=s)) for s in (56, 58, 60, 62)]
    J += [('note commitments of %d bytes' % o, dict(om=o)) for o in (60, 61)]
    J += [('b2 = %d' % x, grind(x)) for x in (19, 21, 22)]
    J += [
        ('capped, b1 = %d, b2 = %d' % (y, x), {**capped, **grind(x, y)})
        for x, y in ((20, 10), (22, 14), (24, 16), (26, 18))
    ]
    J += [('grid side j = %d' % j, dict(j=j)) for j in (31, 35)] + [
        ('cap on sizes %d' % x, dict(S0=x)) for x in (2560, 2**17)
    ]
    J += [('block proof at 128 bits', dict(eps=128)), ('256-bit field', dict(q=256))]
    J += [('reruns of time 3T', dict(ct=3)), ('reruns of time 3T, capped', dict(ct=3, **capped))]
    run([(s, {'ct': 4, **k}) for s, k in J])
