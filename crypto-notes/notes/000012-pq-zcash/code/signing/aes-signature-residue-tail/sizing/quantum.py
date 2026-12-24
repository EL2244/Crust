# Theorems 10Q and 11Q with the estimated key term, at U = 2^30 keys and q = 2^94 signatures, without QRAM.
# The circuits of the inverter are those of Section S2 in aes-proof-signature-hiding; only the widths and numbers of the points change.
import sys
from math import ceil, log2, sqrt

sys.path.insert(0, '../../aes-proof-signature-hiding/quantum')
import inverter_cost as ic

U, q, DIGEST = 2.0 ** 30, 2.0 ** 94, 2.0 ** 256
HEAD = 64 + 256     # role and place; sid or the state


def second_form(f):
    """The calls that verify one signature: (bits of the point, count, stored digest), and the widest recorded point."""
    row = next(x for x in open('../reference/formats.txt') if x.split()[1] == str(f))
    rel, f, N, ht, k, j, tb, r, eta, sh, l, g1, g, cap, nz = map(int, row.split())
    e = k // j - 1
    d, rows = k + l + e - 1 + tb, ceil((31 + 14 + 2 * nz) / (k // 8))
    messages = [12, eta * (d + r + 1) // 4, 6] + [4] * nz + [2, 10] + [2] * 6 + [j * (k + l + e + 1) // 4]
    pieces = [w for m in messages for w in ([116, m - 116] if m > 116 else [m])]
    leaf, root = HEAD + 512 * ceil((rows + j + eta) / 32), HEAD + 256 * (N >> ht)
    return [(leaf, l, 1), (HEAD + 512, l * ht, 0), (root, 1, 0)] + [(HEAD + 64 * w, 1, 0) for w in pieces], max(leaf, root)


def suite_k(N, ht, l, walks):
    d = 8 + l - 1
    messages = [12, 6 * (d + 1), 6] + [4] * 5 + [2, 10] + [2] * 5 + [4] * 3 + [2 * (d + 1)]
    leaf, root = HEAD + 64 * 24, HEAD + 256 * l
    return ([(leaf, l, 1), (HEAD + 512, l * ht, 0), (root, 1, 0), (HEAD, walks, 0)]
            + [(HEAD + 64 * w, 1, 0) for w in messages]), max(leaf, root)


def reaches(bound, lo=1, hi=140):
    for _ in range(60):
        t = (lo + hi) / 2
        lo, hi = (lo, t) if bound(2 ** t) > 0.5 else (t, hi)
    return t


def whole(name, sets, eps):
    ic.SETS, ic.calls = [(s,) for s in range(len(sets))], lambda suite, s: sets[s]
    ic.per_signature.cache_clear()

    def bound(Q, layers, key, c=6):
        d = min(Q, layers or Q)
        gates, depth = ic.added(Q, d, q, False, name)
        term = 2 * U * gates * (2 ** 11 * (layers or Q) + depth) / 2.0 ** 285
        a = sqrt(c * d * Q * (eps + q / DIGEST)) + 5 * sqrt(Q ** 3 / DIGEST) + sqrt(2 ** 11 * q * Q / DIGEST)
        b = 2 * sqrt(d * Q / DIGEST) * (sqrt(U) + 2 + 2 ** 7 * sqrt(q))
        return term if key == 'alone' else (sqrt(key * term + (2 ** 11 * q * q + U * U + 600) / DIGEST + a * a) + b) ** 2
    for how, layers in (('sequential', None), ('depth 2^64', 2 ** 53)):
        print('%s, %s: oracle terms %.2f (%.2f with the constant 10), key term Q^2 / 2^%.1f, whole bound %.2f' % (
            name, how, reaches(lambda Q: bound(Q, layers, 0)), reaches(lambda Q: bound(Q, layers, 0, 10)),
            124 - log2(bound(2.0 ** 62, layers, 'alone')), reaches(lambda Q: bound(Q, layers, 1))))


whole('second form', [second_form(f) for f in (85, 86, 87, 90, 91)], 2.0 ** -128)
for walks in 0, 19:
    whole('suite K, %d calls of walks' % walks, [suite_k(*s, walks) for s in ((864, 5, 27), (1472, 6, 23), (4352, 8, 17))], 7 * 2.0 ** -128)
