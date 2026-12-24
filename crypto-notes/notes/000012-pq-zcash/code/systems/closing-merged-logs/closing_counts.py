# What a circuit must do, for one payment and one merge proof, to close a log: the calls of keyed BLAKE3 that
# derive the challenges, and the products in K = GF(2^128) that fold them into the native values of two slots.
# Usage: python3 closing_counts.py            prints the tables
#        python3 closing_counts.py steps V    prints the steps of variant V (modulus or multipliers) for load/
import sys
from math import ceil, lgamma, log, log2

lg_choose = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
blocks = lambda n: ceil(n / 64)            # BLAKE3 calls for n bytes, in or out
sponge = lambda n: ceil((n + 8) / 136)     # TurboSHAKE256 calls for a string of n bytes
DIGEST, LINK = 62, 32

# Kinds of step. The number is how many 64-bit words the result takes in the circuit.
#   in, out  calls that absorb 64 bytes, or give 64 bytes
#   bit      a bit, or a product in GF(2^16) or GF(2^64)                 1
#   square   a square in K, or a product of K by a subfield              2
#   product  a product in K, or an inverse                               3
#   dot      one term of a sum of products; eight terms share a result   3/8
#   linear   a sum with constant coefficients that is given a name       2
WORDS = dict(bit=1, square=2, product=3, dot=3 / 8, linear=2)


class Steps(list):
    def add(self, part, what, **kinds):
        for kind, n in kinds.items():
            self.append((part, what, kind.rstrip('_'), int(n)))

    def total(self, kind, part=None):
        return sum(n for p, _, k, n in self if k == kind and part in (None, p))


def at_points(s, part, what, points, *lengths):
    """Polynomials of these lengths in powers of each point (or of a fixed power of it), in two levels."""
    roots = [ceil(n ** .5) for n in lengths]
    s.add(part, what, bit=points * 2 * sum(set(roots)), dot=points * (sum(lengths) + sum(roots)), product=points * len(lengths))


def binary_multipliers(s, part, points, values, sums):
    """Weights bin(y)(z) at the opened points, for one theta. bin(y) interpolates the 128 conjugates of y at those of
    theta, so a folded sum is m(z) sum_e d_e R_e / (z + theta_e), where R_e folds the e-th conjugates. Conjugates e and
    e + 64 differ by a map that is linear over GF(2^64), so 64 squarings serve a value."""
    s.add(part, 'conjugates', square=64 * (values + 2))
    s.add(part, 'minimal polynomial of theta', bit=128, product=129, dot=192)
    s.add(part, 'interpolation at the points', product=128 * sums + 64 * points, dot=128 * sums * points)
    at_points(s, part, 'interpolation at the points', points, 128)


def leaf_queries(s, part, rounds, challenge_bytes, grinding):
    """Part 6 of the instance page: round i reads id, x, d_1, lk_1, .., d_i, i."""
    s.add(part, 'queries', in_=sum(blocks(2 * LINK + i * DIGEST + (i - 1) * LINK + 1) - 1 for i in range(1, rounds + 1)),
          out=sum(blocks(LINK + b) for b in challenge_bytes), bit=sum(64 - g for g in grinding))


def node_check(j):
    """Calls of Check for a six-round merge proof with two slots of 64 j calls and two wide rows (Part 1)."""
    k, r, side = 1621, 135, 4 * j + 6
    msgs = [8 * (k + r), 32 * (316 + 64), 32 * (5 * (side - 1) + 1), 32 * (391 + k)]
    return 21 + sum(map(sponge, msgs)) + 28, sponge(16 * (4 * j + 4)), 9


def node(s, j):
    """The queries and own weights of a two-slot merge proof, and the native value of a slot that holds one like it."""
    k, r, t, side, rows = 1621, 135, 32, 4 * j + 6, 2 * (4 * j + 4)
    message_calls, column_calls, steps = node_check(j)
    variables = 64 + j + 64 + 2 + 26 + 64 + 64        # calls: pi_1, j, number; ties: row, lane, place; the rest
    rho = [8 * (r + 1) * (column_calls + 68), 16 * (64 + 13 * j + variables), 32, 16 + 2 * 16, 48, 4 * t]
    inner = [LINK + 2 + 2 * (3 + LINK) + DIGEST] + [LINK + 1 + DIGEST + 32 * (i == 3) for i in range(2, 7)]
    names = [LINK + 33] + 2 * [LINK + 7 + LINK + DIGEST]
    s.add('node', 'queries', in_=sum(map(blocks, inner + names)), out=sum(blocks(LINK + 4 + b) for b in rho),
          bit=sum(64 - g for g in (10, 18, 10, 10, 10, 15)))
    s.add('node', 'own weights', product=3 * (64 + side) + 196 + 64 + 4 * j + message_calls + 1664, dot=300 + 2 * k + 474)
    s.add('node', 'positions', bit=t * (32 + 64))
    s.add('node', 'multipliers', dot=(r + 1) * (68 + column_calls), product=2 * (r + 1))
    at_points(s, 'node', 'multipliers', t, r + 1, r + 1)
    at_points(s, 'node', "messages g, g' at the points", t, sponge(8 * (k + r)), 17, 28, 64)
    binary_multipliers(s, 'node', t, values=64 + side + 1, sums=2)
    s.add('node', 'bit rows', linear=4 * 128, dot=128 * (68 + rows + column_calls), product=2 * 128)
    s.add('node', 'paths, digests', dot=t * (3 * steps + 2) + 24)
    sent = 316 + 64 + 5 * (side - 1) + 1 + 391
    s.add('node', 'sumcheck messages', product=sent, dot=2 * (2 * sent + message_calls // 2) + 2 * 196)
    s.add('node', 'vectors v', product=1664 + 17 + 191, dot=2 * k + 2 * 474 + 34 + 13 * j)
    s.add('node', "trace of g'", product=16 * (28 + 64), dot=16 * (28 + 64))
    return sum(rho)


# The seven-round proof with 128 reads is the group proof of the logged design at K = 64 (chain/payment/test_M.out).
EQS, ENDS, END_GROUPS, TERMS, PATTERNS, RHS, GROUPS, M3, K_EPOCHS, SUBROOTS = 2148, 4198, 388, 783 + 40, 155 + 19, 441, 194, 13, 64, 38
LENGTH, POINTS, SYMBOLS, V_WORDS, Z_SYMBOLS = 4 * 1624, 1 << 16, 56 + 196, 1624 + 106, 7008


def multiplier_parameters():
    """Least degree r for product multipliers over GF(2^64) with round error 2^-116 on rows of this length, and the
    columns that give the group proof's 111.5 bits at the points (Theorem 1G, as in four_slots.py)."""
    for r in range(1, 2000):
        theta = max(LENGTH + 3 * r, Z_SYMBOLS + r) - 1
        if 63 * (r + 1) - lg_choose(POINTS, LENGTH + 2 * r + 1) + lg_choose(theta - r, LENGTH + r) >= 116:
            return r, ceil(111.5 / log2(POINTS / theta))


def spend(s, variant):
    """Returns challenge bytes and the calls of Check. z is hashed at 128 bytes a call, so that its weights factor."""
    column_calls, z_calls = sponge(32 + 2 * SYMBOLS), ceil(2 * Z_SYMBOLS / 128)
    weights = 16 * (480 + EQS // 64 + 1)
    if variant == 'modulus':
        t, deg = 40, 640
        rho, second = [32 * deg, weights, 64, 64, 64, 128 + 16 * deg, 256], sponge(32 + 16 * deg)
        s.add('spend', 'seeds folded over the groups', product=deg * 11, dot=deg * SYMBOLS // 8)
        s.add('spend', 'changes of basis', linear=3 * (2 * deg + 1024))
        s.add('spend', 'quotient by the modulus at the points', square=t * deg, dot=2 * t * deg)
        s.add('spend', 'modulus, seeds, residue at the points', product=deg + 3 * t)
        at_points(s, 'spend', 'modulus, seeds, residue at the points', t, deg, deg, deg)
    else:
        deg, t = multiplier_parameters()
        second = sponge(32 + 8 * (LENGTH + deg))
        rho = [8 * (deg + 1) * (column_calls + 68), weights, 64, 64, 64, 128, 256]
        s.add('spend', 'multipliers', dot=(deg + 1) * (68 + column_calls), product=deg + 1)
        at_points(s, 'spend', 'multipliers', t, deg + 1)
        at_points(s, 'spend', 'message g at the points', t, second, 17)
    leaf_queries(s, 'spend', 7, rho, [18] * 6 + [20])
    s.add('spend', 'strata, positions', bit=64 * 32 + 3 * 64 * (64 - t))
    binary_multipliers(s, 'spend', t, values=64 + 32 + M3 + 17, sums=4)
    s.add('spend', 'bit rows', product=SYMBOLS + 4 * 128, linear=4 * 128, dot=128 * (GROUPS + M3 + 4 * 17) + 4 * t)
    at_points(s, 'spend', 'message z at the points', t, z_calls, 64)
    s.add('spend', 'form on the bits of z', product=16 * (z_calls + 16), dot=16 * (z_calls + 16))
    s.add('spend', 'vector v', product=1792, dot=3 * (V_WORDS + 204))
    sent = 316 + 156 + 5 * M3 - 4
    s.add('spend', 'sumcheck messages', product=3 * (64 + 32 + M3) + sent, dot=2 * (sent + 65))
    s.add('spend', 'equations', product=EQS + 2 * END_GROUPS + TERMS, linear=PATTERNS, dot=ENDS + TERMS + PATTERNS + RHS)
    s.add('spend', 'subroots of the epoch trees', product=3 * K_EPOCHS, dot=4 * K_EPOCHS * SUBROOTS)
    s.add('spend', 'paths, digests', dot=t * (3 * 10 + 65 - t) + 28)
    messages = [16 * 316, 16 * 156, 16 * (5 * M3 - 4), 16 * V_WORDS]
    check = t * (column_calls + 10) + 31 + 5 + second + sum(sponge(32 + m) for m in messages) + z_calls + 6 + 21
    return sum(rho), check, deg, t


def approval(s):
    """The key proof (Appendix E of end-to-end-theorem.md) at the sizes of Part 4 of merging-cutting-proofs-instance.md."""
    t, r, rows, m = 25, 19, 92, 160
    rho = [16 * (r + 1), 80, 16, 4 * t]
    leaf_queries(s, 'approvals', 4, rho, [6, 6, 9, 10])
    s.add('approvals', 'positions', bit=t * (32 + 16))
    s.add('approvals', 'multipliers', product=rows + 4 + (r + 1) * 20, dot=(r + 1) * rows)
    at_points(s, 'approvals', 'multipliers', t, r + 1)
    s.add('approvals', 'weights of the bits', product=3 * 24 + 2 * m + 56, linear=2 * (320 + 1600), dot=3 * 1600)
    binary_multipliers(s, 'approvals', t, values=25, sums=1)
    binary_multipliers(s, 'approvals', t, values=10 + 10 + 27 + 40 + 2, sums=2)
    s.add('approvals', 'rows', dot=128 * (25 + 24 + 27 + 40 + 22), product=128 * 4)
    at_points(s, 'approvals', 'messages at the points', t, 11, 17, 68, 68, 68, 5, 5, 5)
    s.add('approvals', 'ties, P', product=2 * 16 * (5 + 68) + 2 * m, dot=3 * 16 * (5 + 68) + 2 * m + 38)
    s.add('approvals', 'paths, digests', dot=t * (3 * 7 + 2) + 48)
    return sum(rho)


def count(variant):
    s = Steps()
    spend_bytes, check, deg, t = spend(s, variant)
    approval_bytes = approval(s) + approval(s)
    j = 24
    while 64 * j - 16 < max(check + 2 * 317, sum(node_check(j)[:1]) + 32 * sum(node_check(j)[1:])):
        j += 1
    node_bytes = node(s, j)
    s.add('statement', 'transaction, name of the payment', in_=blocks(537) + blocks(6 * LINK + 1))
    return s, dict(degree=deg, columns=t, check=check, j=j, spend=spend_bytes, approvals=approval_bytes, node=node_bytes)


if __name__ == '__main__':
    if sys.argv[1:2] == ['steps']:
        if sys.argv[2:] not in (['modulus'], ['multipliers']):
            sys.exit('usage: closing_counts.py [steps modulus|multipliers]')
        s = count(sys.argv[2])[0]
        print(' '.join('%s=%d' % (k, s.total(k)) for k in ('in', 'out', *WORDS)))
        sys.exit()
    for variant in ('modulus', 'multipliers'):
        s, p = count(variant)
        print('spend proof tested by', variant, p)
        print('  %-10s %8s %7s %7s %7s %7s %7s %7s' % ('part', 'calls', *WORDS, 'words'))
        for part in ('spend', 'node', 'approvals', 'statement', None):
            n = {k: s.total(k, part) for k in WORDS}
            print('  %-10s %8d %7d %7d %7d %7d %7d %7d' % (part or 'all', s.total('in', part) + s.total('out', part), *n.values(),
                                                     sum(WORDS[k] * v for k, v in n.items())))
        calls = s.total('in') + s.total('out')
        leaves = sum(s.total('out', q) for q in ('spend', 'approvals'))
        print('  challenge bytes', p['spend'] + p['approvals'] + p['node'], '| calls', calls, '| with SHA-256 for the leaves', calls + leaves,
              '| products of all kinds', sum(s.total(k) for k in WORDS if k != 'linear'),
              '| more dot terms if z is hashed at 136 bytes a call', p['columns'] * (Z_SYMBOLS - ceil(Z_SYMBOLS / 64) - 64))
        merged = {}
        for part, what, kind, n in s:
            merged.setdefault((part, what), {}).setdefault(kind, 0)
            merged[part, what][kind] += n
        for (part, what), n in merged.items():
            print('    %-10s %-40s' % (part, what), ' '.join('%s %d' % x for x in n.items()))
