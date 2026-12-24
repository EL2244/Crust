#!/usr/bin/env python3
# Figures behind the page's limits: the longest proof, the reader's work against the allowances of the quantum reductions,
# and what further bits of the round error buy. Logarithms are base 2.
import contextlib, io, re
from math import ceil, exp, log, log2 as lg
import rounds as C
from levels import shapes, bud

with contextlib.redirect_stdout(io.StringIO()):
    import reader

LAM = 134
W = {r[2]: r for r in shapes() if r[:2] == (LAM, 72411) and r[3] == bud(r[2])}
front = lambda slots: 13021 + 485 * (C.cl(slots) - 4)
size = lambda r: C.tower(r[0], r[4], r[5], None, 0)[0] + front(r[2])

# ---- the longest proof
most = 512 + 30 - 7  # bits of one round's code: the unary part with its end, and g - 7 further bits
print('nonce code: at most %d bits a round; two bytes of length hold %d rounds' % (most, 65535 * 8 // most))


def most_siblings(t, n):
    "Merkle siblings when t paths share as few nodes as possible."
    s = 0
    while n > 1:
        s += 2 * min(t, (n + 1) // 2) - min(t, n)
        n = (n + 1) // 2
    return s


ROUNDS = 540  # an estimate: 64 in the opening, and about 475 in the front
late = ROUNDS * (512 - 1 / (1 - exp(-0.5))) / 8
paths = 32 * sum(most_siblings(s[4], s[3]) - C.sib(s[4], s[3])[0] for s in W[912][5])
mean = size(W[912])
print(
    '912 slots, kB: mean %.1f, late nonces in %d rounds %.1f, paths %.1f, longest %.1f'
    % (mean / 1e3, ROUNDS, late / 1e3, paths / 1e3, (mean + late + paths) / 1e3)
)
# A unary part is at most geometric with ratio exp(-1/2). Chernoff's bound at s = 1/4.
r, s, n = exp(-0.5), 0.25, 600
x = ceil((n * log((1 - r) / (1 - r * exp(s))) + 256) / s)
extra = (x - n * r / (1 - r)) / 8
print(
    'unary parts of %d rounds: sum at least %d with probability at most exp(-256); else at most %.1f kB'
    % (n, x, (mean + paths + extra) / 1e3)
)

# ---- the reader on the fullest chain, counted as honest_work.py counts J's, for the type with K = 1,022
GROW, N = 1.49, 2.0**38
text = open('../../quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.out').read()
check = [2 ** float(v) for v in re.search(r'^W:.*?relay and validate +(\S+) +(\S+)', text, re.M | re.S).groups()]
count = {n: reader.count(map(reader.level, W[n][5])) for n in W}


def worst_share(cost, least, types=1):
    "The largest cost a transaction. A list takes the first entry that holds it, and each type fills its slots up to a multiple of 16."
    out = 0
    for below, slots in zip([0] + sorted(W), sorted(W)):
        units = below // 16 + 1
        m = min(types, units)
        out = max(out, cost(slots) / max(m + 16 * (units - m), least))
    return out


for types in (1, 8):
    v = [
        N * (worst_share(lambda n: GROW * (2 ** count[n][0] / p + 2 ** count[n][2]), 1, types) + c + 32)
        for p, c in zip((156, 41), check)
    ]
    print('reading the fullest chain, %d type(s) a list: steps in words %.1f, in gates %.1f' % (types, *map(lg, v)))


def queries(n):
    "Columns and trees, grinding, the verifier's 64 tries a round, and the records."
    g = 1100 * 2 ** (LAM - 128) + 64 * ROUNDS + 32 * n
    for s in W[n][5]:
        g += 2 ** s[5] + ((C.cl(s[0]) + 1) * 2 ** s[6] + 2 ** s[8] if len(s) > 6 else 0)
    return GROW * 2 ** count[n][2] + g


print("queries to G' a transaction, in lists of eight or more: %.1f" % lg(worst_share(queries, 8)))
print('lookups for a record alone in its proof: %.1f' % lg(GROW * 2 ** count[16][2] + 16))

# ---- further bits of the round error
q, Q, N1, p0 = 2.0**63, 2.0**63 + 2**60.5, 2**13, 2.0**-256
for lam in (132, 134):
    L = 2 * q + (2**60.5) ** 0.5
    k = (L * 2 ** (-lam / 2) + 8 * (N1 * Q**3 * p0) ** 0.5) ** 2 + (4 * Q + 29 * Q**3) * p0
    print('error 2^-%d: the bound of Theorem R(b) at 2^63 queries %.1f' % (lam, lg(k)))
print('Theorem R(a): the digest term passes the first at %d, and reaches 1/2 at %d' % (255 - LAM, 254 // 2))
print('912 slots at 2^-132: %.1f kB' % (size(next(r for r in shapes() if r[:3] == (132, 72411, 912))) / 1e3))
for slots, other in ((912, 152.9), (80, 102.5)):  # J retuned on count (j'), from the page's table
    print("saving against J retuned on count (j'), %d slots: %.1f%%" % (slots, 100 - size(W[slots]) / other / 10))
