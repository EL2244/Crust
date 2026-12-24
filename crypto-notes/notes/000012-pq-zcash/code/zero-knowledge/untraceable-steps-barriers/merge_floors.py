# Figures for traceless merges: members served by a canonical trie (Lemma 3), the bound of Theorem 12,
# the losses and budgets in Theorem 14, and the bytes of Section 6.
import random
from math import ceil, comb, e, log, log2, sqrt

# Sizes of the logged design, in kB: merge proofs on one and on four inputs, an approval proof,
# and what a merger hands on for each payment besides its top proof.
ONE, FOUR, APPROVAL, EACH = 109, 232, 30, 1.2
handed_on = lambda tau: (FOUR + EACH * tau) / 1e3


def trie(keys, depth, nodes, lowest):
    """Four-way trie on sorted 62-bit names; up to four names make one node. A node is the set of names below it.
    lowest[k] is the lowest node above k."""
    if len(keys) == 1:
        return
    parts = [[k] for k in keys]
    while len(keys) > 4:
        parts = [[], [], [], []]
        for k in keys:
            parts[(k >> (60 - 2 * depth)) & 3].append(k)
        depth += 1
        parts = [q for q in parts if q]
        if len(parts) > 1:
            break
    node = (keys[0], keys[-1], len(keys), sum(keys))
    nodes.add(node)
    for q in parts:
        if len(q) == 1:
            lowest[q[0]] = node
        else:
            trie(q, depth, nodes, lowest)


print('Lemma 3: four-way trie on 910 payments')
R = random.Random(2)
for p in (0.5, 0.9, 0.99):
    served = term = members = reused = total = 0
    for _ in range(400):
        S = sorted(R.getrandbits(62) for _ in range(910))
        T = sorted(R.sample(S, round(p * 910)))
        A, low, B = set(), {}, set()
        trie(S, 0, A, low)
        trie(T, 0, B, {})
        served += sum(low[k] in B for k in T)
        term += sum(p ** (low[k][2] - 1) for k in T)
        members += len(T)
        reused += len(A & B)
        total += len(A)
    print(
        f'  p {p}: served {served/members:.2f}, mean of p^(|J|-1) {term/members:.2f}, merge proofs reused {reused/total:.2f}'
    )

print('Theorem 12: pool of 1,024, three added points per payment, Q = 2^96, N = N\' = Q/8m, errors of the scheme zero')
Q, n = 2**96, 1024
for name, tau, m, second in (
    ('64', 64, 2**25, 2 * (64 / n) * 3),
    ('512, equal sets', 512, 2**28, 1 / 3),
    ('512, nested sets', 512, 2**28, 1 / 2),
):
    N, p = Q // (8 * m), tau / n
    rest = 2 * sqrt(m * n * 3 * n / (p * e * N)) + (n // tau) * m / (2 * e * N) + m / (e * N)
    k = (1 - second - rest) * tau - 2
    print(
        f'  batch {name}: second term {second:.3f}, other terms {rest:.4f}, bodies {k:.1f}, '
        f'MB at {ONE} kB {k*ONE/1e3:.1f}, at {APPROVAL} kB {k*APPROVAL/1e3:.1f}, logged design {handed_on(tau):.1f}'
    )
print(f'  second term 2pv\'/n for a batch of 64: {2/16*3} at three added points, {2/16*8} at eight')


def bodies(logQ, tau, m, second, bits=None):
    """The bound of Theorem 12 in bodies at Q = 2^logQ, with the last term of sh if the shortest string has that many bits."""
    N, p = 2**logQ / (8 * m), tau / n
    rest = 2 * sqrt(m * n * 3 * n / (p * e * N)) + (n // tau) * m / (2 * e * N) + m / (e * N)
    return (1 - second - rest - (2.0 ** (2 * logQ - bits) if bits else 0)) * tau - 2


rows = ((64, 2**25, 3 / 8), (512, 2**28, 1 / 3), (512, 2**28, 1 / 2))
grid = [x / 1000 for x in range(70000, 100001)]
print(f'  batch 64 at Q = 2^88 and 2^84: bodies {bodies(88, *rows[0]):.1f} and {bodies(84, *rows[0]):.1f}')
print('  void below Q = ' + ', '.join(f'2^{min(x for x in grid if bodies(x, *r) > 0):.1f}' for r in rows))
print(f'  last term of sh: 2^{2*96-256} at Q = 2^96 and 256 bits; batch 64 at 192 bits and Q = 2^92: ', end='')
print(f'bodies {bodies(92, *rows[0], 192):.1f}')
longest = max(b for b in range(160, 257) if all(bodies(x, *rows[0], b) <= 0 for x in grid))
print(f'  batch 64 is void at every Q up to {longest} bits')

print('Theorem 14: n = 910, eps = 2^-46. Share lost to mu and delta at the best delta and gamma+eps_s = 1e-6;')
print('  the part of it that stays however small gamma+eps_s is')
n, eps = 910, 2.0**-46
for p in (0.9, 0.99):
    tau = round(p * n)
    for r in range(1, 8):
        zeta = comb(n - tau, r) / comb(n - 1, r)
        # mu <= c1 delta + c2; the least value of c1 delta + 2g/delta is 2 sqrt(2 c1 g)
        c1, c2 = (
            (3.3 * p / (1 - p), sqrt(3.3 * eps * p / (1 - p))) if r == 1 else (2.2 / zeta**2, sqrt(2.2 * eps) / zeta)
        )
        lost = c2 + 2 * sqrt(2 * c1 * 1e-6)
        print(
            f'  p {p} r {r}: lost {lost:.2g}{" (vacuous)" if lost >= 1 else ""}, stays {c2:.2g}{" (vacuous)" if c2 >= 1 else ""}'
        )

print('  budgets at r = 1 and 2^19 calls per member, counting Up and V together as one run on the pool')
for p in (0.9, 0.99):
    tau = round(p * n)
    delta = sqrt(2e-6 / (3.3 * p / (1 - p)))
    logQ = log2(1200 * log(20 / eps) / delta * ((n - tau) * tau + n) * 2**19)
    print(
        f'  p {p}: delta {delta:.2g}, Q 2^{logQ:.1f}, bits for a last term of 1e-6 {ceil(2 * logQ + log2(1e6))}, '
        f'N_delta 2^{log2(2 * log2(2 * tau) / delta):.1f}'
    )

print('Section 6: Theorem 21 at 112 bits; its bound on the mean cost, less an allowance of 112+60 bits per member')
for w in (32, 60):
    worst = w * (112 + 1) / 2
    b = worst - 0.73 * w - (112 + 60) / 8
    print(
        f'  {w}-byte digests: costliest view {worst:.0f} B, per member {b:.0f} B, allowance {(112+60)/8/worst:.1%}; '
        f'cuts on 910: {(910-2)*b/1e6:.1f} MB; merge of 455 at shares 1/2 and 2/3: '
        f'{(455/2-2)*b/1e6:.1f} and {(455*2/3-2)*b/1e6:.1f} MB'
    )
print(f'  logged design: {handed_on(910):.1f} MB for 910, {handed_on(455):.1f} MB for 455')
