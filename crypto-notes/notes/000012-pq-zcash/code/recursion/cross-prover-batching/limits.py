# The limits of the bounds: quantum ceilings, the honest parties' load, zero knowledge, what sizes the row proof, and
# the bias of the batch proof's columns. Errors and grinding come from bits.py, sizes and times from row_sizes.py.
import contextlib, io, os, sys
from math import ceil, comb, e, log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    import bits, row_sizes


def half(f):  # log2 T at which f reaches 1/2
    lo, hi = 0, 260
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if f(2.0**m) > 0.5 else (m, hi)
    return lo


def state(t, size, K1, s, words, b):  # as S in bits.py
    D, l = 108 + t, t * size
    a, m = D - 1 + s, ceil((words - 72) / 72)
    eps = [1152 - log2(m * comb(l, D + 1)) + log2(comb(a, D)), 128 - log2(127), 128 - log2(2 * K1 + 128)]
    leaves = l * ((32 + 2 * words) // 168 + 1)  # salt and column, at rate 168
    nodes = t * (size - 1) // 3  # trees of arity 4
    return dict(l=l, K=1, eps=eps + [-t * log2(a / l)], b=b, W=[126.5], calls=leaves + nodes, c=256)


W15 = log2(16 / e) + 256 * 15 / 16 - 1 - 1 / 16
S12 = state(16, 1024, 516, 8, 800, [0, 8, 11, 17])
S24 = state(14, 4096, 1032, 128, 1312, [0, 8, 12, 19])
# a leaf of the row proof has 792 bytes, at rate 136, under a binary tree
ROW = dict(l=2**16, K=15, eps=bits.ep, b=[0, 0, 0, 16], W=[254.5, W15], calls=2**16 * 7, c=512)
PROOFS = (('state proof, 12 rounds', S12), ('state proof, 24 rounds', S24), ('row proof', ROW))


def terms(P, x, n=0):
    # Theorem F1 for an attacker with x calls and x queries, beside n honest proofs: each adds its hashing to T and
    # one fork state to each round. Returns the term of the round errors, the collision term and the rest.
    K, l, b = P['K'], P['l'], P['b']
    nonces = sum(2**y for y in b)
    T, Q = x + n * (P['calls'] + 2 * nonces), x + n * nonces
    forks = [x / 2**y + n for y in b]
    t1 = 4 * T * (1 + 4 * (K * l + 1) * forks[0])
    t2 = 4 * T * (1 + forks[0] + (24 * K - 1) * sum(forks[1:]))
    rounds = 4 * K * sum(f * 2**-y for f, y in zip(forks, P['eps']))
    return rounds, (t1 + 8 * t2) * sum(2**-w for w in P['W']), Q / 2**128 + 4 * Q * Q / 2**256


print('Quantum ceilings: k-way collisions of 256-bit values at N^((1 - 1/(2^k - 1))/2) queries')
for name, P in (PROOFS[0], PROOFS[2]):
    w = 128 * (1 - 1 / (2 ** (P['K'] + 1) - 1))
    worst = min(x + y for x, y in zip(P['eps'], P['b']))
    print(
        f"  {name}: W = 2^{w:.1f}, the term 16 K l Q T / W gives {(w - 1 - log2(16 * P['K'] * P['l'])) / 2:.2f} bits;"
        f" a lucky challenge takes 2^{worst / 2:.1f}"
    )

print('Honest load')
YEAR = 365.25 * 86400
for name, P in PROOFS:
    nonces = sum(2**y for y in P['b'])
    unit = P['calls'] + 2 * nonces
    print(f"  {name}: 2^{log2(unit):.2f} calls and queries per proof, 2^{log2(nonces):.2f} of them queries")
    for years, rate in ((10, 10), (50, 100)):
        n = years * YEAR * rate
        plain = 16 * P['K'] * P['l'] * n * nonces * n * unit * sum(2**-w for w in P['W'])
        print(
            f"    {years} years at {rate} per second: time 2^{log2(n * unit):.1f}; 16 K l Q T / W = 2^{log2(plain):.1f};"
            f" with fork states counted, collision term 2^{log2(terms(P, 0, n)[1]):.1f} alone,"
            f" {half(lambda x: sum(terms(P, x, n))):.2f} bits against {half(lambda x: sum(terms(P, x))):.2f}"
        )

print('Zero knowledge: Theorem F2 at n_s = 2^30 and Q = T')
ns = 2.0**30
for name, P in PROOFS:

    def adv(T, quadratic):
        d = T / 2**256 + quadratic * T * T / 2 ** (P['c'] + 1)
        first = ns * (d + T / 2**256)
        if P['K'] == 1:
            first = ns * d + 2.4 * (T + 50 * ns * sqrt(T)) / 2**126.5 + 5 * ns * T / 2**256
        return first + ns * (P['l'] + 1) * d + ns * T / 2**256

    print(
        f"  {name}: {half(lambda T: adv(T, 1)):.1f} bits; with delta = T / 2^256, {half(lambda T: adv(T, 0)):.1f} bits"
    )

print('The row proof at K = 15')
print(
    f"  round errors alone {half(lambda x: terms(ROW, x)[0]):.1f} bits, collision term alone"
    f" {half(lambda x: terms(ROW, x)[1]):.1f}"
)
print('  grinding bits for an error of 2^-128 in rounds 2 to 4:', [ceil(128 - x) for x in ROW['eps'][1:]])
t = next(t for t in range(16, 32) if t * log2(t * (2**16 // t) / 860) + 16 >= 128)
shape = (376, 256, 93, t)
upload, calls = row_sizes.count(*shape)
print(
    f"  or {t} openings in strata of {2**16 // t}, at 16 bits: error {t * log2(t * (2**16 // t) / 860) + 16:.1f} bits,"
    f" upload {upload} bytes, {calls} calls, aggregator {sum(row_sizes.ms(*shape)):.2f} ms"
)

print('Columns drawn by reducing 64 bits modulo the length: the longest level, with t taken as if nothing were ground')
n = 4096 * 768 // 4 * 2  # 24-round state proofs, 768 calls after padding, 4 calls per column, rate 1/2
t = ceil(128.01 / -log2(0.75 + 1 / n))
print(f"  length {n}, at most {t} columns: the factor (1 + n / 2^64)^t is below 1 + 2^{log2(1.001 * t * n) - 64:.1f}")
