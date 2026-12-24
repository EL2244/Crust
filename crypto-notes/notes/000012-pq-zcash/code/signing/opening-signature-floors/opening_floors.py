# Openings (Theorem 1) and one-time signatures (Theorem 5): a search in double precision for the longest proof
# or signature that is ruled out at 128 bits. The parameters of each entry go to openings.json, for check_entries.py.
import json
from math import log2 as L, lgamma, floor, ceil, log, comb

lC = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
down = lambda x, digits: floor(x * 10**digits) / 10**digits


def opening(k, alpha, logN, q, steer, log_inv_delta, omega, birthday, once):
    """Best (beta, J, M, a, Lambda, K, T) with q_O = 2N. omega maps Lambda to the length of the value."""
    N = 2.0**logN
    z = 2 * N + 2 * q
    best = (-1e9,)
    for t in range(1 if once else 16):
        for J in range(1, 40):
            for b in [1] + sorted({int(2 ** (i / 24)) for i in range(24, 24 * 26)}) + [int(N / 16 // J)]:
                M = J * b
                if b > 1 and M > N / 16:
                    continue
                Lam = J * L(N / b)
                if Lam + 5 > log_inv_delta or Lam > 128:
                    continue
                T = 2**128 * 7 / 64 * 2**-Lam * (1 - 1e-9) if once else 2 ** (128 - 2.3001 - t * 0.05)
                need = T / 2**128 + (T * T / 2**256 if birthday else 0)
                if need > 13 / 64:
                    continue
                K = 1 if once else ceil(need * 64 / 7 * 2**Lam * (1 + 1e-9))
                rest = T - N - M - (K + 2) * z
                if K > 2 ** (Lam + 2) or rest <= 0:
                    continue
                a = down(L(rest / ((0.7 * Lam + 6) * N)), 3)
                if L(z) - a > -1:
                    continue
                cap = (k - alpha - 3 * Lam - L(K) - 18) / M - L(q) - 6  # first form of (3)
                if b == 1:
                    cap = max(cap, k - alpha - J * L(2 * q) - 4 * Lam - 25)  # second form
                beta = floor(min((J + 1) * a - lC(q, J + 1) - 3, cap) - steer * L(3) - omega(Lam))
                best = max(best, (beta, J, M, a, Lam, K, int(T)))
    return best


def signature(bits, logN, q):
    """Best (beta, J, a) for messages of the given length, with q_O = 2N and T = 0.66 * 2^128."""
    N = 2.0**logN
    z = 2 * N + 2 * q
    best = (0,)
    for J in range(q):
        rest = (0.66 * 2**128 * (1 - 1e-9) - q) / sum(comb(q, j) for j in range(J + 1)) - 2 - 32 * N**J * z
        if 8 + J * logN > bits or rest <= 0:
            break
        a = down(L(rest / ((J * log(N) + 5) * N)), 3)
        best = max(best, (floor((J + 1) * a - lC(q, J + 1) - 3), J, a))
    return best


positions = lambda Lam: ceil((Lam + 5) / L(4 / 3))
objects = {  # entropy k, commitment alpha, log(1/delta), value length omega
    'poly256': (255 * 2**13, 256, 242, lambda Lam: 256),
    'poly384': (383 * 2**13, 384, 370, lambda Lam: 384),
    'set': (8191 * 254 - lgamma(8192) / log(2) - 1, 256, 241, lambda Lam: 255),
    'vector': (0.1887 * 2**20, 256, 1e9, positions),
}
rows = [  # object, q, steering calls, birthday term, point drawn once
    ('poly256', 1024, 0, False, False),
    ('poly256', 128, 128, False, False),
    ('poly256', 512, 512, False, False),
    ('poly384', 1024, 0, False, False),
    ('set', 1024, 0, False, False),
    ('vector', 1024, 0, False, False),
    ('poly256', 1024, 0, False, True),
    ('poly256', 1024, 0, True, False),
] + [(o, 1000, 1000, False, False) for o in objects]
entries = []
print(
    'object, q, steering calls, birthday term, drawn once: (log N, beta, J, M, a, Lambda, log K, log T); negative beta = vacuous'
)
for obj, q, steer, birthday, once in rows:
    k, alpha, ld, omega = objects[obj]
    line = []
    for logN in (13, 16, 18, 20, 24):
        beta, J, M, a, Lam, K, T = opening(k, alpha, logN, q, steer, ld, omega, birthday, once)
        line.append((logN, beta, J, M, a, round(Lam, 2), round(L(K), 2), round(L(T), 2)))
        if beta > 0:
            entries.append(
                dict(
                    kind='opening',
                    object=obj,
                    logN=logN,
                    q=q,
                    steering=steer,
                    birthday=birthday,
                    once=once,
                    beta=beta,
                    omega=omega(Lam),
                    J=J,
                    M=M,
                    a=str(a),
                    K=K,
                    T=T,
                )
            )
    print(obj, q, steer, birthday, once, line, flush=True)

print('signatures, N = 2^10: q, (message bits, beta, J, a)')
for q in (32, 512):
    line = [(bits,) + signature(bits, 10, q) for bits in (16, 32, 64, 67, 68, 87, 88, 256)]
    print(q, line)
    entries += [
        dict(kind='signature', logN=10, q=q, message=bits, beta=beta, J=J, a=str(a))
        for bits, beta, J, a in line
        if bits in (16, 32, 64, 68, 88)
    ]
print(
    'subset scheme, 130-bit secrets: (message bits, signature bits)',
    [(bits, 130 * min(s for s in range(1, 500) if comb(1024, s) >= 2**bits)) for bits in (16, 32, 64, 88)],
)
with open('openings.json', 'w') as f:
    f.write('[\n' + ',\n'.join(map(json.dumps, entries)) + '\n]\n')


def ratio(logN, logq, logz, logeps, kappa, logT, D):
    """The bound that Corollary 2 gives for a subvector commitment, divided by Theta."""
    N = 2**logN
    k0 = min(kappa, ceil(2.41 * (logT - logz + logeps)))
    S = min(logT - 5 - logz + logeps, k0 * L(4 / 3) - 5)
    A = (logT - logN - logq - L(0.7 * S + 7) - 1) * (floor(S / L(N + 1)) + 1) - 3
    x = A - k0 if D == 0 else A - (D + 1) * (2 * S + logq + 4 + k0)
    return x / (logT * min(kappa, logT + logeps) / L(N + 1))


print('Corollary 2 on a grid, against the constants 0.05 (D = 0) and 0.03 (D >= 1) of Corollary 3: D, least ratio')
for D, base in ((0, 64), (1, 128), (2, 128), (5, 128), (40, 128)):
    print(
        D,
        round(
            min(
                ratio(lN, lq, lq + 1 + e, le, kappa, ex * (D + 1) * max(base, 8 * (lN + lq + 1 + e + L(le))), D)
                for lN in range(1, 40)
                for lq in range(0, lN + 1, 2)
                for e in (0, 5)
                for ex in (1, 1.3, 4)
                for le in (2.42, 16, 1024)
                for kappa in list(range(24, 90, 3)) + [100, 300, 1000, 10**4, 10**6]
            ),
            4,
        ),
    )
