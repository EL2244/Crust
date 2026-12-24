"""Why the run name must fix the constants. The server adds p(a X^-i c_chi + b) to an honest run before the last switch,
and sees only whether the client continues. The model keeps the phases: the switch divides by q and adds a little noise."""
import random
random.seed(2)
n, J, p, Q, q, BM, NOISE = 32, 4, 257, 2**61 - 1, 2**20 + 7, 4096, 40
sh = lambda a, i: [a[(j + i) % n] * (1 if j + i < n else -1) for j in range(n)]  # X^-i a
mul = lambda a, b: [sum(a[i] * (b[j - i] if i <= j else -b[n + j - i]) for i in range(n)) for j in range(n)]
s, c1 = [random.randint(-1, 1) for _ in range(n)], [random.randrange(Q) for _ in range(n)]
f = [random.randrange(p) + p * round(random.gauss(0, 3.2)) for _ in range(n)]  # the phase of c_chi
c0 = [(x + y) % Q for x, y in zip(f, mul(c1, s))]
honest, asked = [random.randint(-2000, 2000) for _ in range(J)], 0             # in units of p
def continues(a, i, b):
    global asked; asked += 1
    return all(abs(honest[j] + round(a * sh(f, i)[j] / q) + b[j] + random.randint(-NOISE, NOISE)) <= BM for j in range(J))
def edge(a, i, b, j, span):  # the largest offset on coefficient j that still passes
    lo, hi = -span, 2 * BM
    while hi - lo > 8:
        mid = (lo + hi) // 2; t = list(b); t[j] += mid
        lo, hi = (mid, hi) if continues(a, i, t) else (lo, mid)
    return lo
center = [edge(0, 0, [0] * J, j, 0) - BM for j in range(J)]  # offsets that move the honest phases to about zero
guess, err = [0.0] * n, 16.0 * p
while err > 0.4:  # each pass scales what is still unknown to a quarter of the range
    a = int(q * BM / 4 / err); new = []
    for i in range(n):
        b = [center[j] - round(a * sh(guess, i)[j] / q) for j in range(J)]
        new.append(guess[i] + (BM - edge(a, i, b, 0, 0)) * q / a)
    guess, err = new, err * 4 * (2 * NOISE + 16) / BM
A = [[(c1[j - i] if i <= j else -c1[n + j - i]) % Q for i in range(n)] + [(c0[j] - round(guess[j])) % Q] for j in range(n)]
for k in range(n):
    r = next(r for r in range(k, n) if A[r][k]); A[k], A[r] = A[r], A[k]; w = pow(A[k][k], -1, Q); A[k] = [x * w % Q for x in A[k]]
    for r in range(n):
        if r != k: m = A[r][k]; A[r] = [(x - m * y) % Q for x, y in zip(A[r], A[k])]
print(f"phase recovered: {[round(g) for g in guess] == f}; key recovered: {[(r[n] + 1) % Q - 1 for r in A] == s}; requests: {asked}, degree {n}")
