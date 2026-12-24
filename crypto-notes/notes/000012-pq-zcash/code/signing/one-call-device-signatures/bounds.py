"""Round errors, verifier calls, reply bytes and the oracle terms of Theorem 1 of one-call-device-signatures."""
from fractions import Fraction as Fr
from math import ceil, comb, log2

L = lambda x: log2(x.numerator) - log2(x.denominator)
S = 2**94                          # sessions
TRIES = 2**9 + 2**5 + 2**10 + 31 * 2**3   # mean nonce tries in a run

for t in (23, 24, 26):
    N, k = 64 * t, t + 19
    q, r = divmod(k - 1, t)
    columns = Fr(q**(t - r) * (q + 1)**r, 64**t)
    degree = Fr(comb(N, k + 1) * 36 * 18, 2**448)
    last = max(columns + Fr(3, 2**192), Fr(7, 2**128)) / 2**10
    eps = max(degree, last, Fr(63, 2**137), Fr(6, 2**133), Fr(2, 2**131))
    chain = 1 + ceil(t / 2) + ceil((7 * k + 1) / 8) + 32 + ceil((2 * k + 17) / 8)
    reply = 8 * (32 * t + 7 * k + 1 + 5 * 26 + 3 * 6 + 2 * k + 17 + 32 * t)
    collide = 228 * t * S * S / 2**257
    short = sum(comb(t, i) * Fr(1, 64)**i * Fr(63, 64)**(t - i) for i in range(2 * t - k + 1, t + 1))
    print(f"t = {t}: N = {N}, k' = {k}, k_V = {7 * t + 2 + chain}, reply {reply} bytes")
    print(f"  degree test 2^{L(degree):.2f}, last round 2^{L(last):.2f}, eps / 2^-130 - 1 = {float(eps * 2**130 - 1):.2e}")
    print(f"  honest trees collide 2^{log2(collide):.2f}; mean of 128^|Z|, less 1, 2^{log2(127 * collide):.2f}")
    print(f"  two openings show fewer than k' columns: {float(short):.2e}")
    print(f"  calls of a faulted session, at most {36 * t + chain + 2 + 128 * TRIES + 192 * t + 27 * t}"
          f" (Proposition 4 allows {2**18 - 2**14})")

bound = lambda q: q / 2**130 * (1 + 2**-49) + q * q / 2**257 + 6 * q * S / 2**256
for a in (0.5, 1):
    lo, hi = 100.0, 140.0
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if bound(2**m) < a else (lo, m)
    print(f"oracle terms reach {a} at 2^{lo:.2f} queries")
print(f"least ratio of work to bound 2^{min(log2((2.0**e + S) / bound(2.0**e)) for e in range(129)):.2f};"
      f" sessions add 2^{log2(6 * S) - 256:.2f} per query and 2^{log2(2**80 + 2**60 + 3) - 256:.2f} in all")
print(f"the prover gives up 2^{max(log2(34) + 2**(g + 7) * log2(1 - 2**-g * (1 - 2**-63)) for g in (3, 5, 9, 10)):.2f};"
      f" mean tries {TRIES}")
print(f"a leaf input repeats 2^{log2(S * (2**128 + 3 * 64 * 26 * S)) - 576:.2f};"
      f" two 256-bit session keys would agree 2^{log2(S * S / 2) - 256:.0f}")
