"""Round errors of the wallet proof (Appendix B) and of the signature (Lemma 9)."""
from math import ceil, comb, log2

w, k, queries, rho, A, ground = 332, 1568, 26, 193, 2347, 15
n, delta = queries * 2**11, rho - 1


def pin(k, A):                    # the three exponents of Theorem B2
    return (rho * (64 - log2(w)), log2(comb(n, k + 2 * delta + 1)), log2(comb(A - rho, k + delta)))


for name, args in (("as chosen", (k, A)), ("A* - 2", (k, A - 2)), ("k + 16", (k + 16, A))):
    one_set, sets, divisor = pin(*args)
    print(f"Theorem B2, {name}: {one_set:.1f} + {divisor:.1f} - {sets:.1f} = {one_set + divisor - sets:.2f} bits")

johnson = log2(n / k) / 2
print(f"bits per query: {log2(n / (A - 1)):.2f}, or {johnson:.2f} at the Johnson radius")
print(f"Theorem B4, query round: {ground - log2(((A - 1) / n)**queries + queries / 2**128):.2f} bits, "
      f"or {ground + queries * johnson:.1f} at the Johnson radius")
print(f"columns for 132 bits at the Johnson radius: {ceil((132 - ground) / johnson)}")
passed = k + 127 - 8              # a false g_2 can match all but [K:F] = 8 of k + 127 points
print(f"last-round cheater: passes at {passed} points, costs 2^{ground + queries * log2(n / passed):.1f}")
print(f"bytes: g {8 * (k + delta)}, h and g_2 {k + 2 * (k + 127)}, y in the clear {16 * k}")
print(f"Theorem B6, one attempt: 2^{(1 + log2(n) - 384) / 2:.1f}")
print(f"Lemma Link, wallet proof: 2^{log2(comb(n, rho)) - log2(comb(A - k - delta + 1, rho)) - pin(k, A)[0]:.1f}")
print(f"Lemma 9, round of gamma: 2^{log2(comb(1536, 44) * 6**2 * 18) - 2 * 192 - 64:.1f}")
print(f"Lemma 9, repeated input: 2^{log2(sum(comb(1536 >> h, 2) for h in range(6))) - 512:.1f}")
