# Terms and small checks for the section on Rime in proofs/second-committees.md.
# Command, from code/: python3 calc/security/second-committees-rime.py
# Part 1 prints the small terms. Parts 2 to 4 are exact counts on toys. Each check has a control that must fail, but for the bounds 2^43 and 2^22 on fields of the ramp.
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb, log2

getcontext().prec = 60
getcontext().Emin, getcontext().Emax = -10**7, 10**7
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(Dec(x).ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
PI = Dec("3.14159265358979323846264338327950288419716939937511")
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"


def classical(N, ids, run, allruns, G, Qh=P(128), off=P(92), Qc=P(68)):
    """Theorem 1 of rime.md with all advantages 0, less the terms under 2^-200."""
    once = off ** 2 / P(385) + 3 * Qh ** 2 / P(513) + (allruns ** 2 + ids * Qh + (N + Dec("0.01")) * Qh * run) / P(256)
    return once + allruns * Qh / P(512) + G * (Qh / P(256) + N * N / P(512) + Qc * Qh / P(384))


def quantum(T, N, h, lD, ids, run, allruns, G, R1=None, falls=False, Q=P(128), n=P(90), Qc=P(68)):
    """Theorem 1 of rime-quantum.md with all advantages 0. R1 = None gives the printed terms at h honest parties."""
    D, k, s, ng = P(lD), T - 1, Q + n, P(10) * allruns + (0 if R1 is None else N * N + ids)
    B = lambda m, kappa: (2 * rt(D * Q * m) + rt(3 * ng * m)) ** 2 / P(kappa)
    col = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512)
    hide = B(ids, 256) + 2 * B(allruns, 512)
    once, lists = col + (G * Qc) ** 2 / P(385), (1 if R1 is None else N) * allruns ** 2 / P(255)
    e0, sd = Dec("1.01") * (run if R1 is None else N * R1) / P(256), Qc / P(384)
    erun = B(h, 256) + B(1 if R1 is None else 3, 256) + B(h * N, 512) + run / P(256) + N * N / P(511) + 3 * n * sd
    x = 2 * rt(D * Q * e0) + rt(G) * (2 * rt(D * Q * sd) + 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n))
    under = 2 * ng * e0 + G * (erun + P(-217))
    if falls:  # seeds, run strings and roles open at a fall: three uses of Hide, and the term for lists comes under the root
        ea, eb = Dec("1.01") * ids / P(256), Dec("1.01") * allruns / P(512)
        return once + ids ** 2 / P(256) + (rt(under + lists + 2 * ng * (ea + 2 * eb)) + x + 2 * rt(D * Q * ea) + 4 * rt(D * Q * eb)) ** 2
    return once + lists + hide + (rt(under) + x) ** 2


print("Part 1. log2 of the small terms, all advantages 0, N = 5")
base = classical(5, 5, P(24), P(24), P(24))
print(f"classical, printed counts: {lg(base):.1f}, under the printed 2^-101: {word(base < P(-101))}")
for ids, allruns in ((20, 24), (20, 64), (30, 64)):
    print(f"classical, 2^{ids} machines, 2^24 protected runs, 2^{allruns} runs in all: {lg(classical(5, P(ids), P(24), P(allruns), P(24))):.1f}")
print(f"control, 2^80 runs in all stay under 2^-101: {must_fail(classical(5, P(20), P(24), P(80), P(24)) < P(-101))}")
for lD, printed in ((40, -59.5), (64, -35.5)):
    old = max(lg(quantum(5, 5, h, lD, h, P(24), P(24), P(24) / h)) for h in range(1, 6))
    new = [lg(quantum(5, 5, 5, lD, P(20), P(24), P(24), P(24), R1=P(24), falls=f)) for f in (False, True)]
    even = lg(quantum(5, 5, 5, lD, P(20), P(24), P(24), P(24) / 5, R1=P(24) / 5))
    far = lg(quantum(5, 5, 5, lD, P(20), P(24), P(64), P(24), R1=P(24)))
    print(f"quantum, 5 of 5, 2^24 protected runs, depth 2^{lD}: printed {old:.1f} (meets Table 2 there: {word(abs(old - printed) < 0.06)}); "
          f"2^20 machines, R1 = Qg = 2^24: {new[0]:.1f}, with falls {new[1]:.1f} before the factor, beside 2^64 runs in all {far:.1f}; "
          f"runs spread evenly over places: {even:.1f}")
print(f"control, the printed terms at 2^25 runs meet Table 2: {must_fail(abs(max(lg(quantum(5, 5, h, 40, h, P(25), P(25), P(25) / h)) for h in range(1, 6)) + 59.5) < 0.06)}")
for lD in (40, 64):
    one = [lg(quantum(3, 5, 5, lD, ids, Dec(5), Dec(5), Dec(1), R1=Dec(1))) for ids in (Dec(5), P(10), P(20))]
    print(f"quantum, one key at 3 of 5, depth 2^{lD}, 5, 2^10, 2^20 machines: " + ", ".join(f"{x:.1f}" for x in one))
deal = lambda rows: max(comb(N - 2, T - 1) for T, N in rows if N > T)
small = [(T, N) for N in range(2, 6) for T in range(2, N + 1)]
print(f"a deal holds at most three seeds for N <= 5: {word(deal(small) <= 3)}; control, in the larger rows of suite 2: {must_fail(deal([(2, 6), (3, 7), (4, 7), (3, 8)]) <= 3)}; "
      f"seventeen prefixes under 2^-507: {word(17 <= 2**5)}; control, under 2^-508: {must_fail(17 <= 2**4)}; "
      f"small terms of (a) times 31: {lg(31 * classical(5, P(20), P(24), P(64), P(24))):.1f}")
print("bits of the guess, by places and by machines among 2^10 and 2^20: " + "; ".join(
    f"{T} of {N}: {log2(comb(N, T - 1)):.1f}, {log2(comb(2**10, N - T + 1)):.1f}, {log2(comb(2**20, N - T + 1)):.1f}" for T, N in ((2, 3), (3, 5), (2, 5), (5, 5))))
ids, N, v, r = 2**10, 25, 4, 16
R1 = ids * v * r // N
print(f"ramp, 2^10 machines in 4 lists of 25, 16 runs a place: slots {log2(ids * (N - 1) * R1):.1f} by the global cap, "
      f"{log2(ids * v * (N - 1) * r):.1f} by local caps, {log2(R1 * comb(N, 2)):.1f} as printed for one list with these runs")
rows = ((7, 10, 3), (9, 13, 4), (13, 19, 6), (17, 25, 8))
least, most = min(comb(N - f - 3, N - T + 1 - 3) for T, N, f in rows), max(comb(N - 1, T - 1) for T, N, f in rows)
print(f"ramp, all holder sets: an honest triple shares {least} hidden pieces or more, at least two: {word(least >= 2)}; control, at f + 3 corrupt: "
      f"{must_fail(min(comb(N - f - 6, N - T - 2) for T, N, f in rows) >= 2)}; an input has at most {most} seeds, "
      f"pairs of fields over five rows under 2^43: {word(comb(most, 2) * 25 < 2**43)}, fields under 2^22: {word(most * 5 < 2**22)}")

print("\nPart 2. The guess at 2 of 3 among 6 machines: the adversary names the list and the fallen place after all keys are drawn")
T, N, M = 2, 3, 6
plays = [(L, c) for L in permutations(range(M), N) for c in range(N)]
places = min(Fr(sum(c in U for _, c in plays), len(plays)) for U in combinations(range(N), T - 1))
machines = max(Fr(sum(set(L) - {L[c]} == set(J) for L, c in plays), len(plays)) for J in combinations(range(M), N - T + 1))
print(f"a set of places serves with chance {places} = 1/C(3,1): {word(places == Fr(1, comb(N, T - 1)))}; "
      f"control, a set of machines serves as often: {must_fail(machines >= places)} ({machines} = 1/C(6,2))")

print("\nPart 3. Lists of coins by place: the share of lists under which one input holds an unopened coin")
size, R1 = 9, 2
for N in (2, 3):
    lists = list(permutations(range(size), R1))
    one = Fr(sum(0 in x for x in lists), len(lists))
    share = 1 - (1 - one) ** N  # exact, since the N lists are independent
    print(f"N = {N}: share {share}, at most N R1 / (size - R1): {word(share <= Fr(N * R1, size - R1))}; "
          f"control, at most the bound for one field: {must_fail(share <= Fr(R1, size - R1))}")

print("\nPart 4. The ramp: each pair of runs has a slot")


def covered(rule):
    """Two parties with two runs each start in any order. A slot is a ciphertext toward a party that has started a run."""
    runs = list(product((1, 2), (0, 1)))
    for order in permutations(runs):
        slot = {a: any(b[0] != a[0] for b in order[:order.index(a)]) for a in runs}
        if not all(rule(slot[a], slot[b]) for a in runs for b in runs if a[0] < b[0]):
            return False
    return True


print(f"one of the two ciphertexts is a slot: {word(covered(lambda lo, hi: lo or hi))}; "
      f"control, the lesser party's is a slot: {must_fail(covered(lambda lo, hi: lo))}")
