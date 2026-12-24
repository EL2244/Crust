"""Values of the bounds in proofs/moulin-majority.md and in the notes on majority Moulin and its variants. Chances are printed as
powers of 2. Each formula is the one that the named section states.

Run: python3 majority-bounds.py
"""
from decimal import Decimal as D, getcontext
from math import comb, log2

import _majority_swap as swap
from _majority_model import LOPSIDED, P, Q, STANDARD, failed_sets, folds, packed_sizes

getcontext().prec = 60
two = lambda e: D(2) ** D(e)
lg = lambda x: f"2^{float(x.ln() / D(2).ln()):.2f}"


def key_term(y):
    """Section 4: the term for one key, at a sum y of the MLWE and SelfTargetMSIS advantages."""
    inner = D("1.04") * (y + two(-4900)) ** (D(511) / 512) + two(-134)
    return D("1.001") * (two(-1000) + D("1.02") * inner ** (D(4095) / 4096))


def on_bytes(q, depth, h, keys, y=D(0), z=D(0), psi=D(0)):
    """Section 6: q quantum queries in depth layers, h classical queries."""
    sigma = z + h / two(254) + two(-82) + psi + keys * key_term(y)
    return (D("2.001") * (depth * q / two(254)).sqrt() + two(-160) + sigma.sqrt()) ** 2


def changing(q, depth, h, keys, slots, z1=D(0)):
    """Section 8: the form for changing committees, with this count of ciphertexts whose coins may open."""
    f = z1 + slots * (((two(122) + 2 * h) / two(256)).sqrt() + 2 * (2 * depth * q / two(256)).sqrt()) ** 2
    sigma = D(4) / 3 * f + h / two(254) + two(-71) + keys * key_term(D(0))
    return (62 * f.sqrt() + D("2.001") * (depth * q / two(254)).sqrt() + two(-160) + sigma.sqrt()) ** 2


print("1. One key, ideal channels")
for e in (64, 100, 128, 160):
    x = key_term(two(-e))
    print(f"Y = 2^-{e}: key term {lg(x)}, loss {e + float(x.ln() / D(2).ln()):.2f} bits")
for e in (64, 100, 128):
    x = D("1.07") * two(-e) ** (D(511) / 512) + two(-133)
    print(f"plain form for FIPS 204's key, 1.07 Y^(511/512) + 2^-133 at Y = 2^-{e}: {lg(x)}, loss {e + float(x.ln() / D(2).ln()):.2f} bits")
for e in (19, 40, 59, 64):
    print(f"run term at 2^{e} runs: 2^-{329 - e} (degree 4: 2^-{153 - e})")
print("2. On bytes, hardness terms at 0, 2^23 keys, 2^32 layers")
for e in (128, 180):
    print(f"2^{e} queries of each kind: {lg(on_bytes(two(e), two(32), two(e), two(23)))}")
print(f"with completeness over 33 batches and online phases, 2^180 queries: {lg(on_bytes(two(180), two(32), two(180), two(23), psi=33 * two('-22.88')))}")
print(f"completeness is void from {2**22.88:.1e} batches")
searched = lambda e, keys, aims, calls=1: on_bytes(two(e), two(32), two(e), keys, 4 * calls**2 * two(32 + e - 225), 4 * calls**2 * two(32 + e + aims - 256))
for aims in (31, 39):
    print(f"generic search, Y = 4 D Q / 2^225 and Z = 4 D Q 2^{aims} / 2^256: one key {lg(searched(128, 1, aims))} at 2^128, {lg(searched(180, 1, aims))} at 2^180;"
          f" 2^23 keys {lg(searched(128, two(23), aims))}; with four calls a query {lg(searched(128, 1, aims, 4))} and {lg(searched(128, two(23), aims, 4))}")
print("2^23 keys, void from " + " and, with four calls a query, ".join(
    "2^%.1f" % next(e / 10 for e in range(1280, 2000) if searched(D(e) / 10, two(23), 39, calls) >= 1) for calls in (1, 4)))
print("3. Changing committees, 2^128 queries of each kind in 2^32 layers")
print(f"2^23 keys, 2^52 ciphertexts: {lg(changing(two(128), two(32), two(128), two(23), two(52)))};"
      f" one ciphertext: {lg(changing(two(128), two(32), two(128), two(23), D(1)))};"
      f" 2^10 keys, 2^41 ciphertexts: {lg(changing(two(128), two(32), two(128), two(10), two(41), two(-52)))}")
print("empty from 2^%.1f quantum queries" % next(e / 10 for e in range(1280, 2000) if changing(two(D(e) / 10), two(32), two(128), two(23), two(52)) >= 1))
print(f"failing coins, 8 (Q + 1)^2 delta over 2^20 keys with delta = 2^-174.8: empty from 2^{(174.8 - 23) / 2:.0f} queries")
print(f"pace periods until 33 cheating coordinators pass 2^22 resharings: {2**22 / (33 * 34):,.0f}")
print(f"rows that do not fit pass: 2^{log2(2944) - 16 * log2(P):.1f} (degrees 4 and 8: 2^{log2(max(2944 / P**4, 1280 / Q**8)):.1f})")
print("4. Statistical terms")
k1, k2 = folds(72329 * 32)
print(f"check: 2^22 / P^8 = 2^{22 - 8 * log2(P):.1f}; at degree 4, 2^22 / P^4 = 2^{22 - 4 * log2(P):.1f}; a batch of 32: 2^{log2((72329 * 32 + 2 * k1 + 2 * k2) / P**4):.1f}")
print("checked products in a batch of 32: unpacked {:,}; kappa 2: {:,}; kappa 5: {:,}".format(72329 * 32, packed_sizes(2, 32)[-1], packed_sizes(5, 32)[-1]))
print(f"P^-4 = 2^{-4 * log2(P):.1f}; 2 q^-8 = 2^{1 - 8 * log2(Q):.1f}")
worst = max(kappa * packed_sizes(kappa, 32)[4] / P + (folds(packed_sizes(kappa, 32)[-1])[1] + 1) / P**4 for kappa in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 26, 29, 32, 37, 43, 52))
print(f"an honest batch meets a zero source: at most 2^{log2(worst + 2**-40):.2f}")
print("5. Failed sets")
for t, n in ((3, 5), (17, 25), (86, 128)):
    f = (t - 1) // 2
    print(f"{t} of {n}: bound at j = f {failed_sets(t, n, f, f)}; keys before sets {f + 1}; ROAST beside N - T cheaters {n - t}")
print("17 of 25, j = 0 to 8: " + ", ".join(str(failed_sets(17, 25, 8, j)) for j in range(9)))
print(f"clean sets beside eight cheaters: one in {comb(25, 17):,}; draws with no repeat, mean {(comb(25, 17) + 1) / 2:,.0f}")
print(f"random draws under the plain swap of engines, at {swap.batch(17, 4)[0] / 1e6:.2f} MB a set, j = 1 to 8, MB: "
      + ", ".join(f"{swap.search(comb(25, 17) / comb(25 - j, 17)) / 1e6:,.0f}" for j in range(1, 9)))
print("the bound at 3.2 MB a failed set, j = 1 to 8, MB: " + ", ".join(f"{3.1 + 3.2 * failed_sets(17, 25, 8, j):,.0f}" for j in range(1, 9)))
print("6. The fallback of helped Moulin after two misses")
for name, p in (("standard", STANDARD), ("lopsided", LOPSIDED)):
    miss = (1 - p)**2
    print(f"{name} key: recalled for {100 * miss:.0f}% of signatures, {4 + 4 * (1 - p) + miss * (6 + 5 * (1 - p) / p):.1f} rounds;"
          f" attempts beside a cheater who spoils each short one, over calm: {1 + 2 * p:.1f}")
print(f"keys of pseudorandom secret sharing among 25 parties with f = 8: {comb(25, 8):,}")
