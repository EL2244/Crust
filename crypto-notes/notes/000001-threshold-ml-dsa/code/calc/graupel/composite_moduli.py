#!/usr/bin/env python3
"""The moduli and chances of the checks in Graupel's key generation, its engine and resharing (security/composite-moduli.md, Table 1), and the sums that lie close to a wrap.

Run: python3 composite_moduli.py
Each chance has its home in the script of its proof, and this one reads it from the stored output that the row names. It computes the sizes of
moduli from the primes in those scripts, the terms that are one power, and the rooms under a wrap. Exponents of chances are rounded up, and rooms down.
"""
import re
from math import ceil, floor, log2, prod, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent

read = lambda path, pattern: [float(x.replace(",", "")) for x in re.search(pattern, (CALC / path).read_text()).groups()]
up = lambda x, d=1: f"2^{ceil(round(x * 10**d, 6)) / 10**d:.{d}f}"
down = lambda x, d: f"{floor(x * 10**d) / 10**d:.{d}f}"
N = r"(-?[\d.,]*\d)"

text = lambda path, pattern: re.search(pattern, (CALC / path).read_text(), re.S)[1]
q = [int(x) for x in re.findall(r"\d+", text("graupel/keygen.py", r"CHAIN = (\[.*?\])") + text("graupel/keygen.py", r"SPECIAL = (\[.*?\])"))]      # specs/graupel.md, section 4
p = [2**int(a) - int(b) for a, b in re.findall(r"2\*\*(\d+) - (\d+)", text("moulin/engine_figures.py", r" p=(\[.*?\])"))]                        # specs/moulin-unaided-engine.md, Table 2
PM = int(text("graupel/keygen.py", r"PM, q = (\d+)"))                                                                                          # the MAC prime
assert len(q) == 34 and len(p) == 4 and all(x % 197120 == 1 for x in q) and all(x % 32 == 17 for x in p)

print("check | modulus | passes with | source of the chance")
E, K = "moulin/engine_figures.out", "graupel/keygen.out"
projection, = read(E, r"log2 e\^62.5 0.54109\^256 " + N)
print(f"engine, short plaintexts | {', '.join(f'{log2(x):.1f}' for x in (prod(p), prod(p[:3]), p[1] * p[2]))} bits | 3 times {up(projection)} | {E}")
terms = read(E, r"log2 3 p_2\^-4 " + N) + read(E, r"log2 chance of one challenge " + N) + [-3 * log2(PM)]
print(f"engine, linking claims, challenges, opened values | primes of {log2(min(p)):.1f} to {log2(max(p)):.1f} bits, and {log2(PM):.1f} | {', '.join(map(up, terms))}, so {up(max(terms))} at most | {E}; P^-3")
errors, rows, t, shares = read(K, rf"projection 2\^{N}; claims on rows 2\^{N}, on t 2\^{N}, on shares 2\^{N}")
claims = re.search(r"claims at each prime \[(.*)\]", (CALC / K).read_text())[1].split(", ")
print(f"errors of the table | each group's product | {up(errors)} | {K}")
print(f"claims on ciphertexts | {len(q)} primes of {log2(min(q)):.1f} to {log2(max(q)):.1f} bits, {min(claims)} or {max(claims)} claims a prime | {up(rows)} | {K}")
print(f"claims on t; on shares | q; six primes | {up(t)}; {up(shares)} | {K}")
# The tie is 2^24 Gamma - W a modulo q0 q1 q2 (specs/graupel-keygen.md, section 2). Item (ii) of proofs/graupel-keygen.md, section 5, bounds the shift by 2^34.5 at T = 128.
for k in (3, 2):
    wrap = log2(prod(q[:k])) - 24
    print(f"rounding of s s*{', control' * (k == 2)} | {k} primes, {log2(prod(q[:k])):.1f} bits | a wrap needs a shift of 2^{wrap:.1f}, over the 2^34.5 of the test of sizes: {wrap > 34.5} |")
    assert (wrap > 34.5) == (k == 3)
mac, forty = read(K, rf"512 P\^-12 <= 2\^{N}; 3 P") + read(K, rf"forty tests: 2\^{N}")
print(f"MAC check | cubic extension of the MAC prime | {up(mac)} | {K}")
print(f"test of shares | Q, {log2(prod(q[:6])):.1f} bits | {up(forty)} | {K}")

print("\nsum | room under a wrap, bits | source")
c1, top = read("graupel/keygen.py", r"C1, C2, K = (\d+),")[0], read("graupel/keygen.py", r"A_LO, A_HI = \d+, (\d+)")[0]
share = (c1 * top + 63.5 * top**2) / PM
assert abs(share - read(K, rf"no wrap up to a_0 = \d+: {N} P")[0]) < 1e-5
print(f"the bit of the key test | {down(-log2(share), 5)} | {K}")
digits, = read(E, rf"room of P < 45\^8, bits {N}")
print(f"the digits of the MAC prime | {down(digits, 3)} | {E}")
# Secrets, projection masks, the masks of item (ii) and the bound of K4, as in graupel/keygen.py (proofs/graupel-keygen.md, section 5, Digits).
masks, secrets = read(K, rf"projection masks {N};") + read(K, rf"l1 norm of the secrets <= 2\^{N};")
sums = log2(PM / 2) - log2(2**secrets + sqrt(masks) * 2**31.5 + sqrt(128) * 2**34.5 + sqrt(183 * 2**70 * 128))
assert abs(sums - read(K, rf"room under P/2 at T = 128: {N} bit")[0]) < .006
print(f"the digit sums, T = 128 | {down(sums, 3)} | {K}")
