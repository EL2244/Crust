"""How far Lean's quantum bound for joined Glaze at 228 bits lies over the search among challenges (proofs/pingo-quantum.md, section 8).

Run: python3 glaze_quantum_over_search.py
The bounds and their constants are those of lean/Glaze/Game/Quantum: InFigures (third and fourth bound) in At228/Quantum/Statement/Joined.lean,
Summed in Statement/Summed.lean at the constants of At228/Quantum/Statement/Summed.lean, and keyRoot in Statement/Joined.lean.
R is 1.55 for the dealer of Glaze/Game/Statement/Closed.lean, and Sized allows up to 3. The remainder of the heavy draws is 2^-272 for each of 2^72 attempts.
Supposed, as in the text: the search among challenges, D Q / 2^225, makes up the lattice terms, and the advantages against the engine are 0.
"""
from math import log2, sqrt

Q, D = 2.0**128, 2.0**64
key = lambda r, x: sqrt(2**0.56 * r * (x + 2.0**72 * 2.0**-272 + 2.0**-180))
third = lambda y: 1.0003 * (y * y + 2 * (3.25 / 2**18) * y) + 2**-32.6
fourth = lambda y: 1.0003 * (sqrt(y * y + 10.58 / 2**36) + 78 / 2**32)**2 + 1.001 / 2**66
summed = lambda z: 1.0003 * (z * z + 2 * (3.25 / 2**18) * z) + 2**-32.6 + 2.0**-100
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fails"

search = D * Q / 2.0**225
print(f"search among challenges at Q = 2^128, D = 2^64: 2^{log2(search):.1f}")
print("R | calls and layers for a query | lattice terms | fourth bound, bits over the search | one sum, bits over the search")
for k in (1, 2, 4):  # a slot of one call of H, or of two calls, takes twice as many single queries in as many layers (Quantum.Unrolls)
    x = k * k * search
    for r in (1.55, 3):
        a, b = fourth(key(r, x)), summed(sqrt(2**0.56 * r * x))
        print(f"{r} | {k} | 2^{log2(x):.1f} | 2^{log2(a):.2f}, {log2(a / search):.2f} | 2^{log2(b):.2f}, {log2(b / search):.2f}")

heads = lambda r: (round(log2(fourth(key(r, search))), 1), round(log2(third(key(r, search))), 1)) == (-31.1, -30.2)
print("check, the two figures in the head of At228/Quantum/Statement/Joined.lean at R = 1.55:", word(heads(1.55)))
print("control, the same at R = 3:", must_fail(heads(3)))
print("check, with no lattice term both bounds give the sum 2^-32.6:", word(all(round(log2(f(0)), 1) == -32.6 for f in (fourth, summed))))
