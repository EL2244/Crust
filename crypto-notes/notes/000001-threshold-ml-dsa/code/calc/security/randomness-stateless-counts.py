"""Counts for security/randomness-stateless.md: the field of a check, resets against majority Moulin's check, and the Keccak calls that a proof would hold.

Run: python3 randomness-stateless-counts.py
1. The error of one check on M products is (M + 4 log2 M + 8) over the size of the field. The term is that of Theorem 1 of proofs/stateless.md, for the field over q, and is carried over to P.
2. Algorithm 2 of specs/moulin-majority.md with hashed coins. A false sum in step 2 changes the coin of the first fold, and a false sum in step 4 the last coin.
   M2 + 1 last coins give the M2 entries of the second fold, and each entry gives eight equations in M1 factors. randomness-stateless-moulin-coins.py plays this.
3. to 5. A call is one Keccak-f permutation, which gives 136 bytes of a stream. The sizes come from the specifications that each part names.
"""
import importlib
import sys
from math import ceil, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(CALC / "moulin"), str(CALC / "rime")]
majority, unaided, rime = (importlib.import_module(name) for name in ("_majority_model", "costs", "_table"))
Q, P, RATE, DRAW = majority.Q, majority.P, 136, 16
calls = lambda size: ceil(size / RATE)

print("1. The field of a check, for an error under 2^-192")
error = lambda m, p, degree: log2(m + 4 * log2(m) + 8) - degree * log2(p)
for name, p, counts in (("P", P, (("a block of four attempts of majority Moulin", 4 * majority.PRODUCTS), ("a batch of 32", 32 * majority.PRODUCTS))),
                        ("q", Q, (("the cap of Theorem 1 on the Gyre circuit", 2**18),))):
    for what, m in counts:
        least = next(d for d in range(1, 20) if error(m, p, d) < -192)
        print(f"over {name}, {what}, {m:,} products: least degree {least}, error 2^{error(m, p, least):.1f}; "
              f"one degree less: 2^{error(m, p, least - 1):.1f}")
    most = max(e for e in range(1, 60) if error(2**e, p, least) < -192)
    print(f"degree {least} over {name} serves up to 2^{most} products")

print("2. Resets against majority Moulin's check")
D = majority.E
resets = lambda m1, m2: ceil(m1 / D) * (m2 + 1)
for k in (4, 32):
    m = k * majority.PRODUCTS
    m1, m2 = majority.folds(m)
    print(f"batch of {k}: {m:,} products, folds {m1:,} and {m2:,}; {ceil(m1 / D)} first coins times {m2 + 1:,} last coins are {resets(m1, m2):,} resets")

print("3. Graupel: calls for the streams of dither and pads behind one party's share of w (specs/graupel.md, sections 10 and 12)")
dither = [count * 20 * DRAW for count in (1280, 1536)]  # Noisy sums 20 draws for each value
pad = 1536 * 3 * 2**23 / Q                              # Uniform reads three bytes, and drops values of q or more
for t in (3, 17, 67):
    streams = sum(map(calls, dither)) + (t - 1) * calls(pad)
    print(f"T = {t}: dither {sum(map(calls, dither)):,}, pads {(t - 1) * calls(pad):,}, together {streams:,}; "
          f"{streams + t + t + 1:,} with a call for each key and for the first block of each input")
print(f"not counted: the tie to a commitment on the share, where a hash of its 322,560 bytes takes {calls(322560):,} more, and the mask of the body, {calls(1536 * 2)}")

print("4. Unaided Moulin: a batch of four attempts (specs/moulin-unaided-engine.md, Tables 3 and 5)")
for t, n in unaided.CELLS:
    sent = unaided.batch_run(t, 4, unaided.HASHED)[0]
    print(f"{t} of {n}: {sent / 1e6:.1f} MB sent, the length of {calls(sent):,} calls")
N, (ciphertexts, pairs, _) = unaided.N, unaided.EXPECTED[4]
short = 6 * N + (6 + 6 + 32) * 1024 + 2 * 42 * 128      # values from Small
draws = {"noise of the ciphertexts": ciphertexts * N * 17, "masks of the products": pairs * N * 45,
         "all other rows": short + 256 * (22 + 6 + 6) + 24 * 51 + 2 * N * 14 + (short - 2 * N) * 3 + 2 * N * 16}
for what, count in {**draws, "Table 3 in all": sum(draws.values())}.items():
    print(f"{what}: {count:,} table draws, {calls(count * DRAW):,} calls")
print(f"{ciphertexts} ciphertexts and {pairs} pairs of {N:,} coefficients; uniform values, dithers and pads are not counted")

print("5. Rime with a proof for each nonce: the statement of one signer (specs/rime.md, section 9 and Table 1; specs/rime-variants.md, section 3)")
for name, pieces in (("STOCK_65", "stock pieces"), ("MASKED_65", "Gaussian pieces")):
    for r in (rime.row(name, 2, 3), rime.row(name, 3, 5)):
        print(f"{r.cell}, {pieces}: {r.K} nonces, {64 * 5 * r.K + 2:,} calls with those for the key and its identifier, {64 * 44 * r.K:,} table look-ups")
