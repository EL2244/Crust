#!/usr/bin/env python3
"""The estimates of proofs/moulin-engines.md: MB that one party sends to prepare one attempt, in a batch of 32, on other engines.

Run: python3 engines.py
Counts are those of counts.py, attempts those of _moulin.py, and cited figures those of Table 1 of the proof file. The binary gates follow
specs/moulin-signing.md, section 5. Under sign chains three terms are rough: a leaky AND at three extended OTs and a tag, buckets of ten,
and 0.05 MB for openings. It needs only the standard library.
"""
from math import comb, log2

from _moulin import ATTEMPTS

N, LAM, EXT, WORD = 2816, 256, 32, 44       # coordinates of the nonce; base OTs; bits an extended OT; bits of P
SIGNS, FIELD, BITS, MACS = 22 * N + 764, 3 * N, 1165, 3 * 4518
LOADING, OPENED, BATCH = 35352, 585129, 32  # products to load the key and masked openings, both for a batch
MB = 8e6


def row(name, partner, flat):
    cells = [partner * (t - 1) + flat for t in (3, 17, 67)]
    print(f"{name}: {partner:.3g} a partner and {flat:.3g} flat; " + ", ".join(f"{c:,.1f}" for c in cells) + " at 3, 17 and 67 signers")
    return cells


def ring(slot):
    """Our engine's ciphertexts, product shares and openings for a batch, as engine_layouts.py counts them."""
    return (16384 * (slot * 167 + 48 * 176) + WORD * OPENED) / 8


assert BATCH * (FIELD + BITS + MACS) + LOADING == 776696
assert abs(ring(114) - (38989824 + 17301504 + 3218210)) < 1 < abs(ring(115) - ring(114))
print("control: these counts give the three large fields of our own batch, and a slot of 115 bits misses them")

plain = 3 * 2946 / BATCH                    # loading's products but those with a row's MAC key
triples = SIGNS + FIELD + BITS + plain
wide = (SIGNS + OPENED / BATCH) * 128 / MB
print(f"triples an attempt, with no product for a MAC: {triples:,.0f}")
row("MASCOT", triples * 180.22e3 / MB, wide)
row("LowGear", triples * 17.8e3 / MB, wide)

# TopGear's parameters: a slot of a fresh ciphertext, half as much again for the proof's masks, and half an answer.
q0, q1 = 394, 394 + 277
fresh = 2 * q1 + q1 + ((128 + 128 + 10) + 3 * (128 + 15)) / 2
triple, square = 3 * fresh + 4 * q0, 2 * fresh + 3 * q0
print(f"TopGear, bits a slot: fresh {fresh:,.0f}, square {square:,.0f}, triple {triple:,.0f}")
low = ((SIGNS + BITS) * square + (FIELD + plain) * triple) / MB
row("TopGear, no sacrifice", 0, low + wide)
row("TopGear, one sacrifice each", 0, 2 * low + wide)

# Parts that the two engines on OT share: nonce times key mask, cover, other MACs, base OTs and loading.
mac_in, places = 18 * WORD, 2 * (N + 17) + 17
key_mask = (WORD * places * (EXT + LAM) + (BATCH + 3) * 6 * WORD * places) / MB / BATCH
cover = (18 * 132 * 427 + 132 * (EXT + LAM)) / MB
others = (768 + 256) * mac_in / MB
fixed = (LAM * 6208 * 8 / 2 + 2946 * mac_in + 18 * 982 * 132 + 3 * N * mac_in) / MB / BATCH
shared = key_mask + cover + others + fixed
print(f"shared parts a partner: {key_mask:.2f} + {cover:.2f} + {others:.2f} + {fixed:.2f} = {shared:.2f}")

rate = (2 * (4096 + 131) + 131) / 4096
sign, product = (WORD * (EXT + 132 + 22) + mac_in) * rate, (WORD * (EXT + 132 + 44) + 2 * mac_in) * rate
print(f"leak-free products, bits a partner: rate {rate:.2f}, sign {sign:,.0f}, product {product:,.0f}, coordinate {22 * sign + 2 * product:,.0f}")
narrow = (SIGNS + OPENED / BATCH) * WORD / MB
row("packed OT products", ((SIGNS + BITS) * sign + 2 * N * product) / MB + shared, narrow)

chain = 14 * (EXT + 132 + 22) + 8 * (EXT + 132 + 44)
# Noise, mask and cells. A comparison of n bits with a public number takes at most n - 1 AND gates, and the cells take the monomials of
# degree 2 or more in seven bits. The bit [r < P] opens from the gates, so cells and chains serve one candidate.
ands, carried = 13 * (46 - 1) + 2 * (WORD - 1) + (2**7 - 1 - 7), 13 + 4 * 31 + WORD + 120
binary = lambda bucket: (ands * bucket * (3 * EXT + LAM) + carried * 30 * (EXT + 132 + 44)) / MB
tested = lambda bucket: -log2(comb(BATCH * ands * bucket + bucket - 1, bucket - 1))      # affine tests, B - 1 items unread
gates = binary(10)
print(f"sign chains: {chain:,} bits a coordinate, nonce {N * chain / MB:.2f}, noise, mask and cells {gates:.2f} ({ands} AND gates, {carried} bits carried over)")
print("buckets of leaky gates, and a bound on the chance that a test meets whole buckets: " + "; ".join(f"{b} give {binary(b):.2f}, at a chance of 2^{tested(b):.0f} a batch and 2^{tested(b) + 23:.0f} over 2^23 batches" for b in (9, 10, 11)))
chains = row("sign chains", N * chain / MB + gates + shared, 0.05)
for key, name in (("small", "the standard key"), ("wide 32", "the lopsided key")):
    print(f"sign chains, the batches of a later signature on {name}: " + ", ".join(f"{ATTEMPTS[key, t] * c:.0f} at {t} signers ({ATTEMPTS[key, t]:.2f} attempts)" for t, c in zip((3, 17), chains)))

# The shared parts make the product row on 18 digits, and give the product with the key's mask 17 spare places.
# The row multiplies an element of three coordinates by 982 such elements, which is the part of loading with no MAC key of a row.
assert plain * BATCH == 3 * 3 * 982 == LOADING - 3 * 9 * 982
print(f"left out of the shared parts, a partner: the product row as {plain * BATCH:,.0f} leak-free products {plain * product / MB:.2f}, in place of {18 * 982 * 132 / MB / BATCH:.2f} on digits;"
      f" 131 spare places for 17, {key_mask * ((2 * (N + 131) + 131) / places - 1):.2f}")

tagged = narrow + (SIGNS + FIELD + BITS) * 132 / MB
row("generator, seeds for one batch", 10 * 3.12 / BATCH, tagged)
row("generator, seeds for 16 batches", 7 * 3.12 * 1.23 / (16 * BATCH), tagged)
row("generator with a free check", 3 * 2.86 * 1.23 / (16 * BATCH), narrow)
