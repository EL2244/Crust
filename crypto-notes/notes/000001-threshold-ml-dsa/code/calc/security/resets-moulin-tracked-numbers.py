"""Numbers of proofs/resets-moulin-tracked.md, section 4.1: the bytes that helped Gyre adds, and the senders at the hand-off.

Run: python3 resets-moulin-tracked-numbers.py
"""

print("helped Gyre, one helper and batch with 5 folds: helpers, seals up, digests down")
for M in (13, 25, 100):
    print(M, (13 + 1 + 5) * 32 * (M - 1), 2 * 64 * M)
print("helped Gyre, hand-off: helpers, corrupt, slots, least senders as printed, copies borne there, senders for 2 and for 8 copies")
for M, h, k in [(25, 8, 1), (25, 8, 3), (25, 8, 5), (100, 33, 1), (100, 33, 9), (100, 33, 17)]:
    least = max(2 * h + 2 * k - 1, (M + h) // 2 + 1)
    print(M, h, k, least, 2 * least - M - h - 1, *(max(least, (M + h + e) // 2 + 1) for e in (2, 8)))
