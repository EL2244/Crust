"""Values of the bounds in Proposition 3 and Theorem 2, and the room for a longer key proof."""

from math import ceil, log2

p = 2.0**-256


def half(f):
    """The exponent of Q at which the increasing function f(Q) reaches 1/2."""
    lo, hi = 0.0, 256.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < 0.5 else (lo, mid)
    return lo


print("A longer key proof, with five mask polynomials")
# verifier calls and column calls: keys/hash-key-blinding/bounds/row_coding.out
verify, columns = (335, 421), (3584, 5184)
# calls of a slot: shared/key-proof/counts.out; calls of a step: prototype/circuits.out
slot, more, room = (3278 - 1310) // 6, verify[1] - verify[0], 3903
print(f"verifier calls +{more / verify[0]:.0%}, column calls +{columns[1] / columns[0] - 1:.0%}")
for name, used, slots in ("merger", 3323, 10), ("link", 3793, 4):
    fit = max(s for s in range(slots + 1) if used - slots * slot + s * (slot + more) <= room)
    print(f"{name}: {used + slots * more} calls at {slots} slots, room {room}, at most {fit} slots")
print("steps for a quorum of 16:", ceil(16 / fit))

print("Proposition 3")
# the standard shape of shared/key-proof/src/format.rs; a search stops at 2^(bits + 7) nonces (hash.rs)
d, t, x, gq, lr = 6, 28, 4, 8, 3
bits = [x + 3] + [x + 1] * 23 + [x] * 7 + [x + 1] * lr + [x + 2, gq]
nonces = sum(2 ** (b + 7) for b in bits)
# masks and columns (priv in Lean's pin_nums), tree nodes, and a margin for transcript steps and squeezes
run = nonces + 4220 + t * (2**d - 1) + 4 * len(bits)
beta = (34 + 4) / 2**126  # Lean's releases, with LR <= 4 from pin_nums
eps = 2.0**-132
D = lambda q: q * eps + 2 * q * q * p
print(f"beta_0 < 2^{log2(beta):.2f}; queries of a run at the caps: {run} = 2^{log2(run):.2f}")
print(f"D' = 1/2 at Q' = 2^{half(D):.2f}")
runs = 2.0 ** (30 + 64)
print(f"2^30 keys, 2^64 runs each: D' = 2^{log2(D(runs * run)):.2f}, N q beta_0 < 2^{log2(runs * beta):.2f}")
print(f"eps_0 = 2^-73: D' = 1 after 2^{73 - log2(run):.2f} runs at the caps")
print(f"Lambda = 2^30: Lambda Q' eps_0 = 1/2 at Q' = 2^{half(lambda q: 2**30 * q * eps):.2f}")
print(f"Lambda = 17: D' + Lambda Q' eps_0 = 1/2 at Q' = 2^{half(lambda q: D(q) + 17 * q * eps):.2f}")
n = 2.0**40
print(f"g = m = 2^40: 4 m beta_0 < 2^{log2(4 * n * beta):.2f}, 2 g prf = 1 at time 2^{128 - log2(2 * n):.2f}")

print("Theorem 2, P = g = m = 2^40")
print(f"(g + 2m) beta_0 < 2^{log2(3 * n * beta):.2f}, (6P + g) prf = 1 at time 2^{128 - log2(7 * n):.2f}")
