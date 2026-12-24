"""Capacity, storage and padding figures of the main text and Appendix A."""
import random

BLOCK_S, BARE, BODY = 75, 80, 2543
BLOCKS_PER_YEAR = 365 * 86400 // BLOCK_S

wa = 4
n = BARE // (2 + wa)
print(f"Form 0: {n} one-cell payments per block in the bare allowance, {n / BLOCK_S:.2f} per second")
most = [0] * (BARE + 1)  # most cells within each total weight
for w in range(BARE + 1):
    most[w] = max([0] + [c + most[w - 2 * c - wa] for c in range(1, 33) if 2 * c + wa <= w])
print(f"A range of 64 blocks: at most {64 * most[BARE]} P and {64 * (BARE // (2 + wa))} A")

print("Storage per year")
for name, per_block in (("bodies, 1 per second", 75 * BODY), ("bodies, 100 per second", 7500 * BODY),
                        ("bodies, cell cap at d = 15", (2**15 - 16) // 2 * BODY),
                        ("one-layer seals, 1 per second (186 kB format)", 186000), ("tower seals", 71067)):
    print(f"  {name}: {per_block * BLOCKS_PER_YEAR / 1e9:,.0f} GB")

print("Form 1 at 100 payments per second, by the format used (sizes from F.4)")
for n0, n1, kb in ((2048, 1536, 221), (2560, 2560, 233)):
    seals = -(-7500 // min(n0, n1))
    print(f"  {n0} + {n1} slots: {seals} seals, {seals * kb} kB")
# The capacity rule of A.4 reads only the last format, which has the largest lanes.
weight = 7500 * (2 + wa) + 256 * seals  # each seal weighs 256, as in A.11
cap = -(-weight // min(2 * (n0 - 32), (2 + wa) * n1))
print(f"  with {n0} + {n1} as the last format, the cap K is at least {cap}")

# The padding code of A.6.
Q = 3329
cp = lambda l: (4096 * l + Q) // (2 * Q)
lo = {cp(l): l for l in reversed(range(Q))}
heavy = {u: cp(lo[u] + 1) == u for u in lo}
f = lambda v: 104 if v else 105
s = lambda v: 104 * v + 1 if v else 0


def unc(x):
    z, x, ls, vs = x % 2**192, x >> 192, [], []
    for i in range(256):
        a, e = divmod((z << 52) + (x >> 52 * i) % 2**52, Q**5)
        y, *digits = [e // Q**k % Q for k in range(5)]
        v = next(v for v in range(32) if s(v) <= y < s(v) + f(v))
        ls, vs, z = ls + digits, vs + [v], f(v) * a + y - s(v)
    return ls, vs, z


def lift(us, vs, beta, tau):
    b = 2**192
    for v in vs:
        b = f(v) * ((b << 52) // Q**5)
    return [lo[u] + (beta >> i & 1) * heavy[u] for i, u in enumerate(us)], vs, tau * b >> 448


def preimage(ls, vs, z):
    x = 0
    for i in reversed(range(256)):
        a, y = divmod(z, f(vs[i]))
        e = sum(d * Q**k for k, d in enumerate([y + s(vs[i])] + ls[4 * i:4 * i + 4]))
        z, t = divmod(a * Q**5 + e, 2**52)
        x = x << 52 | t
    assert z < 2**192
    return x << 192 | z


print(f"Padding: {sum(heavy.values())} of {len(lo)} values of u are heavy")
rng = random.Random(1)
for trial in range(200):
    us = [rng.randrange(2048) for _ in range(1024)]
    vs = [(0, 1, rng.randrange(32))[min(trial, 2)] for _ in range(256)]
    tau = 2**448 - 1 if trial < 3 else rng.getrandbits(448)
    x = preimage(*lift(us, vs, rng.getrandbits(1024), tau))
    ls, vs2, _ = unc(x)
    assert x < 256**1688 and [cp(l) for l in ls] == us and vs2 == vs
print("  200 ciphertexts pad to 1,688 bytes and decode to themselves")
