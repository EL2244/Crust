"""Terms of the bound on premises P3 and P4 in proofs/gyre-erasure-bounds.md, as base-2 logarithms, rounded up to a tenth.

Run: python3 erasure_bounds.py
Counts: one record of key generation, 2^15 moves to new keys, 2^80 calls of hosts, 2^80 tested tags, 2^66 processes.
Part (a) is P3' and P4'a, and part (b) adds that the root's shares hold the secret of its public key.
All advantages are 0, but in the last block, which prices ML-KEM by a search for its message of 32 bytes.
"""
from functools import lru_cache
from math import ceil, comb, cosh, log, log2, sinh, sqrt

K = 16 * log2(8380417)
FAIL, CLAIMS, VALUES = -174.8, 264 + 2 * 5640, 63 * 1280
NONE = -10 ** 6
SIZES = [(3, 4, 1), (7, 10, 3), (17, 25, 8), (67, 100, 33), (86, 128, 42), (127, 128, 63)]
SHAPES = [(t, n, f) for f in range(1, 64) for n in range(2 * f + 1, 129) for t in range(2 * f + 1, n + 1)]
HOST, TAGS, PROC, MOVES = 80, 80, 66, 15


def add(*terms):
    top = max(terms)
    return top + log2(sum(2.0 ** (t - top) for t in terms))


def up(x):
    return ceil(10 * x - 1e-9) / 10


@lru_cache(None)
def weak(d):
    """The constant of weak tests at depth 2^d (proofs/adaptive-quantum-kem.md)."""
    x = d * log(2) / 2
    return 1 + min(j * sinh(x / j) / sqrt(cosh(x / j)) for j in range(1, 60))


def chain(q, d, rate, entries, names):
    rho = (add(q, HOST) - 512) / 2
    a = add(1 + (q + d) / 2 + add(rate / 2, log2((entries + 1) * names + 2) / 2 + rho), HOST + log2(names + 1) / 2 + rho)
    return 2 * add(a, add(HOST + rate, 1 + a + (HOST + rate) / 2) / 2)


def counts(t, n, f):
    m = min(n, t + f)
    rows = -(-max(VALUES, 2944 + CLAIMS) // (t - f))
    return m, rows, log2(n * (1 + 2 ** MOVES)), log2(n * (n - 1)), log2(comb(m, f + 2) * rows) - K


def classical(t, n, f, q, adv=NONE):
    m, rows, seeds, links, split = counts(t, n, f)
    a = add(log2(n) + seeds + FAIL, q + split, q - 256, add(HOST, log2(n + 1) + seeds) + seeds - 249,
            add(log2(2 * m * m + 3) + 2 * q, add(1 + seeds, 0) + q, 2 * seeds) - 512)
    more = add(links + add(adv, q - 256, FAIL, HOST - 256), q - 256, TAGS - 256, q + log2(CLAIMS + 30) - K,
               log2(n) + 2 * seeds - 249, add(PROC + q, 2 * PROC) - 512)
    return a, add(a, more)


def quantum(t, n, f, q, d, adv=NONE):
    m, rows, seeds, links, split = counts(t, n, f)
    x1, zero = 1 + (d + q - 256) / 2, add(3 + d + q, 1 + HOST) - 512
    gifts = 2 * seeds + FAIL
    za = add(chain(q, d, split, 2 * f + 9, m + 1), zero, gifts, HOST - 256, 2 * seeds - 249, add(HOST + seeds, 2 * seeds) - 512)
    a = 2 * add(1 + (d + q + seeds - 512) / 2, x1, za / 2)
    kem = links + adv
    mu = -256 - log2(1 - 2.0 ** (HOST - 256))
    ak = 1 + q + mu + add(0, kem) - log2(1 - 2.0 ** (3 + d + q + mu))
    ek = 2 * add(1 + (d + ak) / 2, (1 + HOST + mu + add(0, kem, 2 + d + ak)) / 2)
    x0 = 1 + (d + q - 512) / 2 + add(1 + seeds / 2, PROC / 2)
    xk = add(log2(weak(d)) + kem / 2, 2 + (d + ak) / 2)
    e0 = add(links + FAIL, gifts, 2 * links - 256, add(add(HOST, seeds) + seeds, 2 * seeds, log2(n) + 2 * seeds) - 249,
             add(HOST + add(1 + seeds, PROC), 2 * seeds, 1 + 2 * PROC) - 512)
    rate = max(split, log2(comb(m, f + 1) * CLAIMS) - K)
    zb = add(chain(q, d, rate, 2 * (m - f - 1) * (f + 1) + 32, 2 * m * m + 2), add(HOST, TAGS) - 256, zero)
    return a, 2 * add(x0, add(kem, ek, e0, 2 * add(xk, x1, zb / 2)) / 2)


print("size: rows of a key run; rate of a split dealing; links of the key generation; all links of the bound on forgery")
for t, n, f in SIZES:
    m, rows, seeds, links, split = counts(t, n, f)
    print(f"  {t} of {n}, f = {f}: {rows}; {up(split)}; {up(links)}; {up(seeds + log2(2 * n - 1))}")
for name, fn in (("classical, 2^128 calls", lambda *s: classical(*s, 128)),
                 ("quantum, 2^96 queries at depth 2^64", lambda *s: quantum(*s, 96, 64)),
                 ("quantum, 2^128 queries at depth 2^40", lambda *s: quantum(*s, 128, 40))):
    print(name + ": part (a); parts (a) and (b)")
    for s in SIZES:
        a, b = fn(*s)
        print(f"  {s[0]} of {s[1]}: {up(a)}; {up(b)}")
    both = [fn(*s) for s in SHAPES]
    print(f"  the worst shape of B.1: {up(max(x[0] for x in both))}; {up(max(x[1] for x in both))}")
print("with the advantage against ML-KEM priced at 4 D Q / 2^256, Q = 2^128: parts (a) and (b)")
for d in (40, 64):
    print(f"  depth 2^{d}: " + "; ".join(f"{t} of {n}: {up(quantum(t, n, f, 128, d, 2 + 128 + d - 256)[1])}" for t, n, f in SIZES))
