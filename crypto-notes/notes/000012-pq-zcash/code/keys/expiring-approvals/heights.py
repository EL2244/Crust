#!/usr/bin/env python3
"""The heights, waits and sizes that the page computes from its formulas. A range is taken over the position of the tip between anchors."""
tips = range(10000, 10008)
h0 = lambda T: (T - 10) // 8 * 8                 # the newest anchor at tip T
first = lambda T, ok: next(t for t in range(T, T + 5000) if ok(t))
last = lambda T, ok: first(T, lambda t: not ok(t)) - 1
def rng(f):
    v = [f(T) - T for T in tips]
    return f"{min(v)}-{max(v)}"

def named(L):
    W = L + 8
    return [rng(lambda T: h0(T) + W),
            rng(lambda T: T // 8 * 8 + W),
            rng(lambda T: first(T, lambda t: h0(t) >= h0(T) + W)),
            rng(lambda T: first(T, lambda t: h0(t) >= h0(T) + 8 + W)),
            rng(lambda T: h0(T) + L),
            rng(lambda T: last(T, lambda t: h0(t) <= h0(T) + 8)),
            rng(lambda T: last(T, lambda t: h0(t) - 8 <= h0(T) + 8))]
def deadline(d=112, L=64, top=1216):             # D = h0 + d, and a version at h needs h + L <= D <= h + top
    return [rng(lambda T: h0(T) + d) + ", at most " + rng(lambda T: h0(T) + top), "-",
            rng(lambda T: first(T, lambda t: h0(t) >= h0(T) + d)),
            rng(lambda T: first(T, lambda t: h0(t) >= h0(T) + 8 + top)),
            rng(lambda T: h0(T) + L),
            rng(lambda T: last(T, lambda t: h0(t) + L <= h0(T) + d)),
            rng(lambda T: last(T, lambda t: h0(t) - 8 + L <= h0(T) + d))]
rows = ["last execution", "the same, lying host", "retry passes (i), logged entry", "retry passes (i), version at h0+8",
        "last execution of a version at h0", "fits the newest anchor", "fits an anchor that relays take"]
print("Section 8: blocks after the tip | L=64 | L=48 | deadline")
for r in zip(rows, named(64), named(48), deadline()): print(" | ".join(r))

W0 = 72
for name, base in (("second form", lambda T: (T - 10) // 8 * 8), ("first form", lambda T: T // 8 * 8)):
    for lay, off in (("newest anchor", 0), ("older anchor", 8)):
        print(f"Theorem 3, {name}, build on the {lay}: wait", rng(lambda T: first(T, lambda t: h0(t) - off >= base(T) + W0)))
print("rival spend at y, retry passes (ii) after", rng(lambda y: first(y, lambda t: h0(t) >= y)))
print("minutes for 16, 23, 72 blocks at 75 s:", 16 * 75 / 60, 23 * 75 / 60, 72 * 75 / 60, "| hours for 1216 blocks:", round(1216 * 75 / 3600, 1))
for P in (1024, 512):
    W1 = 2 * P - 8 + 64
    print(f"P={P}: W1 {W1}, quorum has P-8 = {P - 8} blocks = {(P - 8) * 75 / 3600:.1f} h, cache of each eighth hash of W1+P blocks {(W1 + P) // 8 * 32} B")
print("statement: three more digests,", 3 * 32, "B | device input: class 1 + height 4 + hash 32 =", 1 + 4 + 32, "B")
