"""Figures of proofs/adaptive-gyre.md, proofs/gyre-erasure.md, proofs/gyre-erasure-bounds.md and proofs/gyre-erasure-hosts.md.

Run: python3 gyre.py
Levels in gates are read from margins/quoted.out and margins/tables.out, and the terms of the bound on erasure from gyre/erasure_bounds.py.
Each line gives a computed value and the figure that the page prints, and the script stops if the two differ.
"""
from math import comb, log, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent


def show(label, value, printed, digits=1):
    got = round(value, digits) if digits else round(value)
    print(f"  {label}: {value:.2f}; printed {printed}")
    assert got == printed, (label, got, printed)


def gates(out, name, column):
    row = next(line for line in (CALC / "margins" / out).read_text().splitlines() if line.startswith(f"| {name} |"))
    return float(row.split("|")[column].split()[0])


MLWE65 = gates("tables.out", "ML-DSA-65, MLWE", 7)
LOG_COM, COM, LOPSIDED = (gates("quoted.out", name, 7) for name in ("Commitments of Gyre on a log", "Tracked Moulin's commitments", "Lopsided key"))
print(f"levels in gates: ML-DSA-65's MLWE {MLWE65}, commitments on a log {LOG_COM}, Com {COM}, lopsided key {LOPSIDED}")

print("adaptive-gyre.md, Loss after Corollary 1: log2 of the links, N(N - 1) for a committee and N^2 for a resharing")
for n, one, many in ((25, 9.2, 25.3), (100, 13.3, 29.3)):
    show(f"N = {n}, one committee", log2(n * (n - 1)), one)
    show(f"N = {n}, after 2^15 resharings", log2(n * (n - 1) * (1 + 2 ** 15) + n * n * 2 ** 15), many)

print("adaptive-gyre.md, after Table 3: the factor on hiding of Theorem 2 against the margin of the commitments")
margin = LOG_COM - MLWE65
show("margin in bits", margin, 56, 0)


def on_log(t, n, f):
    a = min(f, n - t)
    return log2(2 * comb(n - a, f) * (n - f - a))


show("log2 of the resharings that use it up, 17 of 25", margin - on_log(17, 25, 8), 37, 0)
show("the same, 25 of 37", margin - on_log(25, 37, 12), 29, 0)
show("one committee at 67 of 100, four resharings", on_log(67, 100, 33) + 2, 71.7)
show("bits below the level of the key there", on_log(67, 100, 33) + 2 - margin, 16, 0)

print("adaptive-gyre.md, Loss in bits on a chain: the factor 2 B n_h of Theorem 5 (i) against the margin of Com")
gap = COM - LOPSIDED
show("margin in bits", gap, 112, 0)
epoch = lambda n, k: 1 + k * log2(comb(n, (n - 1) // 3)) + log2(2 * 2 ** 10 * n * (n + 1))
show("N = 37, changing committees, 2^30 epochs: bits over the margin", epoch(37, 2) + 30 - gap, 2, 0)
show("N = 100, fixed committee, one epoch", epoch(100, 1) - gap, 1, 0)
show("N = 100, changing committees, one epoch", epoch(100, 2) - gap, 89, 0)
rest = [epoch(25, 1), epoch(25, 2), epoch(37, 1)]
print("  N = 25 (both forms) and N = 37 (fixed) stay inside the margin at 2^30 epochs:", all(x + 30 < gap for x in rest))
assert all(x + 30 < gap for x in rest)

print("adaptive-gyre.md, after Theorem 6: the hiding term against the core, one key generation, T signers")
sets = lambda t, n: log2(4 * (n - t + 1) * comb(n - 1, t - 1))
leads = ["core" if sets(t, n) < gap else "hiding" for t, n in ((17, 25), (67, 100), (65, 128))]
print("  the term that leads at 17 of 25, 67 of 100 and 65 of 128:", ", ".join(leads))
assert leads == ["core", "core", "hiding"]
hide = log2(128 / 64) + 0.09 * 65 / log(2) + sets(65, 128)
show("all factors on hiding at 65 of 128", hide, 140.6)
show("bits below ML-DSA-65's MLWE there", MLWE65 - (COM - hide), 24, 0)

print("adaptive-gyre.md, change H1: 67 chains of 15 steps on 32 bytes and a salt of 64 (specs/moulin-tracked.md)")
size = 67 * 32 + 64
show("kB of a signature", size / 1e3, 2.2)
show("MB that the coordinator sends, T(T - 1) copies, T = 17", 17 * 16 * size / 1e6, 0.6)
show("the same, T = 67", 67 * 66 * size / 1e6, 9.8)
show("steps for a key", 67 * 15, 1005, 0)
law = [1]  # the steps left on the 64 chains of the hash, whose digits are uniform
for _ in range(64):
    law = [sum(law[s - d] for d in range(16) if 0 <= s - d < len(law)) for s in range(len(law) + 15)]
verify = sum(w * (s + sum(15 - (s >> 4 * i & 15) for i in range(3))) for s, w in enumerate(law)) / 16 ** 64
print(f"  mean steps of a verification, three chains holding the usual checksum: {verify:.0f}; printed about 500")
print(f"  for the 66 peers at T = 67: {66 * verify:.0f}; printed about 33,000")
assert round(verify, -2) == 500 and round(66 * verify, -3) == 33000

print("gyre-erasure-bounds.md, section 4, and gyre-erasure.md, section 2: 17 of 25 with the ML-DSA-87 term priced as a search for 32 bytes, rounded up")
E = {}
exec((CALC / "gyre" / "erasure_bounds.py").read_text().split("\nprint(")[0], E)  # its functions, without its output
add, up, chain = E["add"], E["up"], E["chain"]
ids = log2(25 * (1 + 2 ** 15))


def priced(q, d, sig, kem):
    """Parts (a) and (b). In Z_a and Z the signature term stands beside ch, so it is added there."""
    adv = q - 256 if d is None else 2 + d + q - 256
    s, k = ids + adv if sig else E["NONE"], adv if kem else E["NONE"]
    if d is None:
        return [add(x, s) for x in E["classical"](17, 25, 8, q, k)]
    E["chain"] = lambda *a: add(chain(*a), s)
    return E["quantum"](17, 25, 8, q, d, k)


def shown(label, value, printed):
    print(f"  {label}: {value:.2f}; printed {printed}")
    assert up(value) == printed, (label, up(value), printed)


ROWS = [("2^128 classical calls", 128, None), ("Q = 2^96, D = 2^64", 96, 64), ("Q = 2^128, D = 2^40", 128, 40), ("Q = 2^128, D = 2^64", 128, 64)]
plain = [up(x) for _, q, d in ROWS[:3] for x in priced(q, d, False, False)] + [up(priced(q, d, False, True)[1]) for _, q, d in ROWS[2:]]
print("  control, with no signature term, as in gyre/erasure_bounds.out:", plain)
assert plain == [-127.9, -118.7, -93.9, -89.9, -85.9, -81.9, -69.1, -43.8]
shown("log2 of the identity keys", ids, 19.7)
shown("the term alone, 2^128 classical calls", ids + 128 - 256, -108.3)
shown("the term alone, Q = 2^96, D = 2^64", ids + 2 + 96 + 64 - 256, -74.3)
for (name, q, d), a, b in zip(ROWS, (-108.3, -74.3, -66.3, -42.3), (-108.3, -73.0, -65.4, -41.0)):
    shown(f"(a), {name}", priced(q, d, True, False)[0], a)
    shown(f"(b) with both terms priced, {name}", priced(q, d, True, True)[1], b)

print("gyre-erasure-hosts.md, rule (K) at 17 of 25: a bare proof of 616 kB (measured, benchmarks/designs/gyre.md) and signatures of 4,627 bytes (FIPS 204)")
show("kB of a full proof, with 9 signatures", 616 + 9 * 4.627, 658, 0)
show("MB of the bare proofs of 25 newcomers", 25 * 616 / 1e3, 15.4)
