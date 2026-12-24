"""Prices in proofs/pingo-key-moves.md: a ramp key under Pingo when the committee changes.

Run: python3 key_moves_costs.py              (about two minutes)
     python3 key_moves_costs.py --controls   lengthens each rest by a tenth; each check of section 1 must then fail
The deviations of each row come from a search over steps of 2,500 and 250 for the fewest bytes at five rounds.
"""
from _pingo import *
from _shared_lack import beyond

STRETCH, failed = (1.21 if "--controls" in sys.argv else 1.0), []
ROWS = ((7, 10, 3), (13, 19, 6), (17, 25, 8))
ramp = lambda t, n, exposed: 1.01 * rest(t, t, n, exposed, [s for s in (2, 3) if s < n - t + 1])
bound = lambda t, f, e: e * f * (t - 1) / ((t - f) * t * t)


def line(t, sets, f, variance, first, second):
    r = fit(t, sets, f, t, variance, GAUSS, first, second)
    far = max(max(beyond(u, 7.3) + beyond(d, 7.3) for u, d in totals(t, f, r["b"], margin(r["b"]))), 2.0**-900)
    sent, got, used = at_rounds(r["points"], 5), other(r["points"], 5, 3), other(r["points"], 5, 6)
    text = (f"{variance:.3f} | {first}; {second} | {r['b']:.4f} | {r['top']:.2f} | {r['n']} | 2^{log2(far):.0f} | {r['attempts']:.1f} | "
            f"{sent:.0f}; {got:.0f} | {at_rounds(r['points'], 8):.0f} | {used:.0f}")
    return (r["attempts"], sent, got), text


print("1. The model returns the base's rows (proofs/pingo.md, Tables 5 and 6)")
base = {t: ramp(t, n, f) for t, n, f in ROWS}
for (t, n, f), dev, printed in zip(ROWS, ((115000, 20250), (117500, 21250), (117500, 21750)), ((3.3, 16.6, 30.4), (5.7, 26.1, 63.5), (8.1, 35.7, 91.0))):
    found = line(t, n, f, STRETCH * base[t], *dev)[0]
    ok = all(abs(a / b - 1) <= 0.02 for a, b in zip(found, printed))
    print("ok  " if ok else "FAIL", f"{t} of {n}: attempts, kB sent and received", [round(float(x), 1) for x in found], "printed", printed, flush=True)
    failed += [] if ok else [t]
if STRETCH > 1:
    print(len(failed), "of 3 checks fail")
    sys.exit(len(failed) != 3)

head = "variance | deviations | B | level | chain | tail at 7.3 nats | attempts | kB sent; received at five rounds | sent at eight | attempts used"
print("\n2. A generation at the factor w: T of N, w |", head)
WIDE = {7: ((1, 115000, 20250), (1.5, 115000, 20500), (2, 117500, 21000), (3, 117500, 21250), (4, 117500, 21750), (6, 120000, 22000), (8, 122500, 22500)),
        13: ((1, 117500, 21250), (1.5, 120000, 21500), (2, 122500, 22250), (3, 122500, 22500), (4, 122500, 22750), (6, 127500, 23000), (8, 127500, 23500)),
        17: ((1, 117500, 21750), (4 / 3, 122500, 22250), (1.5, 120000, 22250), (2, 120000, 22750), (3, 125000, 23000), (4, 125000, 23250), (5, 127500, 23500),
             (6, 127500, 23500), (7, 127500, 23750), (8, 127500, 24000))}
for t, n, f in ROWS:
    for w, first, second in WIDE[t]:
        print(f"{t} of {n}, {w:.3g} |", line(t, n, f, w * base[t], first, second)[1], flush=True)
print("\n3. Seats: T of N, corrupt at one time, seats ever exposed |", head)
for t, n, f, x, first, second in ((7, 10, 3, 4, 117500, 20500), (7, 10, 3, 5, 117500, 21250), (13, 19, 6, 7, 117500, 21500), (13, 19, 6, 8, 120000, 22000),
                                  (13, 19, 6, 9, 122500, 22250), (17, 25, 8, 9, 120000, 22000), (17, 25, 8, 10, 120000, 22250),
                                  (17, 25, 8, 11, 122500, 22750), (17, 25, 8, 12, 125000, 23000)):
    print(f"{t} of {n}, {f}, {x} |", line(t, n, f, ramp(t, n, x), first, second)[1], flush=True)

print("\n4. A dealt additive sharing for each set of 17, eight corrupt: views | bound on m | m; variance of the key | 1.01 m as", head)
for e, first, second in ((1, 117500, 21000), (2, 120000, 21500), (4, 122500, 22250), (8, 125000, 22750), (16, 127500, 23500)):
    g = 1 + 17 * sqrt(bound(17, 8, e))
    m = g / 17**2 + bound(17, 8, e) * g / (g - 1)
    print(f"{e} | {bound(17, 8, e):.3f} | {m:.3f}; {g:.1f} |", line(17, 17, 8, 1.01 * m, first, second)[1], flush=True)
print("parts at the bound, eight views, one set |", line(17, 17, 8, bound(17, 8, 8), 125000, 22750)[1])
print("the same, checked on all sets of 25 |", line(17, 25, 8, bound(17, 8, 8), 122500, 22750)[1])

print("\n5. An averaging reader: epochs per unit of ln(1/p) and at eight attempts, with w open (b = 0.0203) and hidden (stock key); millions of signatures")
hidden = 7 * sqrt(1280) * 2.61 / 124000
for (t, n, f), (first, second) in zip(ROWS, ((115000, 20250), (117500, 21250), (117500, 21750))):
    per, v = lambda b: 2 * (t - f) / (f * (t - 1) * b * b), min(first**2 / 7.2**2, second**2 / 1.475**2) / 49
    print(f"{t} of {n}: open {per(0.0203):.0f}, {per(0.0203) * log(8):.0f}; hidden (b = {hidden:.4f}) {per(hidden):.0f}, {per(hidden) * log(8):.0f}; "
          f"with a pick among 64: {per(0.0203) * log(512):.0f}, {per(hidden) * log(512):.0f}; signatures {(t - f) / f * 2816 / 0.0203**2 / 1e6:.1f}, {(t - f) / f * 1280 / hidden**2 / 1e6:.0f};"
          f" (T - f)/T V = {(t - f) / t * v / 1e6:.2f}")

print("\n6. Set-up per party: kB sent in a birth | MB that a newcomer gets | MB of fresh check seeds for one set | kB sent; received in a move, old and new")
for t, n, f in ROWS:
    g, sig = n - t + 1, 4627
    birth = 192 + 1632 * (n - 1) + comb(n, g) * (g - 1) * 32 / n + 64 * (n - 1) + 1568 + sig
    proof = 23 * (2 + 2 * f)
    new = 32 + 3680 + 23 + 32 * (2 * t - 1) + proof + sig
    old = new + t * 1568 + sig
    lists = 2 * t * (32 + 3680 + 23 + 32 + 23) + t * proof + 2 * n * sig
    roots = 32 * n * (n - 1)
    child = n * (2 * 2592 + 2 * 1568) + 4416 + 288 + roots + n * sig  # to an old member: description with t, record and certificate
    parent = n * (2 * 2592 + 1568) + 8224 + roots + 3680  # to a new one: description and record of generation 0, which step 2 tests again, and dif
    print(f"{t} of {n}: {birth / 1000:.0f} | {comb(n - 1, g - 1) * 32 / 1e6:.3g} | {comb(t, f) * f * 32 / t / 1e6:.3g} | "
          f"{old / 1000:.0f}; {(lists + child) / 1000:.0f} and {new / 1000:.0f}; {(lists + parent + t * (1568 + 64 * t + sig)) / 1000:.0f}")

print("\n7. Under a root at 17 of 25, kB per block: a new key and one signature of robust packed signing (392 kB, or 1,452) per committee")
for blocks in (4000, 86400):
    print(f"epochs of {blocks} blocks: {35.7 + (21616 + 392) / blocks:.1f} to {35.7 + (21616 + 1452) / blocks:.1f}")
sys.exit(bool(failed))
