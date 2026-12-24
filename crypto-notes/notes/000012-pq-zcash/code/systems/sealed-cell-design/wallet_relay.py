"""Formulas of Appendix F of the sealed-cell design: wallet bounds, relay bounds and prices."""
from math import ceil, exp, log2

FIN, LIFE, OFFSETS = 128, 64, (32, 1216, 8192)
SPACING, PER_DAY, YEAR = 75, 86400 // 75, 365 * 86400
PAYMENT, EVIDENCE = 2293 + 114326, 114335      # bytes sent, and bytes of a bare stamp (G.6)
UNIT = PAYMENT / 5


def h0(tip):
    return 8 * ((tip - 10) // 8)


print("Claim WH: any host", [d + LIFE for d in OFFSETS])
ahead = [d + LIFE - 10 for d in OFFSETS]
print("  expiry above the tip, honest host", ahead, "default", LIFE - 10)
print("  blocks in which a quorum can sign, as Release stops 4 before the expiry", [a - 4 for a in ahead])
print("Claim WE: leaves the log", [a + FIN for a in ahead], "default", LIFE - 10 + FIN)

x, start = 10064, 10048 + 64                   # an expiry, and the first height of a branch
end = lambda last: next(t for t in range(last, last + 200) if max(h0(t) - 32, t - FIN) >= last)
print("Claim WL(b): live until x +", end(x) - x, "; at the end of a branch, x* +", end(start - 1) - (start - 1))
pause = [t - start for t in range(start - 100, start + 100) if h0(t) < start <= h0(t) + 30]
print(f"Claim WL(c): tips A{pause[0]:+d} to A{pause[-1]:+d}, {len(pause)} in all")
slow = next(h for h in range(x + FIN, x + 400, 8) if h - 32 > x + FIN - 10)
print("a retry's height above the first try's: class 0,", h0(end(x)) - (x - LIFE), "; slow,", slow - (x - LIFE))

print(f"\na unit of weight: {UNIT / 1e3:.1f} kB")
print("admissions of one txid:", 1 + (60 - 10) // 8 + 2)
for w, victim, flood in ((5, 0, 0), (5, 0, 2), (67, 0, 2)):
    print(f"evictions per block, weight {w}, bid {victim} against {flood}: {2 ** (flood - victim) * w / 20:.2f}")
for bw in (400, 2560):
    print(f"Claim NB(b), 117 peers, w = 5, B_w = {bw}: {SPACING * (117 * 5 + 80) / (2 * bw):.0f} s")
print("wait for 117 older stages:", 2 + 2 * ceil(log2(118)), "s")
for s in (0.05, 0.1):
    print(f"(1 - s)^47 at s = {s}: {100 * (1 - s) ** 47:.1f}%")
for tau in (1.3, 10):
    print(f"blocks found while resealing for {tau} s: {100 * (1 - exp(-tau / SPACING)):.1f}%")
for n, ms in ((512, 4.6), (1536, 4.0), (7500, 4.0)):   # ms a payment above the first level (tower/bench.out)
    tau = n * ms / 1e3
    print(f"  from first-level objects, {n} payments: {tau:.1f} s, {100 * (1 - exp(-tau / SPACING)):.0f}%")
print(f"  from four merged objects, {4 * 8 * 32} payments: wc, dn, top and seal take {0.57 + 0.20 + 0.33 + 0.20:.1f} s")

print("\nB_w      MB/s   O1 per day   O2      mempool GB")
for bw in (400, 2560, 37500):
    rate = 4 * bw
    print(f"{bw:<8} {rate * UNIT / SPACING / 1e6:<6.1f} {rate * PER_DAY * 67 / (64 * 80):<12,.0f} {2 * bw:<7,} {16 * bw * UNIT / 1e9:.2f}")
print(f"O2 with no seals: {2 * 80} at bid 1, {8 * 80} at bid 3")
print(f"O3: {0.1 * EVIDENCE * YEAR / 1e12:.2f} TB a year;  O4: {3500 * PAYMENT / 1e6:.0f} MB/s")
bw = 400
new, held = 4 * bw // 5, 16 * bw // 5
print(f"K1 at B_w = {bw}: {2 * 5} fee units and {new} decoys a block, {held} held, "
      f"{held // 64} wide transactions, or {8 * new // 64} to {11 * new // 64} with the bar on keys")
fee, PROVE = 5 * 2 ** 2, 0.21                  # a decoy's fee at bid 2, and seconds to prove it (G.1)
print(f"  funded notes of {fee} units: {held:,} worth {held * fee:,}, or {8 * new:,} to {11 * new:,} "
      f"worth {8 * new * fee:,} to {11 * new * fee:,} with the bar")
print(f"  proving the decoys: {new * PROVE:.0f} core-seconds a block, {4 * 37500 // 5 * PROVE:,.0f} at B_w = 37,500")
print(f"backlog after a change of branch at 90% load: {len(pause) * 0.9 / 0.1:.0f} blocks")
for sent in (16, 17, 25, 26):
    print(f"re-offers of a payment sent at h + {sent}: {(34 - sent) // 9}")
