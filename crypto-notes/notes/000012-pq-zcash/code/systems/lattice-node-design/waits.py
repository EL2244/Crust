#!/usr/bin/env python3
"""The heights and relay loads of Appendix F (retries, relay) and Appendix J.

Run: python3 -B waits.py > waits.out
"""
import os
import sys
from math import ceil, exp, log2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "times"))
from measured import Times, payment

E, G, FIN, OMEGA, LAMBDA = 4096, 128, 128, 2048, 2048
GRID, BLOCK_S = 64, 75
SIGN, SIGN_SHARED = 64, 1152           # blocks allowed for signing


def default(tip):
    """The default anchor height and expiry at a tip (Appendix A, Section 9)."""
    h = 8 * ((tip - 10) // 8)
    return h, (h + G + 1) // GRID * GRID - 1


tips = range(6400, 6400 + GRID)        # one period of the defaults
ahead = [default(t)[1] - t for t in tips]
lo, hi = min(ahead), max(ahead)
print(f"Default expiry: {lo} to {hi} blocks above the tip")

print("\nProposition H: blocks above the tip")
print(f"  one renewal by an honest host: {lo + GRID} to {hi + GRID}")
for name, sg in (("default", SIGN), ("shared account", SIGN_SHARED)):
    print(f"  deadline, {name}: at most {hi + GRID + sg}")
print(f"  deadline, raised: at most {OMEGA - FIN}")

print("\nProposition L: waits in blocks")
# The next era needs a deadline above xp_0 = x + OMEGA, and H1 keeps it at most T + OMEGA - FIN.
reach = [next(t for t in range(t0, t0 + E) if t + OMEGA - FIN > default(t0)[1] + OMEGA) - t0 for t0 in tips]
print(f"  from the first Build until era 1 can be reached: at most {max(reach)}")
joint = [next(t for t in range(t0, t0 + E) if default(t)[1] + GRID + SIGN_SHARED > default(t0)[1] + OMEGA) - t0
         for t0 in tips]
print(f"  joint session, first era: at most {max(joint)}")
print(f"  era 0 stays live after an attempt: at most {hi + OMEGA + FIN}")
for name, sg in (("default", SIGN), ("shared or joint", SIGN_SHARED)):
    print(f"  a later era, {name}: at most {hi + GRID + sg + OMEGA - GRID + FIN}")
print(f"  a later era, raised deadline: at most {OMEGA - FIN + OMEGA - 1 + FIN}")
print(f"  relays refuse a retry: at most {hi - 15}")
print(f"  a payee reference is live for at most {OMEGA + FIN} blocks past the first deadline under it")
# Epoch j is first needed when x + 64 lies in epoch j + 2, and is read half an epoch after it closes.
need = E + 1 - GRID - lo
print(f"  an epoch is first needed {need} blocks after it closes; slack after reading it {need - E // 2} blocks"
      f" ({(need - E // 2) * BLOCK_S / 3600:.0f} hours), {need - E // 2 - SIGN_SHARED} for a joint session")

# Relay loads. Sizes in bytes, and times in seconds from times/.
PROOF, PROOF_MAX, BODY, CELL = 286_000, 290_000, 2466, 2476
chain = Times("chain_cap")
CHECK_S = (chain["unslim"] + chain["decide"] + chain["admit"]) / 1e3
MERGE_S = chain["aggregator: pool test + Merge, a payment"] / 1e3 - CHECK_S
PAY_S = payment(Times("scenario_cap")) / 1e3
ENTRY = PROOF + BODY
print(f"\nRelay: an entry has {ENTRY / 1e3:.1f} kB; the largest body raises it by a factor"
      f" {(PROOF + BODY + 59 * CELL) / ENTRY:.2f}")
print(f"  a check takes {1e3 * CHECK_S:.0f} ms, a check and a merge {1e3 * (CHECK_S + MERGE_S):.0f} ms")
print(f"  12 entries: {12 * ENTRY / 1e6:.1f} MB, {12 * CHECK_S:.2f} s; 717 entries: {717 * ENTRY / 1e6:.0f} MB")
print(f"  delay of a fetch with 125 links: {2 * (1 + ceil(log2(126))) + 2} s")
for B in (760, 7500):
    N = 16 * B
    print(f"  blocks of {B} cells")
    print(f"    pool {N * ENTRY / 1e9:.1f} GB, or {N * (PROOF_MAX + BODY + 59 * CELL) / 1e9:.1f} GB with 60 cells in each"
          f" version; ten mined blocks {10 * B * ENTRY / 1e9:.1f} GB")
    print(f"    live records: at most {(G - 9) * 4 * B / N:.1f} N versions ({(144 - 9) * 4 * B / N:.1f} N at G = 144),"
          f" {(G - 9) * 4 * B * 300 / 1e9:.2f} GB at 300 bytes each; parked offers {2 * N * 100 / 1e6:.1f} MB a peer at 100 bytes each")
    print(f"    survival of 4B entries: {(1 - 4 / (N + 3)) ** (4 * B):.4f}, against 1/e = {exp(-1):.4f}")
    work = CHECK_S + MERGE_S
    print(f"    block prover: {B * work / BLOCK_S:.1f} cores at B entries a block, {4 * B * work / BLOCK_S:.1f} at 4B")
    print(f"    a flood of 16B versions a block: {N * ENTRY / BLOCK_S / 1e6:.0f} MB/s, {N * PAY_S / BLOCK_S:.0f} cores")
for rate in (100, 300):
    print(f"  {rate} transactions a second: {rate * ENTRY / 1e6:.0f} MB/s, {rate * CHECK_S:.1f} cores")
