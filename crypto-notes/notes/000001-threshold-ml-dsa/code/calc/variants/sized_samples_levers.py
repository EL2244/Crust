#!/usr/bin/env python3
"""The form on samples with the levers of proofs/glaze-lasting-levers.md, on the rows for 2^44 attempts of each party (proofs/glaze-sized-samples.md).
Run: python3 sized_samples_levers.py   (from code/calc/variants; needs numpy, scipy and mpmath; about three minutes)

kB sent; received by one party (mean rounds, counted as in sized_samples_prices.py). All cells take carries, crosses, classes A to C, sums and hashed weights, and pools of single blocks open one block ahead.
Controls: the count returns six printed prices.
"""
import lasting_samples_levers as levers
from sized_samples_prices import *

if __name__ == "__main__":
    one = lambda no, again, lever: show(best(firsts(old[no], again, js=(1,), trees=(True,), aheads=(1,), lever=lever)))
    seen = [one(142, False, (0, False)), one(142, True, (0, False)), one(142, False, (0, True)), one(142, False, (1, True)), one(142, True, (1, True)), one(214, False, (1, True))]
    ok = [x.split(" (")[0] for x in seen] == ["120; 167", "99; 149", "114; 161", "115; 159", "101; 147", "280; 273"]
    print("controls: %s (printed 120; 167, 99; 149, 114; 161, 115; 159, 101; 147, 280; 273): %s" % (" | ".join(seen), "hold" if ok else "MISSED"))
    ok = ok and all(levers.coin(r.chain, r.comb, t, True)[1] // 2 <= levers.coin(r.chain, r.comb, t, True)[0] for r in by.values() for t in (False, True))
    print("row | chance 0.99 within 16; 20; 26 rounds | pools repeat, within 16; 18; 22; 26 | within 22: stages x blocks x attempts, groups, slots; pools | a set that signs often, within 7.5; 10 rounds | its session: kB sent; signatures")
    for n in (41, 42, 43, 44, 49, 57, 58, 45, 52, 53, 54, 61, 62, 63, 64, 68, 65):
        r = by[n]
        sure, again = firsts(r, False, js=range(1, 17), aheads=(1, 2), lever=(1, True)), firsts(r, True, js=range(1, 17), lever=(1, True))
        x, y = best(again, 22), often(r, 7.5, js=range(1, 6), lever=True)
        print("%d %s | %s | %s | %d x %d x %d, %d, %d; %.2f | %s; %s | %.0f; %.1f" % (n, r.name, "; ".join(show(best(sure, m)) for m in (16, 20, 26)), "; ".join(show(best(again, m)) for m in (16, 18, 22, 26)),
              x["stages"], x["j"], x["k"], x["groups"], x["slots"], x["pools"], show(y), show(often(r, 10, js=range(1, 6), lever=True)), y["pool"][0] / 1e3, y["made"]), flush=True)

    def at_toss(r):
        blocks = max(b for b in range(1, 1500) if levered(r, r.k, b, 1, False, 1))
        c = levers.layout(r, blocks, 1, False, True, 5)[1]
        row = next(y for y in levers.CLASSES if 256 * c <= y["slots"] and not y["hashed"])
        size = 64 + 32 * c * (132 - row["t"]) + smp.upload(r.signers, 1, 5, row["m"])[0] + costs.listed(r.signers, 48 * blocks + 96)[0]
        return size / (blocks * r.k), 650 * (r.signers - 1) / 16 / (blocks * r.k) + 400 * 7 * 25e-6, blocks
    least = [at_toss(r) for r in by.values()]
    print("a listed attempt in a full session, at the least: %.0f B sent by the toss, so %.1f PB for 2^44; %.0f core-years by the model of work; %d blocks in a run at most" % (
        min(x[0] for x in least), min(x[0] for x in least) * 2 ** 44 / 1e15, min(x[1] for x in least) * 2 ** 44 / 3.156e10, max(x[2] for x in least)))
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
