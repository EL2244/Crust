#!/usr/bin/env python3
"""Glaze on the lasting engine key with commitments by one sample, on the rows for 2^44 attempts of each party (proofs/glaze-sized-samples.md).
Run: python3 sized_samples_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about five minutes)

kB sent; received by one party (mean rounds, from the nonces for a new set, and after the message for a set that signs often, on full sessions made ahead and with spare commitments ready).
Controls: the count returns six printed cells and the false mark over 800 values among 17 signers, and a play by lot meets the recursion for a session that is drained and misses it with one group less.
"""
import _glaze_groups as groups
import _glaze_sized as sized
from _sized_samples import *

by, old = {r.no: r for r in sized.ROWS}, {r.no: r for r in groups.ROWS + joined.ROWS + joined.NARROWER}
show = lambda x: "none" if x is None else "%.0f; %.0f (%.1f)" % (x["cost"][0] / 1e3, x["cost"][1] / 1e3, x["rounds"])
X2 = -64.7      # log2 of a false key for a place and column, by Lemma X2
SHOWN = (41, 42, 47, 43, 44, 49, 57, 58, 45, 51, 52, 53, 54, 55, 61, 62, 66, 63, 64, 68, 65)


def lot(r, x, groups_, runs=20000):
    """A drained session by lot: mean stages, calls and signatures."""
    rng, (p, q, f), out = np.random.default_rng(3), classes(r, x["k"], RULE), np.zeros(3)
    for _ in range(runs):
        left = groups_
        for _ in range(x["stages"]):
            out[0] += 1
            for c in np.sort(rng.choice(4, rng.binomial(x["j"], p), p=q))[:left]:
                out[1], left = out[1] + 1, left - 1
                if rng.random() < f[c]:
                    out[2] += 1
                    break
            if not left:
                break
    return out / runs


if __name__ == "__main__":
    one = lambda no, again, trees=(True,): show(best(firsts(old[no], again, js=(1,), trees=trees, aheads=(1,)), both=0))
    seen = [one(142, False), one(142, False, (False,)), one(142, True), one(212, True), one(214, False), one(213, True)]
    ok = seen == ["149; 185 (16.9)", "140; 178 (19.9)", "111; 156 (18.5)", "529; 288 (27.1)", "397; 355 (17.3)", "none"]
    y = often(by[44], 7.5)
    a, b, c = drained(by[44], y["k"], y["j"], y["stages"], y["groups"]), lot(by[44], y, y["groups"]), lot(by[44], y, y["groups"] - 1)
    ok = ok and max(abs(u / v - 1) for u, v in zip(a, b)) < 0.015 < abs(c[2] / a[2] - 1)
    print("controls: %s (printed 149; 185, 140; 178, 111; 156, 529; 288, 397; 355, none); a drained session of row 44: %.2f, %.2f, %.2f, by lot %.2f, %.2f, %.2f, with a group less %.2f signatures: %s"
          % (" | ".join(seen), *a, *b, c[2], "hold" if ok else "MISSED"))
    print("1. row | chance 0.99 within 18; 22; 26 rounds | pools repeat, within 18; 22; 26; 35 | within 26: stages x blocks x attempts, groups; pools; log2 first signatures in 2^44 listed attempts, and of false marks over them"
          " | a set that signs often, within 7.5; 10 rounds | its session: kB sent; signatures")
    for n in SHOWN:
        r = by[n]
        sure, again = firsts(r, False), firsts(r, True)
        x, y = best(again, 26), often(r, 7.5)
        life = 44 - log2(x["listed"])
        marks = life + X2 + log2(20 * (x["pools"] * (51 + 10 * x["groups"]) * r.signers * (r.signers - 1) + x["calls"] * 577 * r.signers * (r.t - 1)))
        print("%d %s | %s | %s | %d x %d x %d, %d; %.2f; %.1f, %.1f | %s; %s | %.0f; %.1f" % (n, r.name, "; ".join(show(best(sure, m)) for m in (18, 22, 26)), "; ".join(show(best(again, m)) for m in (18, 22, 26, 35)),
              x["stages"], x["j"], x["k"], x["groups"], x["pools"], life, marks, show(y), show(often(r, 10)), y["pool"][0] / 1e3, y["made"]), flush=True)
    x = best(firsts(by[44], True), 26)
    pool_, each, call, slots = fields(by[44], x["k"], x["j"] * x["stages"], x["groups"], x["tree"])
    print("2. Row 44 within 26 rounds, by part: sessions %.0f; %.0f, blocks %.0f; %.0f, calls %.0f; %.0f; %d slots" % (*[x["pools"] * w / 1e3 for w in pool_], *[x["attempts"] / x["k"] * w / 1e3 for w in each], *[x["calls"] * w / 1e3 for w in call], slots))
    print("3. Smaller blocks (priced; the ripple in nats): row, block | pools repeat, within 22; 26 | often, within 7.5 | ripple")
    for n, k in ((41, 2), (43, 10), (44, 11), (49, 18), (54, 6), (57, 6), (64, 2)):
        r, z = by[n]._replace(k=k), firsts(by[n], True, k)
        print("%d, %d | %s; %s | %s | %.4f" % (n, k, show(best(z, 22)), show(best(z, 26)), show(often(by[n], 7.5, k)), sized.ripple_cost(r, sized.rippled(r))))

    def sent_by_toss(r):
        blocks = max(b for b in range(1, 999) if fields(r, r.k, b, 1, False))
        f = {a: x for a, x, _ in engine.fields(r.signers, *late.shape("late", r.chain, r.comb, r.k, blocks, 1, False), "late 256", 10)}
        return (f["nonces"] + f["samples"] + smp.upload(r.signers, 1, 5)[0] + costs.listed(r.signers, 48 * blocks + 96)[0]) / (blocks * r.k)
    least = min((sent_by_toss(r), r.no) for r in sized.ROWS)
    print("4. Bytes that a party has sent for a listed attempt at the toss, in a full session with one group: %.0f at the least (row %d), so %.1f PB for 2^44" % (*least, least[0] * 2 ** 44 / 1e15))
    most = lambda r: r.k * max(b for b in range(1, 999) if fields(r, r.k, b, 1, False))
    print("   core-years for 2^44 attempts by the model of work on whole sessions: %.0f at the least" % min((650 * (r.signers - 1) / 16 / most(r) + 400 * 7 * 25e-6) * 2 ** 44 / 3.156e10 for r in sized.ROWS))
    print("5. Rows of J and H at 2^72 under the same search, within 26 rounds: row | chance 0.99; repeated")
    for n in (211, 212, 213, 214, 203, 147, 221, 142):
        print("%d | %s; %s" % (n, show(best(firsts(old[n], False), 26)), show(best(firsts(old[n], True), 26))), flush=True)
    print("6. Other cells. row | log2 first signatures at chance 0.99, and where pools repeat within 18 | a set that signs often: log2 signatures; bound on a false mark")
    for n in (44, 49, 55, 63, 64, 65):
        r = by[n]
        z, y = best(firsts(r, True), 18), often(r, 7.5)
        used, calls, made = drained(r, y["k"], y["j"], y["stages"], y["groups"])
        sessions = 2.0 ** 44 / (y["j"] * y["stages"] * y["k"])
        print("%d | %.1f, %.1f | %.1f; %.2f" % (n, 44 - log2(best(firsts(r, False), 26)["listed"]), 44 - log2(z["listed"]), log2(sessions * made),
              sessions * 2.0 ** X2 * 20 * ((51 + 10 * y["groups"]) * r.signers * (r.signers - 1) + calls * 577 * r.signers * (r.t - 1))))
    x, mark = best(firsts(by[68], True), 26)["cost"][0] / 1e3, lambda values, n: X2 + log2(20 * values * n * (n - 1))
    ok = ok and 0 <= mark(800, 17) + 42.67 < 0.03
    print("7. Row 68: the set-up of 46 MB is repaid after %.0f new sets against a pool of squares (2,568 kB), %.0f against 511 kB and %.0f against 379; its 8.4 MB over that of L after %.0f (150 kB). A false mark at 747 values among 25, 30 and 31: 2^%.2f, 2^%.2f, 2^%.2f; control, 800 values among 17: 2^%.2f for the 2^-42.67 of lasting_samples_rows.out"
          % (ceil(45.9e3 / (2568 - x)), ceil(45.9e3 / (511 - x)), ceil(45.9e3 / (379 - x)), ceil(8.4e3 / (150 - x)), mark(747, 25), mark(747, 30), mark(747, 31), mark(800, 17)))
    later, unused = [], []
    for r in map(by.get, SHOWN):
        y = often(r, 7.5)
        (used, _, made), short = drained(r, y["k"], y["j"], y["stages"], y["groups"]), drained(r, y["k"], y["j"], y["stages"] - 1, y["groups"])[0]
        later.append(used / made - 1), unused.append((1 - used + short) * y["j"] * (y["k"] * 352 * r.fmt.k + 64) / made / y["cost"][0])
    print("8. A set that signs often, within 7.5 rounds: a round for each further Commit of a message adds %.1f to %.1f rounds; if each Reveal carries the next Commit, a stage that a session leaves unused adds about %.1f%% at most to the bytes sent"
          % (min(later), max(later), 100 * max(unused)))
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
