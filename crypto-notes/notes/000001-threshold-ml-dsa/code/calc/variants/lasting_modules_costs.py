#!/usr/bin/env python3
"""The constants, conditions and prices of proofs/glaze-lasting-setup-modules.md.
Run: python3 lasting_modules_costs.py   (from code/calc/variants; some seconds)

MB are 10^6 bytes of one party, sent; received in the mean over roles. Controls: the count of the parts that stay returns the printed set-ups on the ring,
and each of 35 changes, on 27 constants, fails a condition. They leave kappa, the width 4.2, the ranks, the shares of masks and the count of transfers alone.
"""
import sys

from _lasting_modules import *
from _vole_bytes import base

two = lambda x: "%.3f; %.3f" % (x[0] / 1e6, x[1] / 1e6)
FORMS = (("rank 18", Form()), ("rank 18, key of rank 35", Form(key=35)), ("rank 32", Form(aux=32, **HIGH)), ("rank 35, key of rank 35", Form(key=35, aux=35, **HIGH)))
old = lambda n, t, k=32: ring.Form(parties=n, signers=t, degree=256, rank=k, bits=132, **ring.LATE)
sizes = lambda f: [(n, t) for n in range(2, 33) for t in range(2, n + 1) if not conditions(replace(f, parties=n, signers=t))["holds"]]
half = lambda c: (c[0], c[1] // 2)

if __name__ == "__main__":
    a, b = ring.total(old(25, 17)), samples.total(old(25, 17))
    alone = lambda total: tuple(x - y for x, y in zip(total(old(17, 17)), ring.parts(old(17, 17))["deal"]))      # nothing is dealt at N = T
    six = [tuple(round(y / 1e6) for y in x) for x in (a, b, ring.total(old(19, 13)), samples.total(old(19, 13)), alone(ring.total), alone(samples.total))]
    ok = six == [(37, 24), (46, 36), (31, 21), (37, 30), (20, 18), (26, 26)]
    print("control: the six printed set-ups on the ring %s: %s" % (six, "hold" if ok else "MISSED"))
    f = Form(parties=32, signers=32)
    changed = [replace(f, noise=half(f.noise)), replace(f, pair_noise=half(f.pair_noise)), replace(f, value=half(f.value)), replace(f, cut=69), replace(f, pair_cut=70), replace(f, step=91),
               replace(f, step=94), replace(f, open_cut=87), replace(f, hand_cut=109), replace(f, lift=(12, 0)), replace(f, signers=2, lift=half(f.lift)), replace(f, digits=9), replace(f, opened=160), replace(f, hard=2.0**61.2)]
    changed += [replace(f, y=f.y[:i] + (half(f.y[i]),) + f.y[i + 1:]) for i in (1, 4, 5)] + [replace(f, y=f.y[:3] + ((23, 0),) + f.y[4:]), replace(f, y=((4, 300),) + f.y[1:]), replace(f, y=f.y[:2] + ((10, CHAIN[10] // 2),) + f.y[3:])]
    changed += [replace(f, bound=f.bound[:i] + (f.bound[i] * x // 4,) + f.bound[i + 1:]) for i in range(6) for x in (3, 1024 if i == 4 else 8)]
    changed += [replace(f, cover=f.cover[:i] + (half(f.cover[i]),) + f.cover[i + 1:]) for i in range(3)]
    failed = sum(not conditions(g)["holds"] for g in changed)
    entries = lambda g: {(k, i, x) for k, v in vars(g).items() if k != "signers" for i, x in enumerate(v if k in ("y", "bound", "cover") else [v])}
    print("control: changes that fail a condition: %d of %d, on %d constants" % (failed, len(changed), len({e[:2] for g in changed for e in entries(g) - entries(f)})))
    print("1. form | MB on trees | on samples | at 13 of 19 | among 17 alone | base transfers for one pair alone, both ends | sizes 2 <= T <= N <= 32 that fail")
    bad = 0
    for name, g in FORMS:
        x, small, few = sizes(g), replace(g, parties=19, signers=13), replace(g, parties=17)
        bad += len(x)
        print("%s | %s | %s | %s and %s | %s and %s | %.2f | %d" % (name, two(total(g)), two(total(g, "samples")), two(total(small)), two(total(small, "samples")), two(total(few)), two(total(few, "samples")), link_later(g) / 1e6, len(x)))
    print("on the ring | %s | %s | %s and %s | %s and %s; key of rank 35 %s and %s" % (two(a), two(b), two(ring.total(old(19, 13))), two(samples.total(old(19, 13))), two(alone(ring.total)), two(alone(samples.total)),
                                                                                  two(ring.total(old(25, 17, 35))), two(samples.total(old(25, 17, 35)))))
    modules, tossed, short = 60.2e6 - 2.14e6, sum(base()) / 2, (216 * 13632 + 430e3) / 2      # the fixed part on modules; half of 256 and of 216 transfers with a tossed key and their proof
    big = lambda n, t: ring.Form(parties=n, signers=t, bits=132, **ring.LATE)
    print("the ring at degree 1,024 | %s | %s | %s and %s; key of rank 35 at 13 of 19 %s and %s" % (two(ring.total(big(25, 17))), two(samples.total(big(25, 17))), two(ring.total(big(19, 13))), two(samples.total(big(19, 13))),
                                                                                                 two(ring.total(old(19, 13, 35))), two(samples.total(old(19, 13, 35)))))
    gain = ring.parts(old(25, 17))["deal"][0] - shares(Form())[0]
    print("the engine on modules, sent: %.0f on trees, %.0f on samples, or %.0f and %.0f with drawn sharings; this file with 216 base transfers on a tossed key (%.1f MB a pair): %.0f and %.0f" % ((a[0] + modules) / 1e6, (b[0] + modules) / 1e6,
          (a[0] + modules - gain) / 1e6, (b[0] + modules - gain) / 1e6, 2 * short / 1e6, *[(total(Form(), x)[0] - parts(Form())["pairs"][0] + 24 * short) / 1e6 for x in ("trees", "samples")]))
    print("shares at 17 of 25, drawn %s, dealt %s; at 13 of 19 %s and %s" % (two(shares(Form())), two(shares(Form(), True)), two(shares(Form(parties=19, signers=13))), two(shares(Form(parties=19, signers=13), True))))
    move = lambda x, g: (x[0] - ring.parts(g)["deal"][0] + shares(Form())[0], x[1] - ring.parts(g)["deal"][1] + shares(Form())[1])
    print("the ring with drawn sharings: %s on trees, %s on samples; stores %.0f and %.0f MB" % (two(move(a, old(25, 17))), two(move(b, old(25, 17))), ring.store(old(25, 17)) / 1e6, samples.store(old(25, 17)) / 1e6))
    print("a joiner with such base transfers toward 16 partners, MB sent in the mean: %.0f on trees, %.0f on samples (printed 38 and 46)" % (38 - 16 * (tossed - link_later(Form()) / 2) / 1e6, 46 - 16 * (tossed - link_later(Form()) / 2) / 1e6))
    print("2. parts at 17 of 25, MB sent; received")
    for name, g in FORMS[:3:2]:
        print(name + ": " + ", ".join("%s %.2f; %.2f" % (k, v[0] / 1e6, v[1] / 1e6) for k, v in parts(g).items()))
        v = values(g)
        print("   values in the matrices %d and %d; a proof %.2f and %.2f MB; rows %d and %d" % (*v, sum(proof(v[0], g.k1, g.opened)) / 1e6, sum(proof(v[1], g.k2, g.opened)) / 1e6, ceil(v[0] / (g.k1 - g.opened)), ceil(v[1] / (g.k2 - g.opened))))
    print("3. conditions: form, size | least width left: secrets, values, log2 noise | log2 lengths | log2 of hints, samplers | nat of shifts | own square | log2 of the early proof, the tie | wrong, misfit | hops, loss at the cap")
    for name, g in FORMS:
        for n, t in ((25, 17), (32, 32), (32, 2), (32, 17)):
            c = conditions(replace(g, parties=n, signers=t))
            print("%s, %d of %d | %.3f, %.3f, %.2f | %s | %.1f, %.1f | %.3f | %.1f | %.1f, %.1f | %.0e, %.0e | %d, %.1f" % (name, t, n, c["s0"]["secrets"], min(c["s0"]["a"], c["s0"]["d"]), min(c["e0"].values()),
                  ", ".join("%.1f" % x for x in c["lengths"]), c["hints"], c["exact"], c["shifts"], c["square"], c["good"], c["tie"], c["wrong"], c["misfit"], c["hops"], c["loss"]))
    print("4. log2 widths:", ", ".join("%.2f" % log2(width(c)) for c in (f.noise, f.pair_noise, f.value, f.lift, *f.cover, *f.y)), "; caps of the blocks", [cap(x) for x in (*f.sizes[:2], 256, 18 * 256, f.sizes[3], 10, 46080, f.sizes[5])])
    print("5. error of one proof: 2^%.1f at 4,096, 2^%.1f at 8,192, 2^%.1f at 1,024; shifts after one start at 17 of 25: %.4f nat; rounds %d" % (*[log2(soundness(k, 172)) for k in (4096, 8192, 1024)], conditions(Form(), runs=9)["shifts"], ROUNDS))
    whole, keys = Form(key=35, aux=20, digits=11, base=256, **dict(HIGH, k1=4096)), samples.Keys(columns=24, rank=42, diff=20, key=30, draws=5)
    fine = all(conditions(replace(whole, parties=n, signers=t))["holds"] for n in range(2, 26) for t in range(2, n + 1))
    c, runs, guess = conditions(whole, runs=9 * 113), log2(9 * 113), log2(comb(25, 16))
    once, inside = log2(2 ** -109 + 1.12 * 2 ** c["tie"]) + runs, log2(1.12) + guess      # terms in the bracket of Theorem SM6 take its factor
    print("6. whole level (rank 20, key of rank 35, 256 transfers, 11 digits, 24 columns): all sizes up to 25 hold: %s; MB among 25 %s, among 17 %s" % (fine, two(total(whole, "samples", keys)), two(total(replace(whole, parties=17), "samples", keys))))
    print("   113 starts, under the guess of %.1f bits: once 2^%.2f; a call: keys of runs 2^%.1f, a key D 2^%.1f (ten digits 2^%.1f), salts 2^%.1f; hops lose %.1f bits; shifts %.3f nat"
          % (guess, once + guess, runs + log2(5 * 25) - 256 + inside, 1 - 11 * log2(PRIME) + inside, 1 - 10 * log2(PRIME) + inside, -255 + guess, runs + log2(70 + 12 + 11) + guess, c["shifts"]))
    new = lambda n, t, sessions: log2(sessions * 2 ** -109 + 1.12 * 1024 * (n - t + 1) * 2 ** conditions(Form(parties=n, signers=t))["tie"])
    every = [(n, t) for n in range(2, 33) for t in range(2, n + 1)]
    print("7. new terms at 2^10 starts: among all, 2^%.1f at 17 of 25 and 2^%.1f at worst; among sets, 2^%.1f and 2^%.1f; hops of a start among sets at 17 of 25: %d, %.1f bits, %.1f at 113 starts"
          % (new(25, 17, 1024), max(new(n, t, 1024) for n, t in every), new(25, 17, 9 * 1024), max(new(n, t, (n - t + 1) * 1024) for n, t in every), 9 * 86, log2(9 * 86), log2(9 * 86 * 113)))
    g = Form()
    lines = ceil(values(g)[0] / (g.k1 - g.opened)) + 2
    print("8. the first matrix: %d lines, %.0f MB with tree and salts; the coordinator takes in %.2f GB and sends %.2f (ring %.2f and %.2f)"
          % (lines, (lines * 8 * g.k1 * 16.5 + 8 * g.k1 * 160) / 1e6, 25 * total(g)[0] / 1e9, 25 * total(g)[1] / 1e9, 25 * a[0] / 1e9, 25 * a[1] / 1e9))
    # Prices as Table 4 prints them: gates, Core, Rough, quantum sieve.
    stock, price = (203.8, 181.0, 181.0, 191.8), {"rank 18": (229.6, 205.0, 205.0, 215.4), "rank 32, listed": (217.2, 191.6, 190.1, 204.8), "rank 32, secret 3.2": (222.0, 195.9, 195.9, 208.7), "rank 35, listed": (240.4, 216.1, 214.1, 225.8)}
    for name, x in price.items():
        k = 35 if "35" in name else 32      # the rank of the key
        hops = log2(conditions(Form(key=k))["hops"])
        worst, sets = max(conditions(Form(parties=n, signers=t, key=k))["loss"] for n, t in every), max(log2((n - t + 1) * (2 * k + n // 2 + 10)) + 10 for n, t in every)
        print("9. %s: margins after one start %s; at the cap %s; at the worst size %s; among sets %s" % (name, *[", ".join("%+.1f" % (u - v - y) for u, v in zip(x, stock)) for y in (hops, hops + 10, worst, sets)]))
    ok = ok and fine
    sys.exit(0 if ok and failed == len(changed) and not bad else 1)
