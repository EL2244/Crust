#!/usr/bin/env python3
"""The prices and conditions of proofs/glaze-lasting-pool-setup.md.
Run: python3 lasting_setup_costs.py   (from code/calc/variants; a second)

MB are 10^6 bytes of one party, sent; received in the mean. A store is what a set-up writes, as in the rows store-engine of benchmarks/rows/glaze-lasting.jsonl.
It holds no signing key, no file of the steering and no pool. Seconds come from stored rows (_lasting_rates.py) and timed units (_unit_times.py).
The split of a set-up's time is a fit: a line through two stored sizes, which must meet the third where a line through zero misses it. Other work on streams is taken in proportion to their bytes. Controls: the counts return the measured session of unaided Moulin's engine on two ciphertexts and a pair
and its printed batch of 32, and each of eleven changed forms fails a condition. Of the thirteen conditions, four fail alone on such a form, four only beside another, and five on none.
"""
from dataclasses import replace

from _lasting_setup import *
from _vole_bytes import base

two = lambda x: "%.3f; %.3f" % (x[0] / 1e6, x[1] / 1e6)
small = dict(degree=256, rank=32, bits=132, **LATE)
FORMS = (("main, 10 x 1024, 160 bits", Form(rank=10, bits=160, **MAIN)), ("late, 32 x 256, 132 bits", Form(**small)), ("late, 8 x 1024", Form(bits=132, **LATE)),
         ("main at 13 of 19", Form(parties=19, signers=13, rank=10, bits=160, **MAIN)), ("late, 32 x 256, at 13 of 19", Form(parties=19, signers=13, **small)),
         ("late, 8 x 1024, at 13 of 19", Form(parties=19, signers=13, bits=132, **LATE)),
         ("main, 5 x 2048 (no session constants)", Form(degree=2048, rank=5, bits=160, **MAIN)), ("late, 16 x 512 (no session constants)", Form(degree=512, rank=16, bits=132, **LATE)))
MODULES = 60.2e6 - 2.14e6     # the fixed part on modules, proofs/moulin-engine-modules.md, section 8
TOSSED = sum(base()) / 2   # half of the base transfers with a tossed key, with nodes of 64 bytes in their proof

if __name__ == "__main__":
    small, batch = session(17, (2, 1, 0, 0))[0], costs.batch_run(17, 32, costs.HASHED)[0]
    ok = abs(small / 2.7e6 - 1) < 0.02 and abs(batch / 61.8e6 - 1) < 0.003 and abs(session(17, (2, 0, 0, 0))[0] / small - 1) > 0.02
    print("control: a session on two ciphertexts and a pair %.2f MB (measured 2.7), a batch of 32 %.1f (printed 61.8): %s" % (small / 1e6, batch / 1e6, "hold" if ok else "MISSED"))
    main, late = FORMS[0][1], FORMS[2][1]
    broken = (replace(main, lanes=40), replace(main, lane=(20, None)), replace(main, degree=256, rank=40), replace(late, k=8), replace(late, lanes=10), replace(late, wide=(14, None)),
              replace(late, wide=(10, None)), replace(late, bits=56), replace(late, degree=131072, rank=1), replace(late, bits=130), replace(main, parties=30, signers=17))
    print("control: changed forms that fail a condition: %d of %d" % (sum(not conditions(f)["holds"] for f in broken), len(broken)))
    print("1. form | ciphertexts, pairs, largest row of B^2 | rows, columns | MB | store of the set-up alone | with seeded tags: MB | store | GB of streams | rounds")
    for name, f in FORMS:
        x = layout(f)
        print("%s | %d, %d, %d | %d, %d | %s | %.3f | %s | %.3f | %.0f | %d" % (name, x[0], x[1], x[4], f.rows, f.columns, two(total(f)), store(f) / 1e6, two(total(f, True)), store(f, True) / 1e6, streams(f) / 1e9, ROUNDS(f)))
    print("2. parts, MB sent")
    for name, f in FORMS[:3]:
        print(name + ": " + ", ".join("%s %.2f" % (k, v[0] / 1e6) for k, v in parts(f).items()))
    print("3. conditions, log2: form | iota | b_W | one lane, all | the tie | masks | at 2^10 set-ups: digits, keys of runs, bits of the factor | an honest run fails at steps 2 and 8 | hold")
    for name, f in FORMS:
        c = conditions(f)
        print("%s | %.1f | %.1f | %.2f, %.1f | %.3f | %.2f | %.2f, %.2f, %.2f | %.0e | %s" % (name, c["iota"], c["bound"], c["one"], c["lanes"], c["tie"], c["masks"], c["digits"], c["runs"], c["factor"], c["fails"], c["holds"]))
    print("4. longer rows at d = 8: k | main: MB sent, store | late")
    for k in (9, 12, 16, 24, 48):
        print("%d | %.0f, %.0f | %.1f, %.1f" % (k, *[y / 1e6 for f in (main, late) for y in (total(replace(f, k=k))[0], store(replace(f, k=k)))]))
    p = parts(late)
    engine = lambda groups: session(25, (9 * groups, 20 * groups, 0, 0))[0] - session(25, (0, 0, 0, 0))[0]
    group, count = engine(1) + p["hand over"][0], 600 * late.columns * late.digit
    print("5. other roads at 17 of 25, MB sent: base transfers from the engine %.1f, with a tossed key %.0f; all transfers for trees from the engine, with no run, %.0f; on modules main %.0f, late %.0f;"
          % (group / 1e6, 24 * TOSSED / 1e6, (engine(up(count // 4, SLOTS)) + hand_over(25, count)[0]) / 1e6, (total(main)[0] + MODULES) / 1e6, (total(late)[0] + MODULES) / 1e6),
          "MACs under one folded key of 14 or 8 digits %.0f, %.0f in place of %.1f; all 25 deal each value %.1f in place of %.1f"
          % (24 * late.n * 14 * late.res / 1e6, 24 * late.n * 8 * late.res / 1e6, p["rows"][0] / 1e6, p["deal"][0] * 25 / 17 / 1e6, p["deal"][0] / 1e6))
    print("6. the late form with the MAC row on the triangle and no rows for it, MB more in the engine and the largest row of B^2 (cap 24):",
          ", ".join("degree %d: %.1f, %d" % (f.degree, (session(25, layout(replace(f, square=True)))[0] - session(25, layout(f))[0]) / 1e6, layout(replace(f, square=True))[4]) for f in (late, FORMS[1][1])))
    sizes = lambda f: [n for n in range(4, 33) if all(conditions(replace(f, parties=n, signers=t))["holds"] for t in range(2, n + 1))]
    wide = replace(FORMS[1][1], parties=32)
    print("7. largest N at which all T hold: main %d, main with 52 lanes %d, late %d and %d; a second group from 26 parties adds %.1f MB; late, 32 x 256, at 17 of 32: %s MB, store %.0f"
          % (max(sizes(main)), max(sizes(replace(main, lanes=52))), max(sizes(late)), max(sizes(FORMS[1][1])), (session(26, (18, 40, 0, 0))[0] - session(26, (9, 20, 0, 0))[0]) / 1e6, two(total(wide)), store(wide) / 1e6))
    from _lasting_rates import BYTE, SETUP
    from _unit_times import BLOCK, TIME
    (s0, b0), (s1, b1), (s2, b2) = SETUP[10], SETUP[19], SETUP[25]
    fixed = s2 - b2 * (s2 - s1) / (b2 - b1)
    calls = lambda f: 2 * (f.parties - 1) * f.columns * 2 ** f.digit * (1 + up(f.rows + up(f.lanes, f.k) + 3, int(BLOCK // f.res)))      # one for the tree, and blocks of whole words with a spare
    other = (s2 - fixed - calls(late) * TIME["keccak-12-four"]) / b2
    print("8. work at 17 of 25. The stored late set-up took %.0f s for %.0f GB, or %.1f GB a second: %.0f s for %d million calls of TurboSHAKE256, %.0f s of other work on the streams and %.0f s that do not grow with the partners"
          % (s2, b2 / 1e9, 1e-9 / BYTE, calls(late) * TIME["keccak-12-four"], calls(late) / 1e6, other * b2, fixed))
    print("   the line through the set-ups among 19 and 25 gives %.1f s among 10, where %.1f s is stored" % (fixed + b0 * (s2 - s1) / (b2 - b1), s0))
    hashes = [(how, lambda f, name=name: calls(f) * TIME[name]) for how, name in (("SHAKE256, one stream at a time", "shake-shake256"), ("four side by side", "keccak-24-four"), ("TurboSHAKE256, four side by side", "keccak-12-four"))]
    hashes.append(("AES-256 in counter mode", lambda f: streams(f) * TIME["aws-lc-aes-ctr"]))
    print("   seconds of a late set-up and minutes of a main one, the streams alone and in all: " + "; ".join(
        "%s, %.0f and %.0f s, %.1f and %.1f minutes" % (how, t(late), t(late) + other * b2 + fixed, t(main) / 60, (t(main) + other * streams(main) + fixed) / 60) for how, t in hashes))
    ok = ok and abs((fixed + b0 * (s2 - s1) / (b2 - b1)) / s0 - 1) < 0.05 < abs(b0 * BYTE / s0 - 1)
    ok = ok and sizes(replace(main, lanes=52)) == sizes(late) == sizes(FORMS[1][1]) == list(range(4, 33))
    sys.exit(0 if ok and all(conditions(f)["holds"] for _, f in FORMS) and not any(conditions(f)["holds"] for f in broken) else 1)
