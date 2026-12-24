"""Bytes against rounds for the levers on the pooled pick (ideas/test-hidden/glaze-pooled-levers.md, Round count and Reducing bytes).

Run: python3 pooled_levers_costs.py   (about five minutes)
Controls: with no lever the model returns the printed rows of pooled_pick_costs.py; the tail that sets the cap on Gamma meets a simulation. No row of part 1 lies under the floor of Lemma 5 of proofs/glaze-pooled-pick.md, so none is raised to it.
A pool under a key that ends may give no more signatures than the count that its variance covers. Rounds take each nonce as committed before its message.
"""
from _pooled_levers import *

ok = True
for form, seen in ((dict(), (90, 102, 49)), (dict(block=2, levels=[6, 6], quick=True, tree=True), (126, 144, 23))):
    c = cost(F87, *room(0.086, 32, 4)[:2], passes(F87, 105000, 24000), 32, 4, True, 17, **form)
    ok = ok and all(abs(a - b) < 1 for a, b in zip((c[0], c[1], c[3]), seen))
    print("control: %.0f; %.0f kB in %.0f rounds, printed %d; %d in %d" % (c[0], c[1], c[3], *seen))
rng = np.random.default_rng(1)
l = np.array([7 / 110 ** 2, 7 * .663 ** 2 / 24.5 ** 2, .663 ** 2 / 45 ** 2]); l /= l.sum()
draw = sum(w / n * rng.gamma(n, size=4000000) for w, n in zip(l, (7, 7, 1)))
v, top, _ = shape(F87, NARROW, 1, 1, 105000, 24000, 1)
x = top * np.interp(2, range(1, 11), caps((7, 7, 1), tuple(l), 0.0)) * v / variance(F87, NARROW, 1, 1, 105000, 24000, 1)
ok = ok and 0.7 < (draw > x).mean() * 12800 < 1.4
print("control: the cap for one rest is passed at a root with chance %.2e, for 1 in 12,800" % (draw > x).mean())
H, Q, T, V = dict(quick=False), dict(quick=True), dict(quick=True, tree=True), dict(quick=True, tree=True, last="travel")
# key: deviations, then forms (K, D, rank, wide, first test, radices, nonces side by side, rest)
ROWS_ = {"65, 7 of 10": ((115000, 23500), ((16, 4, 2, True, "coarse", None, 1, H), (16, 4, 2, True, "coarse", [4, 4], 1, T), (16, 4, 2, True, "merged", [4, 4], 1, V), (16, 4, 2, True, "coarse", [16], 2, V))),
         "65, 13 of 19": ((125000, 26000), ((64, 4, 4, False, "coarse", None, 1, H), (64, 4, 4, False, "coarse", [8, 8], 1, T), (64, 4, 4, False, "coarse", [8, 8], 2, T), (64, 4, 4, False, "coarse", [8, 8], 4, V))),
         "65, 17 of 25": ((132500, 28000), ((128, 4, 4, False, "coarse", None, 1, H), (128, 4, 4, False, "coarse", [5, 5, 6], 2, T), (128, 4, 4, False, "coarse", [11, 12], 3, V))),
         "87, 17 of 25": ((105000, 23000), ((32, 4, 2, False, "coarse", None, 1, H), (32, 4, 2, False, "coarse", [4, 4, 2], 1, T), (32, 4, 2, False, "coarse", [6, 6], 1, T), (32, 4, 2, False, "coarse", [6, 6], 2, V), (16, 4, 4, False, "coarse", [16], 3, V))),
         "87, 17 of 25, fours": ((107500, 23000), ((32, 4, 2, False, "coarse", None, 1, H), (32, 4, 2, False, "coarse", [4, 4, 2], 1, T), (32, 4, 2, False, "coarse", [6, 6], 1, V), (32, 4, 2, False, "coarse", [6, 6], 2, V))),
         "87, 17 of 25, two blocks": ((110000, 24500), ((64, 4, 4, False, "coarse", None, 1, H), (64, 4, 4, False, "coarse", [4, 4, 4], 1, V), (64, 4, 4, False, "coarse", [8, 8], 2, T), (64, 4, 4, False, "coarse", [8, 8], 3, V))),
         "87 narrower, 17 of 25": ((105000, 23000), ((16, 4, 4, True, "coarse", None, 1, H), (16, 4, 4, True, "coarse", [4, 4], 1, Q), (16, 4, 4, True, "coarse", [4, 4], 1, T), (16, 4, 4, True, "merged", [4, 4], 1, V), (8, 4, 8, True, "coarse", [8], 2, V))),
         "87 narrower, triples": ((105000, 23500), ((16, 4, 4, False, "coarse", None, 1, H), (16, 4, 4, False, "coarse", [4, 4], 1, Q), (16, 4, 4, False, "coarse", [4, 4], 1, T), (16, 4, 4, False, "coarse", [4, 4], 2, V), (16, 4, 4, False, "coarse", [16], 2, V))),
         "87 narrower, pairs": ((105000, 22500), ((32, 4, 2, False, "coarse", None, 1, H), (32, 4, 2, False, "coarse", [4, 4, 2], 1, T), (32, 4, 2, False, "coarse", [6, 6], 1, T), (32, 4, 2, False, "coarse", [6, 6], 2, V), (16, 4, 4, False, "coarse", [16], 3, V))),
         "87 narrower, no shared seed": ((107500, 23500), ((64, 4, 2, False, "coarse", None, 1, H), (64, 4, 2, False, "coarse", [4, 4, 4], 1, T), (64, 4, 2, False, "coarse", [8, 8], 1, V), (64, 4, 2, False, "coarse", [8, 8], 2, V)))}
show = "%.0f; %.0f kB, %.1f nonces, %.1f rounds, %.2f s, pool of %.0f"
print("1. Rows, at the cap 5.4 on Gamma: v, the least cap that 99% of keys meet, omega^2, steps hidden (1.3 asked), deviation (0.038 asked); then each form")
for name, ((f, s), forms) in ROWS_.items():
    fmt, widths, var, rests, short, t = KEYS[name]
    v, top, om = shape(fmt, widths, var, rests, f, s, t); v, least_cap, top = round(v, 3), top, 5.4
    ok = ok and least_cap < top and om * v / t * .58 >= .0071 ** 2 and v / t * .58 >= .0379 ** 2
    print("  %s (%d, %d): %.3f, %.1f, %.3f, %.1f, %.3f" % (name, f, s, v, least_cap, om, sqrt(om * v / t * .58) * 128 / log(2), sqrt(v / t * .58)))
    for key in dict.fromkeys(x[:4] for x in forms):
        K, D, rank, wide = key
        r, a0, cap, a = room(v, K, D, 6, top, wide, rank)
        least = min(sum(a[i] * pp.He(i, np.linspace(-14, 14, 5601) * sqrt(v), v * y) for i in range(D + 1)).min() for y in (.58, 1, 1.42))
        tail = far(v, K, D, 1.95 if wide else 4, 6, top, wide, rank)
        ok = ok and K * least > 246 * r / 2 ** (14 if wide else 15) and tail < -141
        print("    K %d, best 1/%d, circle %s: R %.1f, envelope %s, least %.2f, format %.2f, log2 Pr[S_K > %s] %.0f, at 2R %.0f" % (K, rank, "4R" if wide else "2R", r, ", ".join("%.3f" % z for z in a), least, format_rate(fmt, f, s, 4096, rank), "1.95R" if wide else "4R", tail, far(v, K, D, 1.98, 6, top, wide, rank)))
        for _, _, _, _, first, levels, block, rest in (x for x in forms if x[:4] == key):
            print("      %s, %s, %d, %s%s: %s" % (first, levels or "halving", block, "tree" if rest.get("tree") else "chain", ", travel" if "last" in rest else "", show % cost(fmt, r, a0, format_rate(fmt, f, s, 4096, rank), K, D, short, t, block, levels, first=first, wide=wide, copies=True, rank=rank, **{"last": "none", **rest})) + ", %.1f masks a nonce" % cost.masks)
print("2. One lever at a time, at halving with the chain")
for name, f, s, K in (("87, 17 of 25", 105000, 24000, 32), ("87, 17 of 25, pairs", 110000, 25000, 64), ("65, 17 of 25", 132500, 28500, 128)):
    fmt, widths, var, rests, short, t = KEYS[name]
    v, top = round(shape(fmt, widths, var, rests, f, s, t)[0], 3), 5.4
    kw, out = {}, []
    for what, tp, rank, off, more in (("as printed", 5.4, 8, 4096, {}), ("no verdict", 5.4, 8, 4096, dict(last="none")), ("coarse first test", 5.4, 8, 4096, dict(first="coarse")), ("copies", 5.4, 8, 4096, dict(copies=True)),
                                      ("best quarter", top, 4, 4096, {}), ("16,384 offsets", top, 4, 16384, {})):
        kw.update(more)
        c = cost(fmt, *room(v, K, 4, 6, tp, False, rank)[:2], format_rate(fmt, f, s, off, rank), K, 4, short, t, rank=rank, offsets=off, **kw)
        out.append("%s %.0f, %.0f, %.2f" % (what, c[0], c[3], c[4]))
    print("  %s (kB, rounds, s): %s" % (name, "; ".join(out)))
print("3. Levers that do not pay")
r, a0 = room(0.086, 32, 4)[:2]; n = r / 32 / 0.97
four = 4 * (UP + 3 * PR + OP + (UP + OP) / 6)      # four more computed values with MACs, beside the kit with its further copies
print("  tuples: %.0f B a challenge for %.0f, so %.1f kB more on 87, 17 of 25, for %.1f rounds, and %.1f kB for 1.9 rounds at K 16" % (kit("score4", None) + four, kit("score4", None), (n * 32 * four - 930) / 1e3, n, (1.9 * 16 * four - 930) / 1e3))
for v, K in ((0.086, 32), (0.166, 64), (0.319, 128)):
    r, a0 = room(v, K, 4)[:2]; h = K * a0 / r      # one guard runs on each nonce that does not end high, in one stage or two
    print("  two stages at v %.3f, K %d: %+.1f kB and %+.1f rounds per nonce" % (v, K, ((1 - h) * 2229 - h / 2 * (K / 2 * 229 + 2229)) / 1e3, (1 - h / 2) * 2 + (1 - h) * 4 - h / 2 * 4))
out = []
for name, f, s, K in (("87, 17 of 25", 105000, 24000, 32), ("87, 17 of 25, two blocks", 110000, 25000, 64), ("65, 17 of 25", 132500, 28500, 128), ("65, 7 of 10", 115000, 23500, 16)):
    fmt, widths, var, rests, short, t = KEYS[name]
    v, top, _ = shape(fmt, widths, var, rests, f, s, t)
    low, r = room(round(v, 3), K, 4, 6, top)[0], room(round(v, 3), K, 4)[0]
    out.append("%.2f at v %.3f: %.1f for %.1f (%.1f%%)" % (top, v, low, r, 100 * (1 - low / r)))
print("  each row's least cap on Gamma, with the second peak that it allows, and R: %s" % "; ".join(out))
print("  a filter at 5 tau: R %s for %s" % (", ".join("%.0f" % room(v, K, 4, 5)[0] for v, K in ((.086, 32), (.166, 64), (.319, 128))), ", ".join("%.0f" % room(v, K, 4)[0] for v, K in ((.086, 32), (.166, 64), (.319, 128)))))
print("  release kits, plain and travelling, at 17 signers: %.0f and %.0f B; coarse kit with its covers %.0f B, a step %.0f B" % (release(17, False)[0], release(17, True)[0], kit("coarse", None) - 85 + 343, kit("step", None) - 205 + 216))
print("4. One challenge under Glaze's joint test, on proved latents, at the prime of 44 bits: attempts; then blocks of 1, 3 and 6: kB sent; received; rounds; seconds")
u44, p44, o44 = 14.25, 6.0, 5.5
mac = u44 + 3 * p44 + o44 + 3 * (u44 + o44) / 8
attempt = 257 * mac + 370 + 1800 + 2 * mac + 12 * (u44 + p44) + 3 * u44 + 9 * p44 + 4 * o44 + 10 * mac + 18 * u44 + 12 * p44 + 9 * o44      # latent, proof, coin, coarse kit, travelling check
print("  an attempt beside its cells: %.1f kB, of it the latent %.1f" % (attempt / 1e3, 257 * mac / 1e3))
# Keys that end take the variances of rows 6, 2 and 4 of proofs/glaze-set-counts.md, Table 2, whose pools give COUNT signatures. No pool here may give more.
COUNT = {0.878: 1157, 0.808: 201, 0.977: 517}
for name, fmt, widths, var, short, t, f, s_, loss in (("87 narrower, 17 of 25", F87, NARROWER, 2.4024, True, 17, 107500, 25000, 74), ("87 narrower, triples", F87, NARROWER, 3.6, False, 17, 107500, 25000, 74),
                                                     ("87, triples, late mark", F87, NARROW, 0.878, False, 17, 107500, 25000, 74), ("87, triples, early mark", F87, NARROW, 0.878, False, 17, 105000, 24000, 40),
                                                     ("65, triples, late mark", F65, WIDE, 0.808, False, 17, 125000, 27000, 74), ("65, triples, early mark", F65, WIDE, 0.977, False, 17, 120000, 26000, 40), ("65, 7 of 10", F65, WIDE, 1.86, True, 7, 117500, 25000, 74)):
    v, p = round(variance(fmt, widths, var, ALL if t == 17 else 840, f, s_, t), 3), format_rate(fmt, f, s_, 4096, 8)
    pp.LOSS = loss * log(2); setting(6, 5.4, True, 1); a = pp.spread(v, 1, 0)[0] * 1.07 / p; out = []
    for b in (1, 3, 6):
        blocks = 1 / (1 - (1 - 1 / a) ** b); n, z = b * blocks, 32 * fmt.l * (20 if short else 23)
        sent = n * (32 * fmt.k * 11 + 96 + attempt) + (z + 200 * t) / p + 2.14e6 * n / 3450
        out.append("%.0f; %.0f; %.1f; %.2f" % (sent / 1e3, (sent + n * ((t - 2) * 466 + 1.3e6 / 3450) - z / p) / 1e3, 3 * blocks + 2 / p, n * (0.046 + 0.3e-6 * attempt)))
    room.cache_clear(); vv = max(round(variance(fmt, widths, var, ALL if t == 17 else 840, f - 2500, s_ - 1500, t), 3), 0.0025 * t); K = 8 if vv < .04 else 16 if vv < .07 else 32
    pick = [cost(fmt, *room(vv, K, 4, 6, 5.4, False, 2)[:2], format_rate(fmt, f - 2500, s_ - 1500, 4096, 2), K, 4, short, t, b, lv, first="coarse", copies=True, rank=2, pool={"65, triples, late mark": 200, "65, triples, early mark": 500}.get(name, 1000), **x) for b, lv, x in ((1, None, dict(last="none")), (2, {8: [8], 16: [4, 4], 32: [6, 6]}[K], V))]
    most = max(3450 / a, *(c[5] for c in pick))
    ok = ok and ("mark" not in name or most <= COUNT.get(var, 0))
    print("  %s, v %.3f: %.1f | %s | the pick at K %d: %s" % (name, v, a, " | ".join(out), K, " | ".join("%.0f; %.0f; %.0f" % (c[0], c[1], c[3]) for c in pick))
          + (" | at the variance %.3f a pool gives at most %.0f signatures, for %d" % (var, most, COUNT[var]) if var in COUNT else ""))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
