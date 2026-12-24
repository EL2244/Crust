"""Prices of key generation for the number in a ring, and the sizes of the joined bounds (proofs/serac-variants-joined.md).

Run:  python3 moulin_variants_keycosts.py              (a few seconds)
      python3 moulin_variants_keycosts.py --controls   prices a dealing with one listed element more; the two marked checks must then fail

Bytes are means over the holders, whose roles turn.
"""
import sys
from math import ceil, comb, exp, log, log2
from pathlib import Path

HERE, WRONG, bad = Path(__file__).resolve().parent, "--controls" in sys.argv, []
DE = {"__file__": str(HERE / "seed_dealt_costs.py"), "__name__": "part"}
exec((HERE / "seed_dealt_costs.py").read_text().split("class Dealt")[0], DE)
blocks, reads, spares, K, RH, F = (DE[x] for x in ("blocks", "reads", "spares", "K", "RH", "F"))
q, R62 = 8380417, 62 * 260 / 8
P = 330 * 2 ** 17 * q + 1


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


listed = lambda M, f, g: (M - f - g) / (g - 1) + WRONG


def fixed(M, f, g, rings, leaves, wires, points=None):
    """Sent and received for name, echoes, test of form, levels, last lists, link and spares. A ring is (bytes, 5 or 1, block counts)."""
    s, (ow, wt, _, dv) = listed(M, f, g), reads(M, f, g)
    drawn, kept = s / (M - f), [sum(2 * x - 2 for x in b) for _, _, b in rings]
    d, n = ceil(log2(leaves / M + 66 * 9)), spares(leaves / 23 / M)
    link = d * (d + 1) * K + 9 * 89 / 8
    up = dict(echoes=96 + 160 * (M - 1), check=sum(e * (1 + drawn + k * ((2 * f + 1) / M + drawn) + 2 * w * (1 + drawn) + 1) for (e, w, _), k in zip(rings, kept)),
              link=link * (1 + s) + 2 * K * ((f + 1) / M + drawn) + n * 3 * (wires[0] * (5 * s + 2) / 3 + wires[1] * s) / 8)
    down = 96 * (M - 1) + 160 + sum(e * ((points or M - 1) * (2 * w + 2) + (2 * w + 1) * dv + k * (1 + dv)) for (e, w, _), k in zip(rings, kept))
    return up, down + (M - 1 + M * wt) * link + 2 * K * (1 + dv) + M * n * 3 * (wires[0] * ow + wires[1] * wt) / 8


def add(cols, top=99):
    """Columns of ready times. A full or half adder costs one gate, its sum is linear and its carry is ready one round later."""
    gates, out, i = 0, [], 0
    while i < len(cols) and i < top:
        c = sorted(cols[i])
        while len(c) > 1 and i + 1 < top:
            k = min(3, len(c))
            t, c, gates = c[k - 1], sorted(c[k:] + [c[k - 1]]), gates + 1
            cols += [[]] * (i + 2 - len(cols))
            cols[i + 1] = cols[i + 1] + [t + 1]
        out.append(max(c))
        i += 1
    return gates, out


def line(f):
    """Gates of a line, and the round in which its last digit is ready. Owned bits stand from round 2 on, and the reply of the sum from round 7."""
    a, t = add([[2] * (f + 1) + [7] for _ in range(23)])
    hi = t[23:23 + (f + 1).bit_length()]
    b, u = add([[t[i]] + ([hi[i]] if i < len(hi) else [2] if i < 13 else [hi[i - 13]] if i - 13 < len(hi) else []) for i in range(20)], 20)
    return a + b, max(u)


def keygen(M, f, g, most=2, points=None):
    s, out, two, one, (ow, wt, dw, dv) = listed(M, f, g), M - f, (2 * f + 1) / M, (f + 1) / M, reads(M, f, g)
    lane, plain, got, (gates, ready) = (5 * s + 2) / 3 / out, (5 * s + 4) / out, 5 * dv + 4 * (1 - dv), line(f)
    squares, small = 258 * 5 * (62 + 61 + 60 + 59), 15 * 16 // 2 + 36 * 37 // 2
    up = dict(q=5632 * 46 * (s / out + two) + 1536 * 23 * one + 260 * (s / out + one),
              bits=258 * (one * 23 * ((5 * s + 2) / 3 + 1) + gates * (two + lane)) + 197 * (two + plain),
              ring=5160 * (62 * lane + one) + squares * two + 62 * (1280 * (plain + one) + 129 * (plain + two) + 51 * plain) + small * two + 51 * one)
    down = 5632 * 46 * (1 + dv) + 1536 * 23 + 260 * (1 + wt) + 258 * ((f + 1) * 23 * ow + 23 + gates * (1 + dw)) + 197 * (1 + got) + 5160 * (62 * dw + 1) + squares + 62 * (1409 * (1 + got) + 51 * got) + small + 51
    ring = blocks(1720 + 1280 + 127 + 51 + 3, None, most)
    levels = max(len(ring), len(blocks(11264 + 3)), len(blocks(86 * gates + 200)))
    fx, more = fixed(M, f, g, [(K, 5, blocks(86 * gates + 200, levels)), (R62, 5, ring), (F, 1, blocks(11264 + 3, levels))], 258 * (f + 1) * 23, (23, 0), points)
    parts = {k: v / 8e3 for k, v in up.items()} | {k: v / 1e3 for k, v in fx.items()}
    whole = lambda n, w, b: (n + w * (1 + sum(2 * x - 2 for x in b)) ) / out      # sharings that a holder deals, with those of the check
    deal, used = comb(M - f - 2, g - 2), ((whole(1720 + 1409 + 51 + 520, 52, ring), 310), (whole(11264 + 22, 11, blocks(11264 + 3, levels)), 23))
    return parts, down / 8e3 + more / 1e3, gates, ready + 13 + levels + 3, sum((ceil(n / deal) * deal - n) * s * w for n, w in used) / 8e3      # lift, plain, Gamma, Y2, D, trees, product, rho, t; salts, echo, lists


print("1. Controls")
kit = lambda M, f, g: ((585 + 1953) * (2 * f + 1) / M + (585 + 302 + 62 * 62) * (5 * listed(M, f, g) + 2) / 3 / (M - f) + 63 * (5 * listed(M, f, g) + 1) / (M - f)) / 8e3
check("marked: these units give a kit among 25 with 8 corrupt %.2f, %.2f and %.2f kB, the 1.14, 0.66 and 0.42 of moulin_variants_costs.out" % tuple(kit(25, 8, g) for g in (2, 3, 5)),
      [round(kit(25, 8, g), 2) for g in (2, 3, 5)] == [1.14, 0.66, 0.42])
rows, ring, leaves = 2 * 1536 * (24 * 150 + 128) / 3, 1536 * 200 / 3, 1536 * 24 * 115
main = blocks(rows + 3)
x, y = fixed(25, 12, 2, [(K, 5, main), (RH, 5, blocks(ring + 3, len(main))), (F, 1, [2])], leaves, (21, 10 / 3)), DE["batch"](25, 12, 2, rows, ring, leaves)
check("marked: a batch on cores costs %.1f kB sent and %.0f received, as seed_dealt_costs.py counts it (%.1f, %.0f)" % (sum(x[0].values()) / 1e3, x[1] / 1e3, sum(y[0].values()) / 1e3, y[1] / 1e3),
      abs(sum(x[0].values()) / sum(y[0].values()) - 1) < 1e-3 and abs(x[1] / y[1] - 1) < 1e-3)
if WRONG:
    print(len(bad), "of 2 marked checks fail")
    sys.exit(len(bad) != 2)

print("2. Key generation on dealt values, kB: modulo q; bits; ring; check; link and spares; all sent; received; gates of a line; rounds | with blocks up to 4 in the ring: sent, rounds | received with f points of a list; whole deals over the ring and modulo q add")
for M, f, gs in ((5, 2, (2,)), (9, 4, (2, 3)), (17, 8, (2, 3, 5)), (25, 8, (2, 3, 5)), (25, 12, (2, 3, 5, 7)), (31, 15, (2, 3, 5))):
    for g in gs:
        (p, d, n, r, w), z = keygen(M, f, g), keygen(M, f, g, 4)
        print(f"   {M}, {f}, keys of {g}: {p['q']:.0f}; {p['bits']:.0f}; {p['ring']:.0f}; {p['check'] + p['echoes']:.0f}; {p['link']:.0f}; {sum(p.values()):.0f}; {d:.0f}; {n}; {r} | {sum(z[0].values()):.0f}, {z[3]} | {keygen(M, f, g, 2, f)[1]:.0f}; {w:.1f}")
print("   the second move on seeds adds", ["%.2f" % (128 * 49 / 8e3 * (f + 1) / M) for M, f in ((17, 8), (25, 12), (25, 8))], "kB among 17, 25 and 25 with 8 corrupt; the set-up of seeds sends",
      ["%.1f" % (comb(M, f) * (M - f - 2) * 32 / M / 1e6) for M, f in ((17, 8), (25, 12), (25, 8))], "MB")
print("   a holder stores %.1f kB of points" % ((2816 * 23 + 1280 * 85 + 128 * 310) / 8e3))

print("3. Bits lost at advantages of 2^-128 and 2^-192, with the printed constants, 2^65 tests and the order 1,024")
base = 1280 * log(1 + 8 / 2 ** 26) + 2 * log(P / (329 * 2 ** 40))
move = log(1 + 9125 / 2 ** 26) + 127 * log(1 + 6390 / 2 ** 26)


def lost(a, norm, kappa):
    worst = 0
    for k in (320, 384, 480):
        p, eps = exp(-9.05 * 843 / (3 * k * q / 2 ** 17) + 2.0 ** -17), 2 ** -41.5 + 2 ** norm + 2 * 2 ** -68.7 + 2.0 ** -100
        worst = max(worst, 1.01 * (2 * 1024 * 2 ** -81.5 + 2 ** -68.7 + 1024 * eps ** 2 * (1 + p / (2 * (1 - p)))))
    return (2.0 ** 65 * worst + kappa + 2.0 ** -17) / log(2) + a / 1024


for name, norm, kappa, caps in (("main form, keys on seeds", -69.5, base, (0.32, 0.38)), ("sections 1 to 3", -67.4, base, (0.32, 0.38)), ("ring, keys on seeds", -67.4, base + move, (0.34, 0.40)), ("ring, dealer or dealt values", -67.4, 0, (0.31, 0.38))):
    check(f"{name}: factor {exp(kappa):.4f}; {lost(128, norm, kappa):.3f}, {lost(192, norm, kappa):.3f}", lost(128, norm, kappa) < caps[0] and lost(192, norm, kappa) < caps[1])

print("4. Terms of Theorem 5, in bits, at 2^67 attempts, as many kits, 2^62 batches, 2^80 tested MACs and 2^128 calls among 31 holders, at 260 bits")
call = 14 * (4 * 2.0 ** -260 + float(q) ** -11)
terms = {"calls of the engine's oracle": 128 + log2(call), "with keys on seeds": 128 + log2(call + 14 * (2.0 ** -260 + float(q) ** -11 + float(P) ** -6)), "weights of Check": 128 + log2(2.0 ** -260 + float(q) ** -11), "fresh notes, and keys of 32 bytes, each": 129 - 256,
         "links": 62 + log2(float(q) ** -9 + (q + 1) * 2.0 ** (43 - 260)), "tests of echoes and lists": 62 + log2(5 * 31) - 256, "MACs": 80 - 256, "private seeds": 128 + 68 + log2(31) - 384,
         "digests": 256 - 510, "far end, for each key, before kappa and the factor of the noise": 68 - 167}
print("   " + "; ".join(f"{k} {v:.1f}" for k, v in terms.items()))
sys.exit(1 if bad else 0)
