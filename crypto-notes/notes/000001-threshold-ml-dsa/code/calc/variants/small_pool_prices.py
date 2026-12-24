#!/usr/bin/env python3
"""The prices of proofs/glaze-small-pool.md, on the model of glaze_joined_prices.py.
Run: python3 small_pool_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

Three layouts of the pool: by kinds (that of the joined form), squares, and squares with crosses.
Bytes are those of one party, sent; received in the mean. Controls: the count returns the printed prices of the joined form and four measured pools
of Glaze itself, and a count that drops the squares' pairs misses.
Glaze's pools hold its links and their check, and their bytes are read from code/glaze/engine/runs/pool_sizes.txt.
"""
import _small_pool as sp
from _glaze_joined import *
from glaze_joined_prices import full, mean_block, price

FORMS = ("kinds", "squares", "crossed")
weights = lambda s: (233472, 2048 * (40 + (15 * s).bit_length()), 5.5)


def shape(form, s, coins, n, points):
    if form in ("kinds", "mac"):
        x = layout(coins, n, points, "inside" if form == "kinds" else "mac")
        return x[:4] if x[0] <= CAPS[0] and x[1] <= CAPS[1] else None
    x = sp.best(coins, n, points, weights(s), form == "crossed")
    return x and x[2]


def session(s, x):
    """The engine's session with the toss of the pool, as pool() in _glaze_joined.py counts it."""
    costs.EXPECTED["pool"] = x[:2]
    upload, key, products, first, answer = costs.engine(s, "pool", x[2])
    h = costs.HASHED
    return costs.add(costs.listed(s, 128 + 3 * h["toss"]), upload, costs.echo(s, 64), key, products, costs.summed(x[3]), costs.final_check(s, h, first, answer), costs.listed(s, 96))


def whole(r, form, blocks):
    """A pool of so many blocks, with the nodes of List and the proofs on key blocks."""
    x = shape(form, r.signers, 4 * up(blocks * r.k, 4), r.chain, r.comb)
    return x and costs.add(session(r.signers, x), costs.listed(r.signers, 48 * blocks + KEY_PROOF + 70))


def signing(r):
    """What a signature costs beside its pool, sent and received, and the mean number of blocks that it takes."""
    x = price(r, k=r.k)
    blocks, key = x["attempts"] / r.k, (KEY_PROOF + 70) / x["size"]
    return (1e3 * x["sent"] - x["attempts"] * (x["coins"][0] + key) - 48 * blocks, 1e3 * x["got"] - x["attempts"] * (x["coins"][1] + key * r.signers) - 48 * r.signers * blocks), blocks


def enough(r, m, chance=0.99):
    p = 1 / signing(r)[1]
    return next(b for b in range(m, 10 ** 6) if stats.binom.sf(m - 1, b, p) >= chance)


def pool_rounds(r, form, blocks):
    if form == "kinds":
        return 12 + max(r.chain - 2, 5 if r.comb == 128 else 4)
    return 12 + sp.rounds(r.chain, sp.best(4 * up(blocks * r.k, 4), r.chain, r.comb, weights(r.signers), form == "crossed")[0])


two = lambda x, unit, f: "none" if x is None else (f + "; " + f) % (x[0] / unit, x[1] / unit)
by = {r.no: r for r in ROWS + NARROWER}
later = lambda r, form, blocks: (lambda w, s: w and [a + b * s[1] / blocks for a, b in zip(s[0], w)])(whole(r, form, blocks), signing(r))

if __name__ == "__main__":
    near = lambda x, y, room: all(abs(a / b - 1) <= room for a, b in zip(x, y))
    back = [later(by[no], "kinds", full(by[no], by[no].k) // by[no].k) for no in (203, 221, 213)]
    small = [pool(8, a, 13, 128, "mac") for a in (24, 1356, 10008, 16380)]
    report = [x.split() for x in open(os.path.join(HERE, "..", "..", "glaze", "engine", "runs", "pool_sizes.txt"))]
    sent, most, mean = ([int(x[i]) for x in report if x[1:2] in (["24"], ["1356"], ["10008"], ["16380"])] for i in (4, 6, 7))
    slope = lambda form, s, n, points, a=16384: [(y - x) / a for x, y in zip(session(s, shape(form, s, a, n, points)), session(s, shape(form, s, 2 * a, n, points)))]
    x = shape("squares", 17, 284, 14, 128)
    ok = near(back[0], (150.9e3, 465.8e3), 1e-3) and near(back[1], (84.5e3, 434.6e3), 1e-3) and near(back[2], (2296.8e3, 1385.4e3), 1e-3)
    ok = ok and len(sent) == 4 and near([w[0] for w in small], sent, 0.01) and near([w[1] for w in small], mean, 0.01)
    ok = ok and not near(session(17, (1, 0, *x[2:])), session(17, x), 0.01)
    print("controls: joined %s, %s and %s kB (printed 151; 466, 85; 435 and 2,297; 1,385); built pools of 24, 1,356, 10,008 and 16,380 attempts at 8 of 8: %s MB (measured at the busiest party %s): %s"
          % (*[two(b, 1e3, "%.0f") for b in back], *[", ".join(two(w, 1e6, "%.1f") for w in y) for y in (small, zip(sent, most))], "hold" if ok else "MISSED"))
    print("1. B per attempt without the fixed part, 17 signers: chain, comb | " + " | ".join(FORMS) + " | crossed against kinds, sent and received")
    for n, points in ((9, 128), (12, 128), (14, 128), (16, 64), (22, 64)):
        v = [slope(f, 17, n, points) for f in FORMS]
        print("%d, %d | %s | %+.1f%%, %+.1f%%" % (n, points, " | ".join(two(a, 1, "%.0f") for a in v), 100 * v[2][0] / v[0][0] - 100, 100 * v[2][1] / v[0][1] - 100))
    print("the fixed part at 7, 17 and 25 signers, MB:", ", ".join(two(session(s, (0, 0, 0, 0)), 1e6, "%.2f") for s in (7, 17, 25)), "| one ciphertext and its square at 17:", two([a - b for a, b in zip(session(17, (1, 1, 0, 0)), session(17, (0, 0, 0, 0)))], 1e6, "%.3f"))
    print("2. A first signature (blocks for one signature with chance 0.99; MB with the signature; rounds of the pool): row | blocks, attempts | built layout | " + " | ".join(FORMS) + " | ciphertexts on squares, blocks that they hold, signatures")
    life = []
    for r in ROWS + NARROWER:
        b, s = enough(r, 1), signing(r)
        c = shape("squares", r.signers, 4 * up(b * r.k, 4), r.chain, r.comb)[0]
        hold = c * SLOTS // sum(sp.counts(r.chain, r.comb)[:3]) // 4 * 4 // r.k
        mac = costs.add(costs.add(pool(r.signers, b * r.k, r.chain, 128, "mac"), s[0]), costs.listed(r.signers, 48 * b + KEY_PROOF + 70))
        print("%d %s | %d, %d | %s, %d | %s | %d, %d, %.0f" % (r.no, r.name, b, b * r.k, two(mac, 1e6, "%.2f"), r.chain + 14, " | ".join("%s, %d" % (two(costs.add(whole(r, f, b), s[0]), 1e6, "%.2f"), pool_rounds(r, f, b)) for f in FORMS), c, hold, hold / s[1]))
        life.append((min(64 + log2(hold / s[1] / r.honest[-1]), 72 - log2(s[1] * r.k)), min(64 - log2(r.honest[-1]), 72 - log2(b * r.k))))
    print("log2 of the signatures that 2^64 runs and 2^72 attempts carry on these layouts at the worst row, filled: %.2f; at one signature a pool: %.2f" % tuple(map(min, zip(*life))))
    print("3. Pools by size, filled: row, ciphertexts on squares | attempts, signatures | MB of the pool: " + " | ".join(FORMS) + " | kB per signature: kinds | the best of squares and crossed, its flags and rounds")
    for no in (201, 203, 221, 211, 213):
        r = by[no]
        for c in (1, 2, 4, 8, 16, 32, 64, 128):
            b = c * SLOTS // sum(sp.counts(r.chain, r.comb)[:3]) // 4 * 4 // r.k
            if b and b <= 5500:
                print("%d, %d | %d, %.0f | %s | %s | %s, %s, %d" % (no, c, b * r.k, b / signing(r)[1], " | ".join(two(whole(r, f, b), 1e6, "%.2f") for f in FORMS), two(later(r, "kinds", b), 1e3, "%.0f"),
                      two(later(r, "crossed", b), 1e3, "%.0f"), "".join(map(str, sp.best(4 * up(b * r.k, 4), r.chain, r.comb, weights(r.signers))[0])), pool_rounds(r, "crossed", b)))
    print("4. A set that signs m messages on one pool (blocks for m signatures with chance 0.99), kB per signature: row, m | blocks | kinds | squares | crossed")
    for no in (201, 203, 221, 211):
        r = by[no]
        for m in (1, 3, 10, 30, 100, 300, 1000):
            b, s = enough(r, m), signing(r)
            print("%d, %d | %d | %s" % (no, m, b, " | ".join(two(w and [a + x / m for a, x in zip(s[0], w)], 1e3, "%.0f") for w in (whole(r, f, b) for f in FORMS))))
    print("5. Full pools, the size of the joined form's table: row | attempts | kB per signature: kinds | squares | crossed | rounds of the pool: kinds, crossed | ciphertexts, pairs crossed | signatures")
    for r in ROWS + NARROWER:
        b = full(r, r.k) // r.k
        print("%d %s | %d | %s | %d, %d | %s | %.0f" % (r.no, r.name, b * r.k, " | ".join(two(later(r, f, b), 1e3, "%.1f") for f in ("kinds", "squares", "crossed")), pool_rounds(r, "kinds", b),
              pool_rounds(r, "crossed", b) if whole(r, "crossed", b) else 0, shape("crossed", r.signers, 4 * up(b * r.k, 4), r.chain, r.comb)[:2] if whole(r, "crossed", b) else "none", b / signing(r)[1]))
    print("6. Sizes from 64 to 49,152 coins in steps of 64, bytes sent: row | squares are under kinds up to | sizes where crossed is over kinds, worst excess")
    for no in (201, 203, 221, 211, 212, 213, 214):
        r = by[no]
        f = lambda form, a: (lambda x: session(r.signers, x)[0] if x else math.inf)(shape(form, r.signers, a, r.chain, r.comb))
        v = [(a, *[f(form, a) for form in FORMS]) for a in range(64, 49153, 64)]
        v = [y for y in v if y[1] < math.inf]
        over = lambda i, j: "%d of %d, %.1f%%" % (sum(y[j] < y[i] < math.inf for y in v), len(v), max([100 * y[i] / y[j] - 100 for y in v if y[j] < y[i] < math.inf] + [0]))
        print("%d | %d | %s" % (no, next((y[0] for y in v if y[2] > y[1]), 0) - 64, over(3, 1)))
    print("7. The first signature with the tree, on its cheapest layout: row | more squares a coin | flags | ciphertexts, without and with | kB more than on squares, sent; received | rounds of the pool, without and with")
    for r in ROWS + NARROWER:
        coins = 4 * up(enough(r, 1) * r.k, 4)
        (flags, _, x), plain = sp.best(coins, r.chain, r.comb, weights(r.signers), tree=True), shape("squares", r.signers, coins, r.chain, r.comb)
        more = [b - a for a, b in zip(session(r.signers, plain), session(r.signers, x))]
        print("%d | %d | %s | %d, %d | %s | %d, %d" % (r.no, sp.counts(r.chain, r.comb, tree=True)[1] - sp.counts(r.chain, r.comb)[1], "".join(map(str, flags)), plain[0], x[0], two(more, 1e3, "%.1f"),
              12 + sp.rounds(r.chain), 12 + sp.rounds(r.chain, flags, True)))
    print("8. A first signature in the mean, with pools repeated until one signs, at the best number of blocks: row | " + " | ".join(FORMS))
    for no in (203, 213):
        r, s = by[no], signing(by[no])
        mean = lambda f: min(([a + x / (1 - (1 - 1 / s[1]) ** b) for a, x in zip(s[0], whole(r, f, b))], b) for b in range(1, 12))
        print("%d | %s" % (no, " | ".join("%s, %d blocks" % (two(mean(f)[0], 1e6, "%.2f"), mean(f)[1]) for f in FORMS)))
    print("9. Signatures on one pool from which a signature sends under 140 kB (rows 201, 223) and under 1.5 MB (row 211):",
          *[next(m for m in range(1, 200) if signing(by[no])[0][0] + whole(by[no], "crossed", enough(by[no], m))[0] / m < top) for no, top in ((201, 140e3), (223, 140e3), (211, 1.5e6))])
    x = shape("crossed", 17, 2448, 22, 64)
    print("10. Row 213, crossed: %d ciphertexts, %d pairs; the fixed part in the pool of row 203, sent and received: %.3f, %.3f; rank 0 receives %.0f kB over the mean"
          % (*x[:2], *[a / b for a, b in zip(session(17, (0, 0, 0, 0)), whole(by[203], "squares", 5))], (SLOTS - 21 * 92) * 5.5 * 16 / 17 / 1e3))
    print("11. Pools of one block: blocks of a full pool on row 203 and at most %d, %d; log2 of the signatures that 2^64 runs carry at the worst row %.2f"
          % (by[203].blocks, max(full(r, r.k) // r.k for r in by.values()), min(64 - log2(r.honest[-1] * signing(r)[1]) for r in by.values())))
    sys.exit(0 if ok else 1)
