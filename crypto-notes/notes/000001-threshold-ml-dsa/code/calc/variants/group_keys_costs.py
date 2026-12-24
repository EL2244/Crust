"""Bytes and attempts of Glaze on a key on small groups (proofs/glaze-group-keys.md).

Run: python3 group_keys_costs.py   (about four minutes)
1. The formula of _block_keys_model.py at printed rows on replicated pieces and on two blocks, which it must return within 1.2%. 2. The rows of Table 4.
3. The quick fit of rows, which must return four of these within 4%, and then prices what has no checked row: no shared seed, groups of six, a key for
1,000 listed sets, and ML-DSA-65. 4. More signers. 5. A tail bound in place of the check. Control: with the variance of the next smaller group the fit misses each of the four.
Rounds count from the message on, two for a block and two for a call. They hold with spare commitments ready, so the Commit of a repeated block adds none.
"""
from math import comb

from scipy.stats import gamma

import _block_keys_model as blocks
from _group_keys import KEYS, Key
from _group_keys_rows import *

F65, F87, WIDE, NARROW = gr.F65, gr.F87, gr.WIDE, gr.NARROW
show = lambda line: "%.0f; %.0f kB, %.1f attempts" % price(line)[:3]
near = lambda line, printed, gap: all(abs(x / y - 1) < gap for x, y in zip(price(line), printed))
rounds = lambda line: (lambda a, p, k: 2 / p + 2 / (p * (1 - (1 - 1 / (a * p)) ** k)))(*price(line)[2:])


def plainer(line):
    """kB sent with masks modulo q, and kB received with cells that travel both ways and the proofs of all other signers."""
    r, (_, received, attempts, passes, block), cells = line.row, price(line), 32 * line.row.fmt.k * line.row.bits / 1e3
    prepared = block / (passes * (1 - (1 - 1 / (attempts * passes)) ** block))
    return price(line._replace(short=False))[0], received + prepared * (cells + 0.006 * r.signers - 0.06) + ((r.signers - r.t) * PROOF - r.signers * (cells + 0.71)) / passes


ok = True
print("1. Printed rows | the formula | printed; received with cells both ways")
for line, printed, both in ((Line(gr.Row(F87, NARROW, 13, 19, 13, 105000, 23000, 715, 2468, 13, 11), 45000, True), (146, 755, 12.4), 763),
                            (Line(gr.Row(F87, NARROW, 17, 25, 17, 110000, 24500, 806, 3175, 15, 11), 45000, True), (251, 1070, 26), 1125),
                            (Line(gr.Row(F87, NARROW, 17, 25, 25, 100000, 21500, 452, 2212, 13, 11), 45000, True), (124, 1005, 9.5), 1405),
                            (Line(gr.Row(F65, WIDE, 13, 19, 13, 130000, 28000, 1327, 4518, 19, 11), 50000, True), (803, 1177, 113), 1516),
                            (blocks.ROWS[5], (703, 1335, 85), 1648), (blocks.ROWS[1], (1573, 1860, 195), 2661), (blocks.ROWS[4], (248, 818, 26), 883)):
    ok = ok and near(line, printed, 0.012) and abs(plainer(line)[1] / both - 1) < 0.005
    print("  %s | %s; %.0f | %s; %d" % (line.row.name, show(line), plainer(line)[1], printed, both))
print("2. Row | h | price | rounds, with spare commitments ready | as the theorem has it: sent; received | signatures from a pool of 16,380 attempts")
for no, (line, h, _) in enumerate(ROWS, start=1):
    _, _, attempts, passes, block = price(line)
    prepared = block / (passes * (1 - (1 - 1 / (attempts * passes)) ** block))
    print("  %d, %s, %s | %d | %s | %.1f | %.0f; %.0f | %.0f" % (no, line.row.name, "centred" if line.dev0 else "plain", h, show(line), rounds(line), *plainer(line), 16380 / prepared))
print("3. The quick fit, centred")
fitted = lambda fmt, key, t, n, h, sets=0, centred=True: cheapest(fmt, key, t, n, t, (KEYS.get((t, n, h)) or Key(t, n, h)).variance(t), t * (sets or comb(n, t)), centred, True)
for no in (5, 6, 7, 8):
    line, h, _ = ROWS[no - 1]
    here, other = fitted(F87, NARROW, 17, 25, h), fitted(F87, NARROW, 17, 25, h - 1)
    ok = ok and near(here, price(line)[:2], 0.04) and not near(other, price(line)[:2], 0.04)
    print("  row %d: %s; control, h = %d: %s; for 1,000 listed sets: %s" % (no, show(here), h - 1, show(other), show(fitted(F87, NARROW, 17, 25, h, 1000))))
for fmt, key, t, n, h, sets, centred in ((F87, NARROW, 17, 25, 6, 0, True), (F87, NARROW, 17, 25, 9, 0, True), (F87, NARROW, 17, 25, 5, 0, False), (F87, NARROW, 13, 19, 1, 0, True),
                                         (F87, NARROW, 13, 19, 3, 0, False), (F87, NARROW, 23, 34, 2, 1000, True), (F87, NARROW, 23, 34, 3, 1000, True),
                                         (F87, NARROW, 23, 34, 6, 1000, True), (F65, WIDE, 7, 10, 2, 0, True), (F65, WIDE, 7, 10, 3, 0, True), (F65, WIDE, 13, 19, 2, 0, True),
                                         (F65, WIDE, 13, 19, 3, 0, True), (F65, WIDE, 17, 25, 3, 0, True), (F65, WIDE, 17, 25, 5, 0, True)):
    line = fitted(fmt, key, t, n, h, sets, centred)
    print("  %s, %s, h = %d%s: %s, B %.3f" % (line.row.name, "centred" if centred else "plain", h, ", 1,000 sets" if sets else "", show(line), line.row.b / 1e4))
print("  replicated pieces, 1,000 sets: %s" % show(cheapest(F87, NARROW, 17, 25, 17, 2.40, 17000, True, True)))
print("4. More signers on the same keys, all sets of the size, by the fit")
for t, n, s in ((17, 25, 21), (23, 34, 29)):
    keys = [KEYS.get((t, n, h)) or Key(t, n, h) for h in (2, 3, 4)]
    print("  %d of %d, %d sign: %s; a list that bears %d absent parties has at least %d sets of %d" % (t, n, s, " | ".join("h = %d, variance %.2f: %s" % (
        k.h, k.variance(s), show(cheapest(F87, NARROW, t, n, s, k.variance(s), s * comb(n, s), True, True))) for k in keys), 5, -(-comb(n, 5) // comb(n - t, 5)), t))


def tail(chance, dx=0.004, step=0.05):
    """The level that mean plus ratio times deviation over 128 roots passes with this chance, by the convolution of small_keys_tail.py on the centred shape."""
    shape, load = SHAPES["87", True]
    edges, mass, ratio, best = np.arange(4001) * dx, None, F87.spread / F87.tau, 9
    for s, l in zip(shape, load):
        low, high = gamma.cdf(edges, s, scale=l / s), gamma.sf(edges, s, scale=l / s)
        part = np.where(low[1:] < 0.5, np.diff(low), -np.diff(high))
        mass = part if mass is None else np.convolve(mass, part)[:4000]
    g, n = (np.arange(4000) + len(shape) / 2) * dx, int(512 / step)
    for a in (0.5, 0.65, 0.8, 1.0):
        d = np.zeros(n + 1)
        np.add.at(d, np.minimum(np.ceil((g + ratio * (g - 1) ** 2 / (2 * a)) / step - 0.5).astype(int), n), mass)
        for _ in range(7):
            c = np.convolve(d, d)
            d = np.r_[c[:n], c[n:].sum()]
        best = min(best, ratio * a / 2 + np.argmax(np.cumsum(d[::-1])[::-1] < chance) * step / 128)
    return best


split = caps(*SHAPES["87", True], F87.spread / F87.tau, 14)
level = lambda count: np.interp(-np.log10(0.02 / count), range(1, 15), split)
ok = ok and abs(tail(1e-9) / split[8] - 1) < 0.02 < tail(1e-12) / split[8] - 1
print("5. A tail bound at 2^-93 over all rests in place of the check, with 2%% for roundings. Check: the level at 1e-9 is %.3f, by splitting %.3f; control, at 1e-12: %.3f"
      % (tail(1e-9), split[8], tail(1e-12)))
for t, n, hs in ((13, 19, (2, 3, 4)), (17, 25, (3, 4, 5)), (23, 34, (4, 5))):
    count = t * comb(n, t)
    wider = 1.02 * tail(2.0 ** -93 / count) / level(1e6)
    print("  %d of %d: B over that of the check %.2f | %s" % (t, n, sqrt(wider * level(1e6) / level(count)),
          " | ".join("h = %d: %s" % (h, show(cheapest(F87, NARROW, t, n, t, wider * KEYS[t, n, h].variance(t), 1e6, True, True))) for h in hs)))
print("all checks and controls hold" if ok else "FAILED")
