"""The constants that Pingo's proof reads of a row, and the loss of the reduction, on the 16 rows of Table 1 of proofs/pingo-helpers-ahead.md (section 4 there) and on a ramp for 7 of 19.

Run: python3 helpers_ahead_terms.py   (about two minutes on two cores)

The rows come from helpers_ahead_costs.out, with their levels and chains. The masses of scores are summed on the integers (_shared_lack.py). Masks, samplers
and the loss are priced as in helped_terms.py, with the exact divergence of Rime's sampler at the two variances of each row. The loss sets all statistical terms
to zero, and takes Lambda_K of Lemma K on all rows and its eta_K on ramp keys. No term reads the folding coin or its powers, so the figures serve both forms.
Controls: a level 0.04 lower breaks the bound on Z on each row; a ratio of widths, an omega and a chain past their bounds and a spoiled sampler are seen;
masks a sixteenth as wide lose over two bits.
"""
import re

from helped_terms import *

LINE = r"^(ramp|stock|triangle) (\d+) of (\d+) \| \S+ \| (\d+); (\d+) \| (\S+) \| (\S+) \| (\d+) \| \S+ \| \S+ \| (\S+) \| (\S+)$"
TABLE = re.findall(LINE, (Path(__file__).absolute().parent / "helpers_ahead_costs.out").read_text(), re.M)
ROWS = [(kind, 2 * int(t) - 1, int(n), int(t) - 1, int(t), int(d1), int(d2), round(float(b) * 1e4), round(float(top) * 100), int(chain), "a", 10) for kind, t, n, d1, d2, b, top, chain, *_ in TABLE]
name = lambda r: f"{r[0]} {r[4]} of {r[2]}"


def window(top, chain):
    """(nats from the window to the last case of the chain, K*, True if no total within 7.3 nats reaches a second copy of the window)."""
    v0, v1 = ceil(top / STEP), ceil((top + 6) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    room = min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP
    return room, word // 256, room > 7.3 and chain * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP


def scores(r):
    """2^72 (Z - 1) at the level and 0.04 below it, log2 of a total beyond 7.3 nats, all extreme scores in nats, and the values of one."""
    f, a, b, top, chain = r[3], r[4], r[7] / 1e4, r[8] / 100, r[9]
    sums = lack.totals(a, f, b, margin_of(r, b))
    z = lambda x: (1 + 1e-5) * QA * max(lack.high(u, x) + lack.low(d, x, chain) for u, d in sums)
    far = max(max(lack.beyond(u, 7.3) + lack.beyond(d, 7.3) for u, d in sums), 2.0**-900)
    reach = floor((margin_of(r, b) + b * b / 2 + (1 + 2.0**-10) * b * lack.ENDS[-1]) / STEP)
    return z(top), z(top - 0.04), log2(far), f * reach * STEP, reach + 2


if __name__ == "__main__":
    jobs = sorted({(v, 1, 0) for r in ROWS for v in widths(r)[0]}, reverse=True) + [(55500, 1, 2**70)]
    with Pool(2) as pool:
        found, price = pool.map(scores, ROWS, 1), dict(zip(jobs, pool.map(divergence, jobs, 1)))
    need(len(ROWS) == 17, "the count of rows")
    print("1. Row | 2^72 (Z - 1) on the integers; the convex estimate of Table 1; 0.04 lower (control) | log2 of a total beyond 7.3 nats; Chernoff's bound of Table 1 | room to the last case; K* | log2 c0 | bits lost")
    lost, falls = {}, []
    for r, line, (z, lower, far, reach, values) in zip(ROWS, TABLE, found):
        (room, last, clear), (c0, pieces), (f, a) = window(r[8] / 100, r[9]), masks(r, "a"), r[3:5]
        lost[r], near = (loss(c0, z, a, f, 1 + 2.0**-13.9 if r[0] == "ramp" else 1, level=x) for x in (192, 114))
        falls.append(lost[r] - near)
        print(f"   {name(r)} | {z:.3f}; {line[-2]}; {lower:.2f} | {far:.0f}; {line[-1]} | {room:.2f}; {last} | {log2(c0):.1f} | {lost[r]:.3f}")
        need(z < float(line[-2]) and z + a * QA * CUT <= 0.28 < lower, f"Z at {name(r)}")
        need(clear and r[9] <= 21 and last < 32 and far <= min(max(float(line[-1]), -900), -228), f"the window at {name(r)}")
        need(0.04 < r[7] / 1e4 <= 0.17 and reach <= 33 and values < 1600 and 2 * pieces * EDGE < 2.0**-9 and pieces < 2**77.6, f"Lemma 11 and kept pieces at {name(r)}")
    spread = lambda x: f"{min(x):.3f} to {max(x):.3f}"
    print(f"   2^72 (Z - 1) runs from {spread([x[0] for x in found])}; the loss from {spread(lost.values())} bit, {spread([x for r, x in lost.items() if r[0] == 'ramp'])} on a ramp"
          f" and {spread([x for r, x in lost.items() if r[0] != 'ramp'])} on stock pieces")
    print(f"   the loss is read at an advantage of 2^-192; at 2^-114, which 2^72 calls of 2^18 gates buy at a price of 204 bits (security/margins.md), it is {spread(falls)} bit lower")
    print(f"   the last case lies {min(window(r[8] / 100, r[9])[0] for r in ROWS):.2f} nats or more from the window; extreme scores sum to {max(x[3] for x in found):.1f} nats at most, and one takes {max(x[4] for x in found):,} values")

    smooth, width = sqrt((log(2 * 2816) + 176 * log(2)) / pi), sqrt(2 * pi / (16.0**-2 + 1200.0**-2))
    rest = 2**-86.8 + 2**-93 + 2**-86.7, 2**-87.8 + 2**-97.9 + 2**-99 + 2**-108.9 + 2**-173.9  # the other rows of Table 4 of proofs/pingo-fixed.md
    print(f"2. Row | ratio of the widths (bound {width / smooth:.3f}) | omega | half the variance of a nonce over the smoothing bound | Sample for a nonce; a whole attempt | its range in deviations; bits of a string")
    seen = []
    for r in ROWS:
        (v1, v2), omega, _ = widths(r)
        sample = 1280 * 2**price[v1, 1, 0][0] + 1536 * 2**price[v2, 1, 0][0] + 2**-118.1
        total, room, wide = rest[0] + (sample + rest[1]) / (1 - 2.0**-12), min(v1 / 64, v2 / 2) / 1183**2, max(price[v, 1, 0][1] for v in (v1, v2))
        used = 2289 + 20 * sum(ladder(v1, 1)) + 24 * sum(ladder(v2, 1))
        seen.append((sqrt(v1 / v2), sqrt(omega), room, log2(sample), log2(total)))
        print(f"   {name(r)} | {sqrt(v1 / v2):.2f} | {sqrt(omega):.3f} | {room:.1f} | 2^{log2(sample):.2f}; 2^{log2(total):.2f} | {wide:.1f}; {used:,}")
        need(sqrt(v1 / v2) < 6.21 < width / smooth and omega > 0.01 and room > 1 and v1 < 2**32.2 and wide < 13 and used <= 5440, f"Lemma F at {name(r)}")
        need(sample <= 2**-81.8 and total <= 2**-81.6, f"the sampler at {name(r)}")
    ratio, omega, room, sample, total = zip(*seen)
    print(f"   at worst: ratio {max(ratio):.2f}, omega {min(omega):.3f}, smoothing {min(room):.1f}, Sample 2^{max(sample):.2f}, a whole attempt 2^{max(total):.2f}")

    (a1, a2), (_, low, _) = widths(ROWS[0][:5] + (125000, 20250) + ROWS[0][7:])[0], widths(ROWS[0][:5] + (125000, 22500) + ROWS[0][7:])
    narrow, chain = loss(256 * masks(ROWS[4], "a")[0], found[4][0], 5, 4, 1), next(n for n in range(ROWS[-1][9], 40) if not window(ROWS[-1][8] / 100, n)[2])
    print(f"3. Controls: among three signers 125,000; 20,250 has the ratio {sqrt(a1 / a2):.2f} and 125,000; 22,500 has omega {sqrt(low):.3f}; at the level of the last row a chain of {chain} wraps;"
          f" a spoiled sampler 2^{price[jobs[-1]][0]:.1f}; masks a sixteenth as wide lose {narrow:.1f} bits")
    need(sqrt(a1 / a2) > width / smooth and low < 0.01 and chain < 30 and price[jobs[-1]][0] > -92.43 and narrow > 2, "the controls")
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    sys.exit(bool(failed))
