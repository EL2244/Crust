"""Two roads at the end of section 5 of proofs/ogive.md: four preparers on four groups of three, and a commitment that opens untested.

Run: python3 ogive_roads.py   (about a minute)
1. A rough count at 3 of 4 in the model of ogive_costs.py. Each group lacks one party and carries its whole piece, so a test adds four
scores. Ahead, each of four parties sends a third of the cells. Three send the part of their own third that they hold, less the parts
that two others lack, and the fourth sends the sum of the three lacking parts, so a coefficient adds two cells. A block takes one more
gate, and a kit one more carry-save layer, at one bit for a product and with the check of a pool among three. After the message
three sign with the messages of section 2, since all three hold the fourth group. Both forms may also take four steps in ln 2 and
hint widths up to 25,000, and both send cells. The form is priced only, and has no proof.
2. The width at which hints fit as often under the first admitted challenge as under Rime's pick among eight (the curve of Rime's fit,
less the loss of committees_filter.py). The first challenge is taken on Steer's own 4,096 offsets, with no move of a coefficient and
given that the filter admits it, and on Frazil's larger tables (the rates of sets_frazil_format.py). All filters are at 1,250.
"""
import re
import sys
from multiprocessing import Pool
from pathlib import Path

exec((Path(__file__).absolute().parent / "ogive_costs.py").read_text().split('print("1. Checks")')[0])
from _sets_frazil import FIT, WIDTHS      # noqa: E402


def schedules(dist, groups, scores=None):
    """(rounds, kB that a signer sends, first stage, later ones, places, kB of them ahead, row) for all rows whose range fits their circle."""
    four, out = groups == 4, []
    top = bound(dist, 0, 4, 20000)[0] if four else bound(dist, 1, 12, 20000)[0]
    cells, block = (0.640, 0.256) if four else (0.960, 0.208)
    for lg, nb in GRIDS + ((2, 6), (2, 5)):
        cm.STEP, (sent, slots) = log(2) / 2**lg, kit_counts(lg, nb, 2)
        kit = pool_bytes(1024, sent + four * (nb - 1), slots + four * (nb - 1)) / 1024
        for hidden, v, B, _, c in list(rows(top, groups, 2))[:25:2]:
            level = ceil(level_for(B, scores or groups) * 1000) / 1000
            lo, hi = ranges(B, level, scores or groups)[:2]
            if hi <= 2**nb - 1 - ceil(-lo / 2**lg) * 2**lg:
                per, p = cells + block / BLOCK, exp(-level)
                out += [(*x, per / (p * c) + x[4] * kit / 1000, (2**lg, 2**nb, hidden, round(v / 1e5), B, level, lo, hi, round(1 / (p * c), 2)))
                        for x in stages(p, c, per, lambda s: (stage_bits(s, nb) / 8 + s * kit) / 1000, 0.064, HALF + 0.064, wide=25)]
    return out


stored = (HERE / "ogive_costs.out").read_text()
cell = lambda pts: [at_rounds(hull([q[:2] for q in pts]), r) for r in THREE]
print("1. kB that a signer sends at", THREE, "rounds: three signers | four groups | ratio")
for dist, name in ((None, "stock"), (GAUSS, "Gaussian")):
    base, mine, free = schedules(dist, 3), schedules(dist, 4), schedules(dist, 4, 3)
    check(f"three signers at N = 4 on {name} pieces, as in ogive_costs.out", re.search(rf"^{name}, 4 \| ([\d.; ]+) \|", stored[stored.index("kB sent at"):], re.M).group(1) == line(base))
    print(f"{name}: {line(base)} | {line(mine)} | " + "; ".join(f"{x / y:.2f}" for x, y in zip(cell(mine), cell(base))))
    q, b = (min((x for x in pts if x[0] <= 3.2), key=lambda x: x[1]) for pts in (mine, base))
    for said, x in (("three signers", b), ("four groups", q)):
        print(f"  {said}, one schedule at 3.2 rounds: " + "steps %d, circle %d, hid %d, V/10^5 %d, B %.4f, level %.3f, range %d to %d, attempts %.2f" % x[6]
              + f"; {x[2]} then {x[3]} places; ahead {x[5]:.1f}, after the message {x[1] - x[5]:.1f}; all parties together {3 * x[1] + (x is q) * x[5]:.1f}")
    print(f"  all parties together, four groups over three signers: {(3 * q[1] + q[5]) / (3 * b[1]):.2f}")
    print(f"  control: at the level of three scores four groups would send {line(free)}")
    check("the fourth score costs a tenth or more at 3.2 rounds", cell(mine)[1] > 1.1 * cell(free)[1])
steer = importlib.import_module("_steer")
steer.FILTER[65] = 1250


def unpicked(hid):
    x = steer.hint_rate(cm.PS, hid, 1000, hid, flips=0)
    return x[x > 0].mean(), x[x > 0].std() / sqrt((x > 0).sum()), (x > 0).sum()


own = range(16500, 19501, 500)
with Pool(4) as pool:
    found = pool.map(unpicked, own, 1)
print("2. The first admitted challenge on Steer's offsets, hid: rate, error, attempts |", "; ".join(f"{h}: {x[0]:.4f}, {x[1]:.4f}, {x[2]}" for h, x in zip(own, found)))
logit, curve = lambda x: np.log(x / (1 - x)), _fit.hint_curve(65)[0]
tables = ((own, [x[0] for x in found]), (WIDTHS[65], FIT[65, 16]), (WIDTHS[65], FIT[65, 64]))
first = lambda rate, table: np.interp(-logit(rate), -logit(np.array(table[1])), table[0])
print("hid | hints fit under the pick among eight | width lost on 4,096; 8,192; 32,768 offsets")
for hid in (19500, 20000, 21000):
    rate = curve(hid) - cm.filter_loss(hid)
    print(f"{hid} | {rate:.3f} | " + "; ".join(f"{round(hid - first(rate, x), -2):.0f}" for x in tables))
check("the rates fall with the width and rise with the table, and a rate lower by 0.002 gives another width",
      all(a[0] > b[0] for a, b in zip(found, found[1:])) and found[3][0] < FIT[65, 16][6] < FIT[65, 64][6] and first(found[3][0] - 0.002, tables[0]) > own[3] + 50)
sys.exit(bool(failed))
