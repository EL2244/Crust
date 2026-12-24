"""Lemma 4 of proofs/glaze-committees.md: the divergence of one value of Rime's Sample at the variances of its rows, by
rime/sampler.py, and the two steps of finite order on the first pad value.

Run: python3 committees_samplers.py   (about three minutes on two cores)
The rows are those of committees_costs.out. Each kind of check has a control that must fail it.
"""
import importlib
import re
import sys
from math import ceil, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import mpmath  # noqa: F401 (rime/sampler.py needs it)

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rime"))
S = importlib.import_module("sampler")
ROWS = re.findall(r"^(?:stock|Gaussian), \d+ \| \d+ \| (\d+) \| ([\d.]+) \|", (HERE / "committees_costs.out").read_text(), re.M)
A, PAD = 2**14, 2**31 * (1 + 2**28 + 2**56 + 2**84)  # the order, and the variance of a pad value in units
D2 = sqrt(PAD) * log(2) / 2**65


def line(task):
    S.ORDER = 2**task[1]
    return S.line(task[0], task[2])[0]


def fits(v1, v2):
    """Both variances lie in the range of Sample, and its fair bits fit in a string of five blocks."""
    return max(v1, v2) <= 496 * 4**12 and 2289 + 20 * sum(S.ladder(v1, 1)) + 24 * sum(S.ladder(v2, 1)) <= 5 * 136 * 8


def shift(order, gap):
    """The divergence of two normals of the pad's variance whose centres lie 'gap' apart."""
    return order * gap**2 / (2 * PAD)


def joined(first, second):
    """The weak triangle inequality, from the orders 2A and 2A - 1 to the order A."""
    return (A - 0.5) / (A - 1) * first + second


if __name__ == "__main__":
    nonces = [str(k * int(v) * 10**5) for v in sorted({v for v, _ in ROWS}) for k in (1, 32)]
    tasks = [(str(2**31), 15, 0)] + [(v, 14, 0) for v in [str(2**31)] + nonces + ["13994/256", "571/256"]] + [("13994/256", 14, 2**70)]
    with Pool(2) as pool:
        out = pool.map(line, tasks, 1)
    for (v, order, _), d in zip(tasks[:-1], out):
        print(f"variance {v}, order 2^{order}: divergence 2^{d:.2f}")
    B = max(float(b) for _, b in ROWS)
    weight, slope = B / D2, 2**65 * (2**(1 / 32) - 1) / log(2)
    gap = 2**7 + weight / 2 + slope / 2**64 + 1 / 2
    print(f"{len(ROWS)} rows, B at most {B}: the second pad value has a weight under {ceil(weight)}, the cut of the dither moves a score by under "
          f"{ceil(100 * slope / 2**64) / 100} unit, and the centres lie under {ceil(gap)} units apart")
    pads = joined(4 * 2**-92.4 + 2**-91, 0) + 4 * 2**-93.4 + 2**-91
    each = 2816 * 2**max(out[2:-1]) + 2 * 2**-118.1 + joined(4 * 2**out[0] + 2**-91, shift(2 * A - 1, gap)) + 4 * 2**out[1] + 2**-91
    printed = 2824 * 2**S.BOUND + 2 * 2**-118.1 + 2**-86 + 2**-90
    total = lambda x: (3 * 2**70 + 1) * x + 36 * 2**64 * 640 * 2**-105.1
    print(f"the shift costs 2^{log2(shift(2 * A - 1, gap)):.2f}; Lambda_s is {total(printed):.5f} as printed and {total(each):.5f} on the figures above")
    checks = {"the calls at (32 V, V) and (2^31, 1) fit": all(fits(32 * int(v) * 10**5, int(v) * 10**5) for v, _ in ROWS) and fits(2**31, 1),
              "so do the calls at (32 V, V) for each V/10^5 from 900 to 2599": all(fits(32 * v * 10**5, v * 10**5) for v in range(900, 2600)),
              "a gap of 150 units also holds for B < 0.14 and a dither on any grid ln 2 / 2^g": 2**7 + 0.14 / D2 / 2 + 2 / log(2) + 1 / 2 < 150,
              "each value at the order 2^14 costs at most 2^-92.43": max(out[1:-1]) <= S.BOUND,
              "a value at 2^31 costs at most 2^-93.4 at the order 2^14 and 2^-92.4 at 2^15": out[1] <= -93.4 and out[0] <= -92.4,
              "both pad values cost less than 8 times 2^-92.43, plus 2^-90": pads < 8 * 2**S.BOUND + 2**-90,
              "a gap of 150 units holds, and costs under 2^-86 at the order 2^15": gap < 150 and shift(2 * A, 150) < 2**-86,
              "the printed terms cover the computed ones, and Lambda_s < 0.002": each < printed and total(printed) < 0.002,
              "control: calls at (2^31, 2^31) and (2^33, 1) do not fit": not fits(2**31, 2**31) and not fits(2**33, 1),
              f"control: a spoilt table, 2^{out[-1]:.0f}, exceeds the bound": out[-1] > S.BOUND,
              "control: a gap of 2^8 units costs more than 2^-86 at the order 2^15 - 1": shift(2 * A - 1, 2**8) > 2**-86,
              "control: for centres 0, 1 and 2 the sum at one order fails and the joined bound holds":
                  2 * shift(A, 1) < shift(A, 2) <= joined(shift(2 * A, 1), shift(2 * A - 1, 1))}
    for name, holds in checks.items():
        print("ok  " if holds else "FAIL", name)
    sys.exit(not all(checks.values()))
