"""The divergence of one value of Rime's Sample at the variances of proofs/ogive-integers.md, by rime/sampler.py.

Run: python3 ogive_samplers.py   (about three minutes on eight cores)
The control moves 2^-34 of mass between two sizes, and must exceed the bound.
"""
import importlib
import sys
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
S = importlib.import_module("sampler")


def line(task):
    S.ORDER = 2**task[1]
    return S.line(str(task[0]), task[2])[0]


if __name__ == "__main__":
    tasks = [(2**31, 14, 0), (2**31, 15, 0)] + [(k * v * 10**5, 14, 0) for k in (32, 1) for v in (1230, 1268, 1296, 1333)] + [(1230 * 10**5, 14, 2**70)]
    with Pool() as pool:
        out = pool.map(line, tasks, 1)
    for (v, order, _), d in zip(tasks[:-1], out):
        print(f"variance {v}, order 2^{order}: divergence 2^{d:.2f}")
    checks = {"each value at the order 2^14 costs at most 2^-92.43": max(out[:1] + out[2:-1]) <= S.BOUND,
              "four values at 2^15, times 1 + 2^-14, and four at 2^14 cost less than eight times 2^-92.43": 4 * 2**out[1] * (1 + 2**-14) + 4 * 2**out[0] < 8 * 2**S.BOUND,
              f"the control, 2^{out[-1]:.0f}, exceeds the bound": out[-1] > S.BOUND}
    for name, holds in checks.items():
        print("ok  " if holds else "FAIL", name)
    sys.exit(not all(checks.values()))
