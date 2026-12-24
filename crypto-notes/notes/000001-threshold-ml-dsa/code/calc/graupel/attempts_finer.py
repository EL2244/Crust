"""Attempts a signature in Graupel, with a smaller error than attempts.py gives.

Run: python3 attempts_finer.py   (about two minutes on four cores)
It serves section 3 of specs/graupel.md, and it
tests the table STOCK of costs.py, which other scripts on Graupel's bytes repeat. The model is that of attempts.py: an accepted response is normal and free of the key, w is
uniform, and t0 and two columns of A are fresh in each draw. Each draw picks the offset as the protocol does. The
chance of at most 55 hints then comes from normal tails and an exact recursion (variants/turns_attempts.py), so one
draw serves all sizes. The sum of the parties' roundings of w counts as normal. The rate of the test, the bound on z
and the loss in the lock are those of attempts.py. Controls: the counts that attempts.py samples with true roundings
agree with these chances, and do not agree with the chances at another width.
"""
import importlib.util
import math
import re
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from _window import Q, accept, noise_terms
from attempts import DITHER2, SCALE, rest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("turns_attempts", HERE.parent / "variants" / "turns_attempts.py")
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)
model.DRAWS, PARTS = 1000, 16
model.width = lambda deviation, bits: deviation  # a cell is named by the deviation of z' and the roundings together
SIGNERS = (2, 3, 7, 17, 67, 128)
SECOND = {"narrow": (32876 * SCALE, DITHER2), "wide": (41095 * SCALE, 1643.3)}  # as in attempts.py
CELLS = [(name, t) for name in SECOND for t in SIGNERS]
WIDTHS = [math.sqrt(SECOND[name][0] ** 2 + t * SECOND[name][1] ** 2 + t * (Q / 2**14) ** 2 / 12) for name, t in CELLS]


def part(number):
    mean, _, error = model.run(14, WIDTHS, [65, number])
    return mean, error


def left_out(t):
    """Losses that rest() does not count: each noisy value is rounded once more, and the noise on z and v must round away."""
    bits = 4 if t <= 8 else 3 if t <= 32 else 2
    tail = lambda edge, variance: math.erfc(edge / math.sqrt(2 * t * variance))
    lock = -(-256 // bits) * t * (tail(2 ** (10 - bits) - 0.5, 4.250945**2 + 1 / 12) - tail(2 ** (10 - bits) - 0.5, 4.250945**2))
    return lock + 1281 * tail(127.5, 2.00172**2 + 1 / 12)


if __name__ == "__main__":
    with Pool(4) as pool:
        parts = pool.map(part, range(PARTS))
    hints = dict(zip(CELLS, np.mean([p[0] for p in parts], axis=0)))
    error = dict(zip(CELLS, np.sqrt(np.sum([p[1] ** 2 for p in parts], axis=0)) / PARTS))
    terms = noise_terms()
    print(f"{model.DRAWS * PARTS:,} draws, the same for all cells; each error is one standard error")
    attempts = {}
    for name, offset, window, second in (("stock key", 7661000000, (5, 25), "narrow"), ("lopsided key", 2844651925, (4, 26), "narrow"),
                                         ("stock key, wider second part", 2844651925, (4, 26), "wide")):
        rate = accept(terms, offset, *window)
        print(f"{name}: the test accepts {rate:.6f}")
        for t in SIGNERS:
            fit, spread = hints[second, t] * rest(t), error[second, t] * rest(t)
            attempts[name, t] = 1 / (rate * fit), spread / (rate * fit**2)
            print(f"  T = {t}: hints fit {hints[second, t]:.4f}; fit {fit:.5f} +- {spread:.5f}; attempts {attempts[name, t][0]:.4f} +- {attempts[name, t][1]:.4f}")
    print("losses left out, as shares of accepted attempts:", ", ".join(f"T = {t}: {left_out(t):.5f}" for t in SIGNERS))

    typed = re.search(r"STOCK = dict\(zip\(\(2, 3, 7, 17, 67, 128\), \(([^)]*)\)", (HERE / "costs.py").read_text())[1].split(",")
    ratio = [float(x) / attempts["stock key", t][0] - 1 for t, x in zip(SIGNERS, typed)]
    print("the table STOCK of costs.py over these attempts, less 1:", ", ".join(f"T = {t}: {x:+.2%}" for t, x in zip(SIGNERS, ratio)))
    assert max(map(abs, ratio)) < 0.002

    counts = [(int(t), int(good), int(of)) for t, good, of in re.findall(r"T = (\d+): hints fit (\d+) of (\d+)", (HERE / "attempts.out").read_text())]
    sampled = [("narrow", *c) for c in counts[:4]] + [("wide", *c) for c in counts[8:]]
    gap = lambda chance, good, of: (good - of * chance) / math.sqrt(of * chance * (1 - chance))
    same = [gap(hints[name, t], good, of) for name, t, good, of in sampled]
    other = [gap(hints["wide" if name == "narrow" else "narrow", t], good, of) for name, t, good, of in sampled]
    print("control: the eight counts of attempts.out, in standard errors from these chances:", ", ".join(f"{x:+.1f}" for x in same))
    print("control: the same from the chances at the other width:", ", ".join(f"{x:+.1f}" for x in other))
    assert max(map(abs, same)) < 3 and min(map(abs, other)) > 3
