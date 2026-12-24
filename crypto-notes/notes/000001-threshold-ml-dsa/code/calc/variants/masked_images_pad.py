"""The bits that the all-live signer with masked commitments loses with a pad of three draws and of four (proofs/masked-images.md, rule 4).

Run: python3 masked_images_pad.py   (about half a minute on four cores)

The loss is that of Games 3, 6 and 9 of proofs/all-live.md at 2^64 sessions and an advantage of 2^-128, with Lambda = 2 Q_s Xi(g) + g Q_s K f for g honest
signers, at the best order for each g. Under masks an accept bit costs f'_F, which is f_F at y = 2.1 g D_1 + 2^-108 (Lemma 3 of proofs/local-cores.md).
With no masks it costs f_F at y = D_0 + 3 * 2^-110. The lemmas put the score within 2^-44 for three draws and the tables are judged at 2^-57 for four.
The rounding of three draws moves the score by 2^-44.5 at most, and the last column takes this value. Tables are those of _local_tables.txt, gamma and K
come from the model of _ramp.py, and Xi is the bound of all-live/tables.py, in double precision.
"""
import sys
from math import ceil, exp, log, log2
from multiprocessing import Pool
from pathlib import Path

from _local_tables import TABLES
from _ramp import price, within

LIVE = Path(__file__).resolve().parents[1] / "all-live"
sys.path.insert(0, str(LIVE))
exec((LIVE / "tables.py").read_text().split("for row in rows():")[0])      # Rule, xi and EPS

N, SESSIONS, ORDERS = 25, 2.0 ** 64, [2.0 ** (k / 8) for k in range(16, 69)]
THREE, FOUR = 2 ** 31 + 2 ** 59 + 2 ** 87, 2 ** 31 + 2 ** 59 + 2 ** 87 + 2 ** 115
SCORES = {"four draws": 2.0 ** -57, "three draws": 2.0 ** -44, "three draws, exact": 0.5 / THREE ** 0.5}
ROWS = {"12 corrupt": ("all-live, masked", 13), "16 corrupt": ("ramp, masked", 9), "12 corrupt, no masks": ("all-live", 13)}
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def model(row):
    """The row of masked_images.py: attempts, B, bits, fit and gamma. At 16 corrupt its B lies just under that of the table."""
    name, h = ROWS[row]
    t = TABLES[name]
    r = price(N, N, 1 / h, t["slope"], share=1 if "no masks" in row else h, table=t["B"] if h == 13 else None)
    assert r[1] <= t["B"]
    return r


def rule(row, score):
    t = TABLES[ROWS[row][0]]
    return Rule(t["B"], 10, [v / 2.0 ** 63 for v in t["table"]], score)


def released(job):
    row, score, gamma, g = job
    return xi(rule(row, score), g, gamma, ORDERS)[0]


def lost(R, x, g, K, masked):
    """The least loss in bits over the orders, and this order."""
    odds = R.p / (1 - R.p)
    y = 2.1 * g * R.D0 * max(1, odds) + 2.0 ** -108 if masked else R.D0 + 3 * EPS
    assert g * R.D0 * max(1, odds) <= 0.01
    bit = lambda a: a * a * exp(a * y * max(1, odds)) * y * y * odds / 2
    rest = log2(1.03) + 0.08 / log(2) + 128 / 2 ** 14
    return min((128 / a + (2 * SESSIONS * 2.0 ** min(v, 900) + g * SESSIONS * K * bit(a)) / a / log(2) + rest, a) for a, v in zip(ORDERS, x))


if __name__ == "__main__":
    check("rounding moves the score by 2^%.2f with three draws and 2^%.2f with four" % (-1 - log2(THREE) / 2, -1 - log2(FOUR) / 2), 0.5 / THREE ** 0.5 < 2.0 ** -44 and 0.5 / FOUR ** 0.5 < 2.0 ** -57)
    rows = {row: model(row) for row in ROWS}
    gamma = {row: ceil(1000 * r[4]) / 1000 for row, r in rows.items()}
    jobs = [(row, s, gamma[row], g) for row in ROWS for s in SCORES.values() for g in range(ROWS[row][1], N + 1)]
    with Pool(4) as pool:
        found = dict(zip(jobs, pool.map(released, jobs, 1)))
    ends = {}
    print("25 sign | K | for each pad: bits lost (order) at the least count of honest signers; with all 25 honest; the largest over all counts")
    for row, r in rows.items():
        h, masked = ROWS[row][1], "no masks" not in row
        print("%s: B %.4f, gamma %.3f, %.0f attempts, log2 D_0 %s" % (row, r[1], gamma[row], r[0], "; ".join("%.1f" % log2(rule(row, s).D0) for s in SCORES.values())))
        for what, K in (("the mean count of attempts", round(r[0])), ("4.7 rounds", within(r, 4.7, 64 * masked)[2]), ("9.7 rounds", within(r, 9.7, 64 * masked)[2])):
            cells = []
            for pad, s in SCORES.items():
                R = rule(row, s)
                x = [lost(R, found[row, s, gamma[row], g], g, K, masked) for g in range(h, N + 1)]
                ends[row, what, pad] = min(x)[0], max(x)[0]
                cells.append("%s %.2f (%.0f); %.2f (%.0f); %.2f" % (pad, *x[0], *x[-1], max(x)[0]))
            print("   %s | %d | %s" % (what, K, " | ".join(cells)))
    span = lambda pad, rows, what=None: [f(e[i] for k, e in ends.items() if k[0] in rows and k[2] == pad and what in (None, k[1])) for i, f in enumerate((min, max))]
    both = ("12 corrupt", "16 corrupt")
    check("with masks and four draws the loss is at most %.2f bits at 12 corrupt and %.2f at 16, under 1.3" % tuple(span("four draws", (r,))[1] for r in both), span("four draws", both)[1] < 1.3)
    check("with masks and three draws each count and size loses over 1.3 bits, and at the mean count of attempts up to %.1f and %.1f, or %.1f and %.1f at the exact error"
          % tuple(span(pad, (r,), "the mean count of attempts")[1] for pad in ("three draws", "three draws, exact") for r in both), span("three draws, exact", both)[0] > 1.3)
    check("control: with no masks three draws lose at most %.2f bits" % span("three draws", ("12 corrupt, no masks",))[1], span("three draws", ("12 corrupt, no masks",))[1] < 1.3)
    sys.exit(1 if bad else 0)
