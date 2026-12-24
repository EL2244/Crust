"""The expected cost of a signature of code/all-live.

Run: python3 sessions.py

Inputs: the rows and tables of the crate, and for each row the number of 4,000 attempts whose summed response fits the
format, which the test the_share_of_sums_that_fit_the_format holds in vectors/fit.txt. The script prints the attempts for one that
signs, the chance that a session fails, and the bytes that a party sends and receives and the rounds after the message,
for one signature. Rounds and bytes after the message take it that spare commitments wait for the repeats of failed
sessions, so they count no Commit. Bytes leave out the heads of messages. Then it varies K at 5 of 9. Last it gives the
least stock of spare commitments under which the Commits of waits add under 2% to the bytes after the message.
"""
from math import erfc, sqrt

from _rows import rows

FIT = [r["fit"] for r in rows()]


def rate(r):
    edges = [0.0] + [erfc((10 - j / r["cells"]) / sqrt(2)) / 2 for j in range(20 * r["cells"] + 1)] + [1.0]
    return sum(v / 2**63 * (edges[j + 1] - edges[j]) for j, v in enumerate(r["table"]))


def session(r, fit, K, p=None):
    f = (p or rate(r))**r["n"]
    none, one = (1 - f)**K, K * f * (1 - f)**(K - 1)
    two = 1 - none - one
    signs, padded = one * fit + two * (1 - (1 - fit)**2), 192 * r["bits"] * K
    return f, none, one, two, signs, padded, 64 + padded + 48 + (K + 7) // 8 + 3680 * (one + 2 * two)


def stock(r, fit):
    """The least size, and the share that waits add at this size. A message waits once for each failed session past the stock."""
    *_, signs, padded, sent = session(r, fit, r["K"])
    share = lambda size: (1 - signs)**size * (64 + padded) / (sent - 64 - padded)
    size = next(k for k in range(1, 99) if share(k) < 0.02)
    return "%d (%.2f%%)" % (size, 100 * share(size))


def numbers(r, fit, K, p=None):
    """Attempts, the chance that a session fails, bytes sent, sent after the message and received, and rounds. p is the pass rate of one test."""
    f, none, one, two, signs, padded, sent = session(r, fit, K, p)
    received = 112 * r["n"] + padded + 2 * (one + 2 * two)
    return 1 / (f * fit), 1 - signs, sent / signs, (sent - 64 - padded) / signs, received / signs, (3 - none) / signs


def cost(r, fit, K):
    tries, fails, sent, after, received, rounds = numbers(r, fit, K)
    return "K %d: %.1f attempts, a session fails with chance %.2f, sent %.0f kB (%.1f after the message), received %.0f kB, %.2f rounds" % (
        K, tries, fails, sent / 1e3, after / 1e3, received / 1e3, rounds)


for r, good in zip(rows(), FIT):
    print("%s %d of %d, %s" % (r["kind"], r["t"], r["n"], cost(r, good / 4000, r["K"])))
for K in (4, 18):
    print("narrow 5 of 9, " + cost(rows()[0], FIT[0] / 4000, K))
print("least stock, in the order of the rows:", ", ".join(stock(r, good / 4000) for r, good in zip(rows(), FIT)))
