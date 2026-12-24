#!/usr/bin/env python3
# Sessions as the rules of Section 4 make them: lists from a base on the grid, split ranges, a roster read in the clear,
# and the guessing term of Theorem 3. Constants and counts are those of costs.py.
import os, sys
from math import ceil, log2

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "wallets", "file-keeping-wallet"))
from channel_wallet_reads import G, history, lists, rd, tables
from lookup_cost import EP, HEADERS, Y

RATE, CACHE, VALUE, PATH = 10, 81e3, 32, 2e3
LANE, PAGE, SERVED, ROWS, OWN_ROWS, GRID, PAY = 112, 8, 4, 4095, 16383, 98, 2
YEAR = round(Y)
T = {l.split(":")[0]: float(l.split()[-7][:-1]) for l in open(os.path.join(HERE, "times.out")) if "inner" in l}
D, J = T["Derive, 824 values"], T["Join"]
mb = lambda x: "%.2f MB" % (x / 1e6)


def parts(k):
    "rule 4: a range longer than 2G goes to two services, here in equal parts"
    return [k] if k <= 2 * GRID else [k // 2, k - k // 2]


def wallet(n, k):
    "(Derive steps, Join steps) for n lists of k values, with the parts bound in turn"
    pages = ceil(n / PAGE)
    return sum(pages * ceil(p / LANE) for p in parts(k)), pages * len(parts(k))


def service(n, k):
    "(Serve steps, Join steps) over both services"
    s = [ceil(n / SERVED) * ceil(SERVED * p / ROWS) for p in parts(k)]
    return sum(s), sum(s) - len(s)


def session(n, k):
    return n * k * VALUE + len(parts(k)) * CACHE


print("== 8 notes over ten years, split in two and bound in turn")
k = round(10 * Y)
(d, j), (s, sj) = wallet(8, k), service(8, k)
print("wallet %d Derive + %d Join, %.1f s; services %d Serve + %d Join" % (d, j, d * D + j * J, s, sj))

print("== a year offline, 16 lists, base on the grid of %d: %d to %d values" % (GRID, YEAR, YEAR + GRID - 1))
n, runs = 16, {}
for k in range(YEAR, YEAR + GRID):
    runs.setdefault(wallet(n, k), []).append(k)
for (d, j), ks in runs.items():
    own = 2 * ceil(n / PAGE) * ceil(PAGE * ks[-1] / OWN_ROWS)
    print(
        "%d to %d values: wallet %d Derive + %d Join, %.1f s; local sync %d steps; session %s to %s; steps with the payment %d to the first, %d for all notes"
        % (
            ks[0],
            ks[-1],
            d,
            j,
            d * D + j * J,
            own,
            mb(session(n, ks[0])),
            mb(session(n, ks[-1])),
            sum(wallet(PAGE, ks[-1])) + 2 + PAY,
            d + j + 2 + PAY,
        )
    )

print("== the same roster with its paths read in the clear")
one, clear, ses = history(RATE, n), n * YEAR * (VALUE + PATH), session(n, YEAR)
other = Y * (HEADERS + lists(RATE)) / EP + sum(Y * rd(k, t, G[k], 1)[0] for k, t in tables(RATE, 1, 30, 12, 1).items())
print(
    "roster in the clear %s, session %s; with the last 1 or 2 epochs read privately %s to %s, against %s to %s"
    % tuple(map(mb, (clear, ses, clear + one, clear + 2 * one, ses + one, ses + 2 * one)))
)
print(
    "the service saves %s of %.2f GB: %.2f%%"
    % (mb(clear - ses), (other + clear + one) / 1e9, 100 * (clear - ses) / (other + clear + one))
)

print("== guesses and coincidences, (n + V)(Q + V) / 2^256, with a key for each list and three for the host")
keys, V, Q = n + 3, n * YEAR, 2**128
print("16 lists over a year, Q = 2^128: 2^%.1f" % (log2((keys + V) * (Q + V)) - 256))
