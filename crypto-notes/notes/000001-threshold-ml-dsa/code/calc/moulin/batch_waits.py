"""Signatures that wait for the next batch: in majority Moulin and on lines with one batch at a time, and in unaided Moulin with one spare batch of four.

Run: python3 batch_waits.py   (ten seconds)

Attempts are spent one by one, each signs with the same chance, and void attempts count as misses. Messages leave time to fill the stock of batches
between signatures. There the coordinator retires a batch that has under low attempts left (low = 1: the batch is spent to its end). So the first pass
among the last low attempts ends a batch, and a signature waits if these attempts and all attempts of the spare batches miss. Majority Moulin's
specification retires a batch only as its expiry nears, so low above 1 is a rule that it does not state. Here no batch expires. In the first table
sizes are those of the benchmark rows, and chances those of specs/moulin-majority.md, section 13, and the least of lines_rates.py, rounded down. In the second the
chances are those of the standard key, which rates.py checks for four rounds and three_rounds.py prints for three. A seeded simulation must meet each
figure, and with the retirement one attempt early it must miss.
"""
import random
import re
from pathlib import Path
from statistics import mean, stdev

from _moulin import ATTEMPTS

RUNS, SIGNATURES = 20, 25000
ALONE = [(32, 0.58, 1), (32, 0.58, 2), (8, 0.58, 1), (8, 0.58, 3), (8, 0.58, 4), (4, 0.58, 1),
         (240, 0.572, 1), (238, 0.58, 1), (480, 0.572, 1), (476, 0.58, 1), (1200, 0.572, 1), (1190, 0.58, 1)]
THREE = Path(__file__).with_name("three_rounds.out").read_text().split("\nthree rounds\n")[1].split("\nfour rounds")[0]
RATES = {(4, t): 1 / a for (name, t), a in ATTEMPTS.items() if name in ("small", "large")} | {(3, int(t)): float(p) for t, p in re.findall(r"(\d+) signers.*?: p ([\d.]+);", THREE)}


def waits(size, rate, low, spare=0):
    """The share of signatures that wait, and the attempts prepared beyond 1/rate for each signature, as a share. A signature that waits twice counts once."""
    miss = 1 - rate
    signed = rate * (size - low) + 1 - miss**low      # signatures of one batch
    return miss**(low + spare * size) * (1 - miss**size) / signed, size * rate / signed - 1


def played(size, rate, low, spare, rng):
    """The same two figures in one run, which begins and ends at a new batch and a full stock."""
    left, done, waited, batches = size, 0, 0, 0
    while done < SIGNATURES or left < size:
        late, stock = False, spare
        while True:
            if left == 0:
                left, batches, late, stock = size, batches + 1, late or stock == 0, max(stock - 1, 0)
            left -= 1
            if rng.random() < rate:
                break
        done, waited = done + 1, waited + late
        if left < low:
            left, batches = size, batches + 1
    return waited / done, batches * size * rate / done - 1


def meets(size, rate, low, spare=0, early=0):
    """True if both figures lie within four standard errors of runs that retire a batch under low + early attempts."""
    rng = random.Random(f"{size} {rate} {low + early} {spare}")
    runs = [played(size, rate, low + early, spare, rng) for _ in range(RUNS)]
    return all(abs(mean(x) - y) <= 4 * stdev(x) / RUNS**0.5 for x, y in zip(zip(*runs), waits(size, rate, low, spare)))


def check(words, ok):
    print("ok  " if ok else "FAIL", words)


print("one batch at a time. Batch, chance to sign, retired under: signatures that wait; attempts prepared beyond need")
for cell in ALONE:
    print("%4d, %.3f, %d: %.2f%%; %.1f%%" % (*cell, *(100 * abs(x) for x in waits(*cell))))
print("one spare batch of four, each batch spent to its end. Rounds, signers, chance to sign: signatures that wait")
spared = {key: waits(4, p, 1, 1)[0] for key, p in RATES.items()}
for key, x in spared.items():
    print("%d, %3d, %.3f: %.2f%%" % (*key, RATES[key], 100 * x))
least = lambda size: next(low for low in range(1, size) if waits(size, 0.58, low)[0] < 0.01)
cells = ALONE + [(4, p, 1, 1) for p in RATES.values()]
check("under 1%% of signatures wait from low = %d at batches of 32, and from low = %d at batches of 8" % (least(32), least(8)), (least(32), least(8)) == (2, 4))
check("under 0.2% wait on packed batches of two blocks or more", all(waits(*c)[0] < 0.002 for c in ALONE if c[0] > 240))
check("with a spare batch of four under 1% wait at the listed sizes up to 32 signers, and more from 40 on", all((x < 0.01) == (t <= 32) for (_, t), x in spared.items()))
check("the simulation meets both figures in each row", all(meets(*c) for c in cells))
check("control: with the retirement one attempt early it misses each row", not any(meets(*c, early=1) for c in cells))
