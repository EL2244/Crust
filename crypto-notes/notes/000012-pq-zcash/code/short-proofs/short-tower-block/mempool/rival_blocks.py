#!/usr/bin/env python3
"""How often does a rival block send a tower's block prover back to old wallet proofs?

One block prover keeps a candidate block ready while payments arrive. A list of n groups fixes
the format, and with it the number k of batches that the block proof verifies. Whenever the list
changes, the prover keeps as many proved batches as k allows, and proves the other groups afresh.
Unit costs come from costs.txt. Usage: rival_blocks.py [blocks per case] [seed]
"""
import os
import sys
from math import ceil
from multiprocessing import Pool

import numpy as np

SLOTS = 1024                                    # groups in a batch
CAPACITY = [512] + [768 << g for g in range(1, 7)]  # longest list of each format
BLOCK_TIME = 75.0                               # mean seconds between blocks
SIZE_CAP = 2**21 // 348                         # reference payments in 2^21 bytes
OUR_SHARE = 0.2                                 # share of blocks that our prover finds
RELAY = 2.0                                     # mean seconds by which a rival sees a payment later


def read_costs():
    """Core-seconds: per group in a batch, per batch, and the block proof of each format."""
    here = os.path.dirname(os.path.abspath(__file__))
    rows = [line.split() for line in open(os.path.join(here, "costs.txt")) if line[0] != "#"]
    table = {row[0]: [float(x) for x in row[1:]] for row in rows if row}
    return table["group"][0], table["batch"][0], table["top"], table["speedup"][0]


GROUP, BATCH, TOP, SPEEDUP = read_costs()


def fmt(n):
    """The format g of a list of n groups."""
    return next(g for g, cap in enumerate(CAPACITY) if n <= cap)


def member(ids, size):
    """Indicator of a set of payments numbered below size."""
    flags = np.zeros(size, bool)
    flags[ids] = True
    return flags


def plan(listed, pool):
    """Keep batches of the pool, fullest first, while the rest still fits. Returns (kept, rest).

    Payments are numbered in order of arrival, and no batch may be empty."""
    if not pool or not len(listed):
        return [], listed
    k, base = 1 << fmt(len(listed)), min(listed[0], min(b[0] for b in pool))
    uncovered = member(listed - base, max(listed[-1], max(b[-1] for b in pool)) - base + 1)
    pool, kept, left, best = list(pool), [], len(listed), 0
    while pool and left and len(kept) < k:
        gains = [np.count_nonzero(uncovered[b - base]) for b in pool]
        i = int(np.argmax(gains))
        if not gains[i]:
            break
        kept.append(pool.pop(i))
        uncovered[kept[-1] - base] = False
        left -= gains[i]
        if len(kept) + ceil(left / SLOTS) <= k:
            best = len(kept)
    for b in kept[best:]:
        uncovered[b - base] = True
    for b in kept[:best]:
        uncovered[b - base] = False
    return kept[:best], listed[uncovered[listed - base]]


def core_seconds(n, fresh):
    """Cost of a block proof on n groups, of which fresh go into new batches."""
    return GROUP * fresh + BATCH * ceil(fresh / SLOTS) + TOP[fmt(n)]


def joined(pool):
    return np.concatenate(pool) if pool else np.zeros(0, np.int64)


def schedule(groups, clock):
    """Cut groups into batches, proved one after another. Returns [(finish, batch)] and the end."""
    steps = []
    for i in range(0, len(groups), SLOTS):
        part = groups[i:i + SLOTS]
        clock += (GROUP * len(part) + BATCH) / SPEEDUP
        steps.append((clock, part))
    return steps, clock


class Prover:
    """The mempool, the proved batches and the candidate block of one block prover."""

    def __init__(self, cap):
        self.cap = cap
        self.ids = np.zeros(0, np.int64)      # pending payments, oldest first
        self.seen = np.zeros(0)               # when a rival sees each
        self.pool = []                        # proved batches
        self.ready = np.zeros(0, np.int64)    # list of the last finished block proof
        self.job = None                       # (list, kept batches, [(finish, batch)], finish, free again)

    def start(self, now):
        listed = self.ids[:self.cap]
        kept, rest = plan(listed, self.pool)
        steps, clock = schedule(rest, now)
        finish = clock + TOP[fmt(len(listed))] / SPEEDUP
        # payments beyond the size limit are batched ahead, in full batches
        waiting = self.ids[self.cap:]
        waiting = waiting[~np.isin(waiting, joined(self.pool))]
        ahead, free = schedule(waiting[:len(waiting) // SLOTS * SLOTS], finish)
        self.job = (listed, kept, steps + ahead, finish, free)
        return listed, rest

    def advance(self, now):
        """Finish the job if it is due. An interrupted job leaves the batches that it finished."""
        if self.job is None:
            return
        listed, kept, steps, finish, _ = self.job
        done = [part for when, part in steps if when <= now]
        if finish <= now:
            later = [b for b in self.pool if len(listed) and b[-1] > listed[-1] and not any(b is c for c in kept)]
            self.pool, self.ready = kept + done + later, listed
        else:
            self.pool = self.pool + done
        self.job = None

    def remove(self, mined):
        keep = ~np.isin(self.ids, mined, assume_unique=True)
        self.ids, self.seen = self.ids[keep], self.seen[keep]
        self.pool = [live for live in (b[np.isin(b, self.ids, assume_unique=True)] for b in self.pool) if len(live)]
        self.ready = np.zeros(0, np.int64)


def simulate(rate, refresh, missed, cap, blocks, seed):
    """One row per rival block: (batched groups still listed, those proved again, the same if
    unbatched groups wait for the next refresh, core-seconds of the remake, core-seconds from scratch)."""
    rng = np.random.default_rng(seed)
    prover, now, count, rows = Prover(cap), 0.0, 0, []
    rival_lag = core_seconds(min(cap, int(rate * BLOCK_TIME / 2)), int(rate * refresh)) / SPEEDUP

    def arrive(until):
        nonlocal now, count
        n = rng.poisson(rate * (until - now))
        times = np.sort(rng.uniform(now, until, n))
        prover.ids = np.concatenate([prover.ids, np.arange(count, count + n)])
        prover.seen = np.concatenate([prover.seen, times + rng.exponential(RELAY, n)])
        now, count = until, count + n

    started = 0.0
    for _ in range(blocks):
        block = now + rng.exponential(BLOCK_TIME)
        while True:   # refresh the candidate block on a clock, one job at a time
            due = max(started + refresh, prover.job[4] if prover.job else 0.0)
            if due >= block:
                break
            arrive(due)
            prover.advance(now)
            prover.start(now)
            started = now
        arrive(block)
        prover.advance(now)
        if rng.random() < OUR_SHARE:
            prover.remove(prover.ready)
            prover.start(now)
        else:
            age = rng.uniform(0, refresh) + rival_lag
            known = (prover.seen <= now - age) & (rng.random(len(prover.ids)) >= missed)
            taken = prover.ids[known]
            if len(taken) > cap:   # a full block: the rival draws its payments at random
                taken = rng.choice(taken, cap, replace=False)
            prover.remove(taken)
            batched = joined(prover.pool)
            listed, rest = prover.start(now)
            old = listed[np.isin(listed, batched)]
            rows.append((len(old), np.isin(rest, batched).sum(), len(plan(old, prover.pool)[1]),
                         core_seconds(len(listed), len(rest)), core_seconds(len(listed), len(listed))))
        started = now
    return np.array(rows)


def worst_drop():
    """A list one longer than a format allows, spread evenly over the next format's batches."""
    print("One group dropped from a list that just exceeds a format, spread evenly")
    for g in range(1, 7):
        n = CAPACITY[g - 1]
        pool = np.array_split(np.arange(n), 1 << g)
        print(f"  {n + 1:6d} groups in {1 << g:2d} batches: {100 * len(plan(np.arange(n), pool)[1]) / n:.1f}% proved again")


def main():
    blocks = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    worst_drop()
    quick, unit = TOP[3], core_seconds(6144, 6144)
    print(f"\nUnit: 6,144 groups from their wallet proofs, {unit:.1f} core-seconds")
    print(f"Quick case: the block proof alone for that format, {quick / unit:.2f} of the unit")
    print(f"\n{blocks} blocks a case. Shares of rival blocks; remakes as multiples of the quick case")
    print("                             | old proofs needed: all, if any   newcomers | remake              | work")
    print("rate refresh missed    limit |                    are left      wait      | median   99%  worst | saved")
    cases = [(rate, refresh, missed, cap)
             for cap, rates in ((CAPACITY[-1], (10, 30, 100)), (SIZE_CAP, (30, 60, 75)))
             for missed in (0.0, 0.02) for refresh in (5.0, 15.0, 30.0) for rate in rates]
    with Pool() as workers:
        results = workers.starmap(simulate, [(*case, blocks, (seed, i)) for i, case in enumerate(cases)])
    for (rate, refresh, missed, cap), rows in zip(cases, results):
        left, again, waiting, cost, scratch = rows.T
        print(f"{rate:4d} {refresh:5.0f} s {100 * missed:5.0f}% {cap:8d} |"
              f" {100 * (again > 0).mean():17.1f}% {100 * (again[left > 0] > 0).mean():7.1f}%"
              f" {100 * (waiting > 0).mean():12.1f}% | {np.median(cost) / quick:6.1f}"
              f" {np.quantile(cost, .99) / quick:5.1f} {cost.max() / quick:6.1f} |"
              f" {100 * (1 - cost.sum() / scratch.sum()):4.0f}%")


if __name__ == "__main__":
    main()
