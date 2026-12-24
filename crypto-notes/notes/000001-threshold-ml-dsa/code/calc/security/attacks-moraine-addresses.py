"""Moraine's addresses: what a key at a taken address costs, on addresses cut to b bits.

Run: python3 attacks-moraine-addresses.py        (under a minute on four cores)

The address of a key is the first 8 bytes of SHAKE256 on its 1,952 bytes. Here the low b bits stand for the address. A
trial changes the last 16 bytes of a key, so it costs one permutation. All keys are seeded strings, since an address
reads bytes alone, and nothing is signed. Each count is checked against its rule at several sizes.
code/experiments/attacks-moraine searches at the same cost among keys under which their maker signs. It holds two such
keys with one address of 64 bits, and plays an intake that asks for signatures.
"""
import hashlib
from math import log2, pi, sqrt
from multiprocessing import Pool

KEY, RATE = 1952, 136
HEAD = hashlib.shake_256(b"the attacker's key").digest(KEY - 16)
BEGUN = hashlib.shake_256(HEAD[: KEY // RATE * RATE])
REST = HEAD[KEY // RATE * RATE :]


def tail(i, x):
    return i.to_bytes(8, "little") + x.to_bytes(8, "little")


def address(key, b):
    return int.from_bytes(hashlib.shake_256(key).digest(8), "little") % (1 << b)


def trial(i, x, mask):
    """The address of the attacker's key (i, x), from the state before the last block."""
    h = BEGUN.copy()
    h.update(REST + tail(i, x))
    return int.from_bytes(h.digest(8), "little") & mask


def honest(name):
    return hashlib.shake_256(b"honest" + repr(name).encode()).digest(KEY)


def pair(job):
    b, run = job
    seen = {}
    for x in range(1 << b):
        y = seen.setdefault(trial(run, x, (1 << b) - 1), x)
        if y != x:
            assert address(HEAD + tail(run, x), b) == address(HEAD + tail(run, y), b)
            return x + 1


def among(job):
    b, count, run = job
    given = {address(honest((run, j)), b) for j in range(count)}
    x = 0
    while trial(run, x, (1 << b) - 1) not in given:
        x += 1
    assert address(HEAD + tail(run, x), b) in given
    return x + 1


def table(job):
    """Table i of Hellman's method: 2^(b/3) chains of 2^(b/3) keys, kept as end and start."""
    b, i = job
    side, mask, ends = 1 << b // 3, (1 << b) - 1, {}
    for start in range(side):
        x = start
        for _ in range(side):
            x = trial(i, x, mask)
        ends[x] = start
    return ends


def invert(job):
    """A key at the address of honest key j, or None, and the count of calls."""
    b, j = job
    side, mask, target, calls = 1 << b // 3, (1 << b) - 1, address(honest(("late", j)), b), 0
    for i, ends in enumerate(TABLES[b]):
        y = target
        for back in range(1, side + 1):
            if y in ends:
                x = ends[y]
                for _ in range(side - back):
                    x = trial(i, x, mask)
                calls += side - back + 1
                if trial(i, x, mask) == target:
                    return HEAD + tail(i, x), calls
            y = trial(i, y, mask)
            calls += 1
    return None, calls


def direct(job):
    """Whether this many trials with no table hit the address of honest key j."""
    b, j, calls = job
    target = address(honest(("late", j)), b)
    return any(trial(j, x, (1 << b) - 1) == target for x in range(calls))


def check(ok):
    return "ok" if ok else "WRONG"


TABLES = {}
if __name__ == "__main__":
    with Pool(4) as pool:
        print("A. Two keys of one party with one address; rule sqrt(pi / 2) 2^(b/2)")
        for b in (20, 26, 32):
            ratio = sum(pool.map(pair, [(b, run) for run in range(100)])) / 100 / 2 ** (b / 2)
            print("  b = %d: the mean of 100 searches is %.2f times 2^%d, %s" % (b, ratio, b // 2, check(1.05 < ratio < 1.45)))
        print("  at b = 64 the rule gives 2^%.1f" % (32 + log2(sqrt(pi / 2))))
        print("B. The address of one among U given keys; rule 2^b / U")
        for b, count in ((16, 1), (18, 1), (22, 64), (24, 256), (24, 4096), (28, 4096)):
            tries = pool.map(among, [(b, count, run) for run in range(100)])
            ratio = sum(tries) / 100 / (2**b / count)
            print("  b = %d, U = %d: the mean of 100 searches is %.2f times 2^%d, %s" % (b, count, ratio, log2(2**b / count), check(0.75 < ratio < 1.3)))
        print("  at b = 64 the rule gives 2^%.1f for U = 1,024 and 2^%.1f for U = 16,128" % (64 - 10, 64 - log2(16128)))
        for b in (18, 21, 24):
            TABLES[b] = pool.map(table, [(b, i) for i in range(1 << b // 3)])
    print("C. One precomputation of 2^b calls, made before the honest keys exist; rule 2^(2b/3) calls a key, for a share near 1 - e^-0.8 = 0.55")
    with Pool(4) as pool:  # these workers hold the tables
        for b in TABLES:
            found = pool.map(invert, [(b, j) for j in range(200)])
            hits = [(j, key) for j, (key, _) in enumerate(found) if key]
            assert all(address(key, b) == address(honest(("late", j)), b) for j, key in hits)
            ratio = sum(calls for _, calls in found) / len(hits) / 2 ** (2 * b // 3)
            stored = sum(map(len, TABLES[b]))
            blind = sum(pool.map(direct, [(b, j, calls) for j, (_, calls) in enumerate(found)]))
            print("  b = %d: 2^%.1f stored ends; %d of 200 later keys are hit, at %.2f times 2^%d calls for each hit, misses counted, %s; control, as many calls with no table hit %d"
                  % (b, log2(stored), len(hits), ratio, 2 * b // 3, check(90 < len(hits) < 130 and 1 < ratio < 3 and blind < 10), blind))
    print("  at b = 64 the rule gives 2^%.1f stored ends and 2^%.1f calls, or 2^%.1f for each hit with the last factor" % (128 / 3, 128 / 3, 128 / 3 + log2(ratio)))
