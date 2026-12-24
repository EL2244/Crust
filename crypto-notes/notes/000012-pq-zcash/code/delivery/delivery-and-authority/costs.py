"""The cost model of Appendix D: what a light wallet reads per day and to restore a year.

Three-server reads are priced here, by the rules of Appendix F.1. The sizes of reads
by lattice PIR come from the shared programs for private reads.
"""
import sys
from copy import copy
from functools import lru_cache
from math import ceil, exp, factorial, floor, lgamma, log, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "shared" / "wallet-reads"))
from tables import Table  # noqa: E402

# ---- The chain -------------------------------------------------------------
BLOCK_SECONDS, DAY, ERA, YEAR = 75, 1152, 8192, 365 * 1152  # the last three in blocks
HEADER = 1500
BOARD = 8 + 32 + 32 + 8 * 32  # counts, note-tree node, root of rows, eight more digests
FULL_BLOCK = (2 ** 15 - 16) // 2  # cells at depth 15
ANCHORS, ALL_ANCHORS = 2, 7  # anchor heights in a block: honest load, and the most allowed
WINDOW = 54  # blocks in which a cell with a given anchor height can be mined
CELL = 784  # a cell without its ciphertext
L34, MANY_KEY, D87 = 1488, 1424, 2384  # ciphertexts
ROW_EXTRA = 32 + 8  # transaction id and the transaction's leading fields
TAG_FIELDS, PRINT, CHANNEL_TAG, BND = 32, 4, 32, 48

DOOR = 4 * 32 + 1 + 2 + 4  # pk, secret, par and rr(t0); class, last era and t0
RESPONDER_FIELDS = 610  # from hash_calls.py
SIV = 16
PROOF = 42883  # the value proof's shape, which holds either of the responder's proofs

# ---- The wallet ------------------------------------------------------------
SYNCS, SCHEDULE = 3, 48
NOTES, CHANNELS, ACCOUNTS = 10, 30, 8
PAD = 32  # true matches that step 0 hides
PRINT_KEYS, TAG_KEYS, LABELS = 2, 4, 2 ** 16
OWN_TREE, POST_TREE = 2, 2  # names in play on each
PAD_ROUNDS, PAD_ROWS, NAMES_PER_ROW = 3, 9, 3  # a padded walk through the tables
COMMITTEE_FETCHES = 41
UNPAID, MEMO, FIRST = 5, 528, 0.2  # the baseline wallet's open addresses, memo, and share of first contacts

# ---- Lookup tables ---------------------------------------------------------
LOAD = 16  # the most entries per bucket, on average

# ---- Three-server reads (F.1) ------------------------------------------------
CLASSES = [(9, 32), (41, 64), (96, 128), (204, 256), (421, 512),
           (853, 1024), (1718, 2048), (3448, 4096)]
OFFER = 32 + 33 + 32 + 8 + 4 + 1568 + 4627
MESSAGE = 1 + 32 + 2 * 1568 + 32


class Read(float):
    """The wallet's bytes, with the bytes of the table copies that the steps cover at each server."""

    def __new__(cls, size, copies=0):
        self = super().__new__(cls, size)
        self.copies = copies
        return self

    def __add__(self, other):
        return Read(float(self) + float(other), self.copies + getattr(other, "copies", 0))

    def __mul__(self, factor):
        return Read(float(self) * factor, self.copies * factor)

    def __truediv__(self, divisor):
        return Read(float(self) / divisor, self.copies / divisor)

    __radd__, __rmul__ = __add__, __mul__


def three_servers(rows, length, needs):
    total = 0
    while needs > 0:
        batch = min(needs, CLASSES[-1][0])
        needs -= batch
        if batch <= 4:
            buckets, per_copy = batch, 1
        else:
            buckets = next(b for t, b in CLASSES if batch <= t)
            per_copy = buckets // 4
        positions = 1024 * ceil(rows / 1024) / per_copy
        key = 64 + 33 * max(0, ceil(log2(positions / 512)))
        total += 2 * OFFER + MESSAGE + buckets * (key + length)
    return total


def with_copies(rows, length, needs):
    """As three_servers, and counts four copies for each batch, or one for each of up to four rows."""
    batches, last = divmod(needs, CLASSES[-1][0])
    return Read(three_servers(rows, length, needs), (4 * batches + min(4, last)) * rows * length)


@lru_cache(None)
def lattice(rows, length, needs):
    """A request, with its own secret, for each entry. Short records share an entry, and long ones take several."""
    sizes = []
    for form, room in (("short", 192), ("long", 1638)):
        pieces = ceil(length / room)
        table = Table(form, rows * pieces / max(1, room // length), 1)
        sizes.append(needs * pieces * table.request(1) + table.offer(1))
    return min(sizes)


def fetch(rows, length, path, needs, pir):
    """Bytes to get 'needs' records, or the whole table if that is cheaper."""
    if needs == 0:
        return 0
    rows = max(1, round(rows))
    if pir is lattice:  # three significant digits keep the cache small
        rows = float(f"{rows:.3g}")
    return min(pir(rows, length + path, ceil(needs)), rows * length)


@lru_cache(None)
def tail(mean, bits=40):
    """The least f that a Poisson count of this mean exceeds with probability at most 2^-bits."""
    if mean == 0:
        return 0

    def log_above(f):  # a geometric series bounds the terms above f
        k = f + 1
        return -mean + k * log(mean) - lgamma(k + 1) - log(1 - mean / (k + 1))

    low, high = floor(mean), floor(mean + 12 * mean ** 0.5) + 60
    while low < high:
        mid = (low + high) // 2
        low, high = (low, mid) if log_above(mid) <= -bits * log(2) else (mid + 1, high)
    return low


def sorted_bits(n, width):
    """Elias-Fano length of n sorted values of the given width."""
    if n < 1:
        return 0
    return min(n * (width - u) + n + 2 ** u for u in range(0, floor(min(width, log2(n) + 1)) + 1))


class Chain:
    def __init__(self, rate, spam=False, group=1):
        self.honest = rate * BLOCK_SECONDS + 1  # one mint
        self.spam = max(0, FULL_BLOCK - self.honest) if spam else 0
        self.cells = self.honest + self.spam
        self.anchors = ALL_ANCHORS if spam else ANCHORS
        self.group = group  # spam cells that match together
        depth = ceil(log2(self.cells))
        # To the root of rows, and in the note tree, where a cell's outputs are siblings
        # and empty subtrees are known.
        self.path = 32 * depth + 32 * depth

    def false_matches(self, blocks, probability, share=1):
        """The bound f, for rows that each match with this probability."""
        if self.group == 1:
            return tail(blocks * share * self.cells * probability)
        groups = max(1, blocks * self.spam / self.group)
        return (tail(blocks * self.honest * probability, 41)
                + min(self.group, blocks * self.spam) * tail(groups * probability, 41))


def headers(blocks):
    return blocks * (HEADER + BOARD)


def columns(c, blocks, row, tests, pir, share=1, sort=False, padded=True, hits=0):
    """Read the nonces and the leading bits of each column, then fetch the matches.

    tests[i] is the number of keys tried on column i. Returns bytes, bits, needs.
    """
    n = c.cells * share
    if sort:
        nonces = c.anchors * (sorted_bits(n / c.anchors, 64) + 32)
    else:
        nonces = n * (64 + 3)  # and three bits for the anchor height
    best = None
    for extra in range(1, 33):
        bits = [min(32, extra + ceil(log2(k))) for k in tests]
        p = sum(k / 2 ** b for k, b in zip(tests, bits))
        if padded:
            needs = c.false_matches(blocks, p, share) + PAD
        else:
            needs = ceil(blocks * n * p + hits)
        size = blocks * (nonces + n * sum(bits)) / 8 + fetch(blocks * n, row, c.path, needs, pir)
        if best is None or size < best[0]:
            best = size, bits, needs
    return best


def labels(c, blocks, row, keys, pir):
    """Sorted prints on hidden labels: leading bits, then the matches."""
    best = None
    for b in range(17, 33):
        needs = c.false_matches(blocks, min(1, keys * LABELS / 2 ** b)) + PAD
        column = blocks * c.anchors * (sorted_bits(c.cells / c.anchors, b) + 32) / 8
        size = column + fetch(blocks * c.cells, row, c.path, needs, pir)
        if best is None or size < best[0]:
            best = size, [b], needs, column / blocks / c.cells
    return best


def spans(start, end, level):
    """Cover a range by whole spans of 8^(level+1) blocks, then one span per lower level."""
    size = 8 ** (level + 1)
    at, out = start // size * size, []
    while at + size <= end:
        out.append(size)
        at += size
    for i in range(level, -1, -1):
        m = (end - at) // 8 ** i
        if m:
            out.append(m * 8 ** i)
            at += m * 8 ** i
    return out


@lru_cache(None)
def capacity(buckets, load):
    """The load that the fullest bucket exceeds with probability below one half."""
    cap = floor(load)
    while buckets * sum(exp(-load + k * log(load) - lgamma(k + 1))
                        for k in range(cap + 1, cap + 80)) > 0.5:
        cap += 1
    return cap


def walk(cover, cells, per_cell, rounds, pir, padded):
    """Look up names in the tables of the spans in 'cover', round by round.

    A round is (names, how often it happens, true matches allowed for). The smallest
    spans may first be sieved by the leading bits of their sorted entries.
    """
    names_in = sorted(s * cells * per_cell for s in cover)
    bits = [max(0, ceil(log2(n / LOAD))) for n in names_in]
    entry = 4 + ceil(log2(max(cover) * cells) / 8)
    length = entry * max(capacity(2 ** r, round(n / 2 ** r, 1)) for n, r in zip(names_in, bits))
    path, buckets = 32 * max(bits), sum(2 ** r for r in bits)
    best = None
    for sieved in sorted({*range(min(5, len(cover))), len(cover)}):
        for extra in range(2, 31, 2) if sieved else [0]:
            size = sum(sorted_bits(n, log2(n) + extra) / 8 for n in names_in[:sieved])
            for names, weight, hits in rounds:
                passing = names * sieved / 2 ** extra
                needs = names * (len(cover) - sieved) + (hits if sieved else 0)
                needs += tail(passing) if padded else passing
                if needs < 1:  # most such rounds need no fetch
                    size += weight * needs * fetch(buckets, length, path, 1, pir)
                else:
                    size += weight * fetch(buckets, length, path, ceil(needs), pir)
            best = size if best is None else min(best, size)
    return best


def lookups(blocks, cells, per_cell, rounds, pir, padded):
    """The mean, over starting heights, of the cheapest cover of a range."""
    starts = [0] if blocks == ERA else range(0, 24 * 8 * 43, 8 * 43)
    return sum(min(walk(spans(a, a + blocks, level), cells, per_cell, rounds, pir, padded)
                   for level in range(4)) for a in starts) / len(starts)


def tables(c, blocks, per_cell, names, row_tables, pir, padded, events, chain=1):
    """One sync through lookup tables. 'events' rows are found, in 'chain' rounds if more than one.

    row_tables lists (share of cells, row length).
    """
    if padded:
        rounds = [(names, 1, PAD_ROWS)] + [(PAD_ROWS * NAMES_PER_ROW, PAD_ROUNDS, PAD_ROWS)]
        rows = PAD_ROUNDS * sum(fetch(blocks * c.cells * s, r, c.path, PAD_ROWS, pir)
                                for s, r in row_tables)
    else:
        later = events if chain == 1 else chain  # expected number of further rounds
        each = events / later
        rounds = [(names, 1, each * min(1, later)), (ceil(each * NAMES_PER_ROW), later, 0)]
        rows = events * sum(s * fetch(blocks * c.cells * s, r, c.path, 1, pir)
                            for s, r in row_tables)
    return rows + lookups(blocks, c.cells, per_cell, rounds, pir, padded)


# ---- The designs: bytes for one sync of 'blocks' blocks, without headers -------
def row(ciphertext, extra):
    return CELL + ciphertext + extra + ROW_EXTRA


def events(blocks):
    return 2 * blocks / DAY  # one arrival and one send per day


def rounds_in(blocks):
    return max(1, blocks / DAY)  # each send spends the change of the one before


def responder(c, blocks, pir, accounts=1, sort=False, **_):
    tests = [TAG_KEYS * accounts, PRINT_KEYS * accounts, PRINT_KEYS * accounts]
    return columns(c, blocks, row(L34, TAG_FIELDS + 2 * PRINT), tests, pir, sort=sort)[0]


def channels(share):
    def design(c, blocks, pir, accounts=1, padded=False):
        long, short = row(L34, TAG_FIELDS + CHANNEL_TAG + BND), row(0, CHANNEL_TAG + BND)
        first = columns(c, blocks, long, [TAG_KEYS * accounts], pir, share=share,
                        padded=padded, hits=share * blocks / DAY)[0]
        return first + tables(c, blocks, 3, NOTES + CHANNELS + OWN_TREE * accounts, [(share, long), (1 - share, short)],
                              pir, padded, events(blocks), rounds_in(blocks))
    return design


def doors(share):
    def design(c, blocks, pir, accounts=1, padded=False):
        listed = copy(c)
        listed.cells += share * c.honest  # one listing for each first contact
        names = NOTES + CHANNELS + OWN_TREE * accounts + POST_TREE
        found = events(blocks) * (1 + share / 2)  # the wallet's own listings
        return tables(listed, blocks, 3, names, [(1, row(0, CHANNEL_TAG + BND))],
                      pir, padded, found, rounds_in(blocks))
    return design


def by_print(c, blocks, pir, accounts=1, **_):
    return columns(c, blocks, row(L34, PRINT), [PRINT_KEYS * accounts], pir, sort=True)[0]


def by_labels(c, blocks, pir, accounts=1, ciphertext=L34, **_):
    return labels(c, blocks, row(ciphertext, PRINT), PRINT_KEYS * accounts, pir)[0]


def by_tables(c, blocks, pir, accounts=1, padded=False):
    return tables(c, blocks, 2, NOTES, [(1, row(L34, 0))], pir, padded,
                  events(blocks) / 2, rounds_in(blocks))


def committee_arrivals(c, blocks, pir, accounts=1, **_):
    n = COMMITTEE_FETCHES * accounts
    look = lookups(blocks, c.cells, 1, [(n, 1, n)], pir, True)
    return look + fetch(blocks * c.cells, row(MANY_KEY, PRINT), c.path, n, pir)


def committee(c, blocks, pir, accounts=1, **_):
    return (by_labels(c, blocks, pir, accounts, MANY_KEY)
            + committee_arrivals(c, blocks, pir, accounts))


def finder_part(c, blocks, pir, **_):
    """Rule 5 of F.3: a read of its own, in the class that holds 32 needs."""
    return fetch(blocks * c.cells, row(L34, PRINT), c.path, PAD, pir)


def per_day(design, rate, pir=three_servers, syncs=SYNCS, chain=None, with_headers=True, **kw):
    c = chain or Chain(rate)
    return (syncs * design(c, DAY // syncs, pir, **kw) + with_headers * headers(DAY)) / 1e6


def restore(design, rate, pir=three_servers):
    """GB for a year, one era at a time, for eight accounts."""
    return (YEAR / ERA * design(Chain(rate), ERA, pir, accounts=ACCOUNTS) + headers(YEAR)) / 1e9


def baseline(rate, pir=three_servers, syncs=SYNCS):
    """Tags and words in one lookup table each for a sync, without paths. One arrival per day."""
    blocks = DAY / syncs
    cells, arrivals = blocks * Chain(rate).cells, 1 / syncs

    def look(entries, names):
        least, entry = max(0, ceil(log2(entries / LOAD))), 4 + ceil(log2(cells) / 8)
        return min(fetch(2 ** b, entry * capacity(2 ** b, round(entries / 2 ** b, 1)), 0, names, pir)
                   for b in range(least, least + 3))

    n = ceil(arrivals)
    size = (look(cells, CHANNELS + UNPAID) + look(4 * cells, NOTES + n) + min(1, arrivals) * (
        look(cells, n) + fetch(cells, MEMO, 0, n, pir))
        + min(1, FIRST * arrivals) * fetch(FIRST * cells, 1568, 0, FIRST * arrivals, pir))
    return (syncs * size + DAY * HEADER) / 1e6


def scan(rate, per_cell, extra=4.5e6):
    return (rate * DAY * BLOCK_SECONDS * per_cell + extra) / 1e6


RATES = [1, 10, 100, 1000, 50000]
DESIGNS = [
    ("responder tags", responder, {}),
    ("responder tags, sorted rows", responder, dict(sort=True)),
    ("responder tags, fixed schedule", responder, dict(syncs=SCHEDULE)),
    ("channels, 20%", channels(0.2), {}),
    ("channels, 20%, padded", channels(0.2), dict(padded=True)),
    ("channels, 60%", channels(0.6), {}),
    ("channels, 60%, padded", channels(0.6), dict(padded=True)),
    ("doors, 20%", doors(0.2), {}),
    ("doors, 20%, padded", doors(0.2), dict(padded=True)),
    ("doors, 20%, fixed schedule", doors(0.2), dict(syncs=SCHEDULE)),
    ("doors, 20%, fixed schedule, padded", doors(0.2), dict(syncs=SCHEDULE, padded=True)),
    ("committee", committee, {}),
    ("committee, fixed schedule", committee, dict(syncs=SCHEDULE)),
    ("own spends, one print", by_print, {}),
    ("own spends, hidden labels", by_labels, {}),
    ("own spends, lookup tables", by_tables, {}),
    ("own spends, lookup tables, padded", by_tables, dict(padded=True)),
]


def show(x):
    return f"{x:,.0f}" if x >= 20 else f"{x:.1f}" if x >= 1 else f"{x:.2g}"


def line(name, values):
    print(f"{name:38}" + "".join(f"{show(v):>11}" for v in values))


def main():
    for title, pir in (("three servers", three_servers), ("lattice PIR", lattice)):
        print(f"MB per day, {title}, with headers and boards ({headers(DAY) / 1e6:.1f} MB)")
        print(f"{'payments per second':38}" + "".join(f"{r:>11,}" for r in RATES))
        for name, design, kw in DESIGNS:
            line(name, [per_day(design, r, pir, **kw) for r in RATES])
        line("baseline wallet", [baseline(r, pir) for r in RATES])
        print()

    print("GB to restore a year at 100 per second, eight accounts, "
          f"with headers and boards ({headers(YEAR) / 1e9:.2f} GB)")
    print(f"{'':38}{'servers':>11}{'lattice':>11}{'no headers':>11}")
    for name, design, kw in DESIGNS:
        if not set(kw):
            x = restore(design, 100)
            line(name, [x, restore(design, 100, lattice), x - headers(YEAR) / 1e9])
    x = 365 * baseline(100, syncs=DAY / ERA) / 1e3
    line("baseline wallet, from its files",
         [x, 365 * baseline(100, lattice, DAY / ERA) / 1e3, x - YEAR * HEADER / 1e9])
    walks = YEAR / ERA * (1 + 2 * rounds_in(ERA))
    print(f"round trips through lookup tables: {walks:,.0f}; "
          f"with a column of first contacts: {walks + YEAR / ERA:,.0f}\n")

    print("Choices of the model, three servers, three syncs: bits read in the clear, rows in step 0")
    blocks = DAY // SYNCS
    for rate in RATES[:3]:
        c = Chain(rate)
        r = columns(c, blocks, row(L34, 40), [TAG_KEYS, PRINT_KEYS, PRINT_KEYS], three_servers)
        p = columns(c, blocks, row(L34, PRINT), [PRINT_KEYS], three_servers, sort=True)
        h = labels(c, blocks, row(L34, PRINT), PRINT_KEYS, three_servers)
        print(f"  at {rate}: responder {r[1]} {r[2]}, {(67 + sum(r[1])) / 8:.1f} bytes per cell; "
              f"one print {p[1]} {p[2]}, {p[2] - blocks * c.cells * PRINT_KEYS / 2 ** p[1][0]:.0f} "
              f"more than the mean false matches; labels {h[1]} {h[2]}, {h[3]:.1f} bytes per cell")
    c = Chain(100)
    length = row(L34, 40) + c.path
    print(f"  at 100, a row with its paths: {length:,} bytes; one step for 41 rows: "
          f"{three_servers(blocks * c.cells, length, 41) / 1e3:.0f} kB, of which offers and "
          f"fixed fields {(2 * OFFER + MESSAGE) / 1e3:.1f}")
    print(f"  nonces alone at 100: {8 * 100 * DAY * BLOCK_SECONDS / 1e6:.0f} MB per day")
    print(f"  gifts that overflow step 0: {PAD + 1}; junk cells that overflow the committee's "
          f"fetches: {COMMITTEE_FETCHES + 1}\n")

    print("Parts, MB per day at 100 per second, without headers")
    print(f"{'':38}{'servers':>11}{'fixed':>11}{'lattice':>11}")
    for name, design in (("arrivals by the committee", committee_arrivals),
                         ("a finder's own part (F.3)", finder_part)):
        line(name, [per_day(design, 100, with_headers=False),
                    per_day(design, 100, syncs=SCHEDULE, with_headers=False),
                    per_day(design, 100, lattice, with_headers=False)])

    print("\nTable copies that one wallet's steps cover at each server of a pair, GB per day")
    print(f"{'payments per second':38}{100:>11,}{50000:>11,}")
    for name, design, kw in (DESIGNS[0], DESIGNS[7], DESIGNS[8]):
        line(name, [per_day(design, r, with_copies, **kw).copies / 1e3 for r in (100, 50000)])

    full = Chain(100, spam=True)
    print(f"\nSpam: blocks filled to {FULL_BLOCK:,} cells ({FULL_BLOCK / BLOCK_SECONDS:.0f} "
          "per second) over 100 honest payments per second, MB per day")
    line("responder tags", [per_day(responder, 100, chain=full)])
    for m in (2, 3, 4):
        work = (factorial(m) * full.spam / m * 2.0 ** (64 * (m - 1))) ** (1 / m)
        line(f"  nonces equal in {m}s, 2^{log2(work):.0f} hashes",
             [per_day(responder, 100, chain=Chain(100, True, m))])
    line("own spends, one print", [per_day(by_print, 100, chain=full)])
    share = (0.2 * full.honest + full.spam) / full.cells
    line("channels, 20%, long spam cells", [per_day(channels(share), 100, chain=full)])
    line("doors, 20%", [per_day(doors(0.2), 100, chain=full)])
    line("hidden labels, distinct prints", [per_day(by_labels, 100, chain=full)])
    for name, most in (("  equal prints, no cap", full.spam * WINDOW),
                       ("  at most 4 per block and height", 4 * WINDOW)):
        sizes = [most] + [2 ** i for i in range(1, 20) if 2 ** i < most]
        line(name, [max(per_day(by_labels, 100, chain=Chain(100, True, m)) for m in sizes)])

    print("\nScans, MB per day")
    print(f"{'payments per second':38}" + "".join(f"{r:>11,}" for r in RATES))
    line("base, level S, 2,648 bytes", [scan(r, 264 + D87) for r in RATES])
    line("many-key KEM, 1,688 bytes", [scan(r, 264 + MANY_KEY) for r in RATES])
    line("ideal scan, 300 bytes", [scan(r, 300, DAY * HEADER) for r in RATES])
    year = YEAR * BLOCK_SECONDS
    print(f"a year at level S: {year * (264 + L34) / 1e9:.0f}-{year * (264 + D87) / 1e9:.0f} GB "
          f"at 1 per second, {100 * year * (264 + D87) / 1e9:,.0f} GB at 100 on 2,648 bytes")

    print("\nSizes in bytes")
    print(f"address with a responder: {1507 + RESPONDER_FIELDS:,}-{2563 + RESPONDER_FIELDS:,}")
    short = 7 + CELL + CHANNEL_TAG + BND
    print(f"body of a payment on a channel or door: {short}, or {short + 2 * PRINT} with two prints")
    token = 5 * 256 * 12 // 8
    print(f"committee token: {token:,}; parcel: {2 * token + 32:,}; address: {1635 + token:,} "
          f"with the many-key KEM, {1507 + token:,}-{2563 + token:,} with a diversified one")
    print(f"door request: {32 + 1568:,}; reply: {1568 + DOOR + SIV:,}, for a door of {DOOR}")
    # certificate (two keys, one signature), encapsulation, fields, two commitments, opening, reply
    fixed = 2592 + 1568 + 4627 + 1568 + RESPONDER_FIELDS + 32 + 32 + 4 * 32 + TAG_FIELDS
    print(f"exchange with a responder: {fixed:,} besides two proofs; "
          f"{fixed + 2 * PROOF:,} with proofs of {PROOF:,}")

    print("\nWaits in blocks, from a cell to one whose pinned block is at or above it")
    for offset in (0, 32):
        waits = [next(h for h in range(0, 99, 8) if h - offset >= t) + 11 - t for t in range(8)]
        print(f"pinned block at h - {offset}: {min(waits)}-{max(waits)}; "
              f"from a door request, with the listing in the next block: "
              f"{min(waits) + 1}-{max(waits) + 1}")


if __name__ == "__main__":
    main()
