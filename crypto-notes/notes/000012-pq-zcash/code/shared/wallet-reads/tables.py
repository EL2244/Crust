"""The server's tables for one epoch, and the bytes of a pass of private reads, from the wire formats of the two forms."""
from math import ceil, log2
EPOCH, DAY, BLOCK = 4096, 1152, 75          # blocks in an epoch and in a day, seconds in a block
HEADER = 1500
SPEED = dict(long=(2.73e-8, 1.51e-4, .0966), short=(2.68e-9, 1.14e-5, .00976))   # server seconds a request among 64: blocks x (a R + b) + c, from real_reads.out
WORTH = 4e5                                 # bytes that we trade for one server second when choosing a shape
LOAD = .74                                  # words per cell of an index
bits = lambda n: 24 + ceil(log2(ceil(n / 2048)) / 2)


class Table:
    """rows entries when the epoch is full. R is fixed for the epoch; a table past the form's limits is cut into parts, and a request asks each part."""
    def __init__(s, form, rows, fill=.5):
        s.form, s.rows = form, max(rows, 1); most = 2048 if form == 'long' else 65536
        s.parts = ceil(s.rows / (most * 65536)); fits = [R for R in (2 ** i for i in range(11, 17)) if s.rows / s.parts <= most * R]
        s.R = min(fits, key=lambda R: s.request(fill, R) + WORTH * s.seconds(fill, R))
    def blocks(s, fill=1, R=None): return max(1, ceil(fill * s.rows / s.parts / (R or s.R)))
    def request(s, fill, R=None):
        R = R or s.R; nb = s.blocks(fill, R)
        if s.form == 'long': return s.parts * (R * bits(R) // 8 + 3 * nb + 40992 + 11777)
        return s.parts * (R * bits(R) // 8 + ceil(nb * bits(nb) / 8) + 16416 + 10689)
    def offer(s, fill): return s.parts * ((8192 if s.form == 'long' else 82944) + s.blocks(fill) * (2 if s.form == 'index' else 1))   # masks, counters
    def seconds(s, fill, R=None): a, b, c = SPEED['long' if s.form == 'long' else 'short']; R = R or s.R; return s.parts * (s.blocks(fill, R) * (a * R + b) + c)
    def memory(s): return s.parts * s.blocks() * ((2048 * s.R + 6 * 2048 ** 2) if s.form == 'long' else (256 * s.R + 1024 * 2048))


def index(words, cell=8, fill=.5): return Table('index', words / (LOAD * (192 // cell)), fill)   # a word is the sum of three cells


def records(rate, share, short, long):
    """Records per payment in the table of bundles: two neighbours share a record and a path if they fit."""
    fit = lambda a, b: a + b + 16 + 32 * (ceil(log2(max(2, BLOCK * rate))) - 1) <= 1638
    p = (1 - share) ** 2 * fit(short, short) + 2 * share * (1 - share) * fit(short, long) + share ** 2 * fit(long, long)
    return 1 - p / 2


class Tree:
    """A closed epoch's tree of sorted words: 4-ary, three new words a leaf. A row has eight leaves and their path up to height 9, whose nodes go in the clear.
    The router lists five bytes of each row's first word, in the clear or in entries for about 32 rows."""
    def __init__(s, words):
        s.words = words; s.rows = Table('long', words / 24, 1); s.router = Table('short', words / 24 / 32, 1); s.top = 32 * ceil(words / 3 / 4 ** 9)
        s.proof = 136 + 96 * ceil(log2(words / 3) / 2)   # bytes of one absence proof
    def passes(s, k):
        best = min(([(s.rows, k, 1, 1), (s.router, k, 1, 1), s.top], [(s.rows, k, 1, 1), 5 * s.rows.rows + s.top], [32 * s.words]), key=lambda x: cost(x)[0] + WORTH * cost(x)[1])
        return best
    def memory(s): return s.rows.memory() + s.router.memory()


def cost(steps):
    """Bytes and server seconds of one session. A step is a number of bytes in the clear, or (table, requests, fill, share of the table scanned).
    Requests may be a mean below 1; a table's offer is sent once a session, and not at all if a fifth item is False (another part of the session has it)."""
    b = t = 0; seen = {}
    for x in steps:
        if not isinstance(x, tuple): b += x; continue
        T, k, fill, cover, *old = x; b += k * T.request(fill); t += k * T.seconds(fill * cover)
        if old != [False]: seen[T, fill] = seen.get((T, fill), 0) + k
    return b + sum(min(1, k) * T.offer(fill) for (T, fill), k in seen.items()), t
