"""A day of reads for four light wallets on the tables of tables.py. A day is a list of (times a day, part, steps of one session).
One account with 12 notes receives one payment a day and sends one; a share s of all payments are first payments."""
from math import ceil, log2
from functools import lru_cache
from tables import *
import pad_schedule as Z
from window_ladder import tile, fam
FILLS = (1 / 8, 3 / 8, 5 / 8, 7 / 8)
LAG = 704 / EPOCH          # share of sessions that still read the last epoch's open tables
CLOSES = DAY / EPOCH       # epochs that close in a day
STALE = 1 / 16             # share of bundles that carry the epoch before their block's
pow2 = lambda k: 2 ** ceil(log2(k))
body = lambda n, memo: 60 + 32 * ceil(n / 4) + 64 * n + memo
cut = lambda n: body(n, 256 + 96)   # a first payment's bundle with the first 256 bytes of its memo and a path for the rest
_tail = Z.tail; Z.tail = lambda F, m=0., lam=None: lru_tail(float('%.3g' % F), float('%.3g' % m))
lru_tail = lru_cache(None)(lambda F, m: _tail(F, m))


class Ledger:
    def __init__(s, rate, share, later, first, more=0):   # later, first: actions in a payment; more: junk actions per payment
        s.rate, s.s, s.n = rate, share, rate * BLOCK * EPOCH; s.w = (1 - share) * later + share * first + more
        s.index, s.tree = index(s.w * s.n), Tree(s.w * s.n)
        s.bundles = Table('long', s.n * (records(rate, share, body(later, 64), cut(first)) + more / 4)); s.cts = Table('long', share * s.n); s.notes = Table('long', (s.w + 1) * s.n / 32)
    def day(s, sy, looks, own, trees, extra=lambda fill: [], send=False):
        """Every session makes these lookups and reads of own bundles, in each open epoch; every closed epoch's tree is read once."""
        span = DAY / sy / EPOCH; new = 8 * s.w * s.n * span   # at low rates, eight bytes of each new word in the clear are cheaper
        fixed = lambda f: [(s.index, looks, f, 1)] if cost([(s.index, looks, f, 1)])[0] * (1 + LAG) < new else [new / (1 + LAG)]
        d = [(1, 'headers', [DAY * HEADER]), (CLOSES, 'trees', s.tree.passes(trees))]
        for f, m in [(f, sy / len(FILLS)) for f in FILLS] + [(1, sy * LAG)]:
            d += [(m, 'lookups', fixed(f)), (m, 'bundles', [(s.bundles, own, f, 1)] * (own > 0))]
        for f in FILLS: d += [(sy / len(FILLS), p, x) for p, x in extra(f)]
        if send: d += [(1, 'send', [128 * HEADER, (s.index, 8, .5, 1), (s.notes, 2, .5, 1)] + s.tree.passes(8)), (LAG, 'send', [(s.index, 8, 1, 1)])]
        return d
    def receipt(s, first, span, heads=1, offer=False):   # the ciphertext if first, the bundle, the output's pair, a lookup of the new note
        return [(s.cts, 1, .5, span)] * first + [(s.bundles, heads + 1, .5, 1, offer), (s.index, 1, .5, 1, False)]
    def memory(s, trees): return 2 * sum(t.memory() for t in (s.index, s.bundles, s.cts)) + trees * s.tree.memory()
    def restore(s, lists, trees, extra=[]):
        """One epoch of a restore: each send costs two lookups, three records and two more rows of the tree, and each receipt its records and one row."""
        k = 1 / CLOSES; t = s.tree
        return [EPOCH * HEADER, lists, (s.index, 2 * k, 1, 1), (s.bundles, 5 * k, 1, 1), (s.cts, s.s * k, 1, 1)] + t.passes(trees + 3 * k) + extra


total = lambda day, part=None: tuple(sum(m * cost(x)[i] for m, p, x in day if part in (None, p)) for i in (0, 1))
MB = lambda day, part=None: total(day, part)[0] / 1e6
YEAR = 365.25 * CLOSES


def fee_note(rate, out=73, into=73, s=.2, sy=3, padded=False, mode='list', item=16, notes=12, year=False, L=None):
    """mode: list, key (channel notes are looked up, no nullifier list) or long (the always-long variant). out, into: channels."""
    if mode == 'long': s, out = 1, 0
    L = L or Ledger(rate, s, 5, 4); per = item * s + (8 + 2 / 8) * (mode == 'list'); key = mode == 'key'
    looks, trees = pow2(notes + key * (out + into)), pow2(notes + out + key * into)
    if year: return L.restore(per * L.n + 4 * EPOCH, trees)
    d = L.day(sy, looks + (4 if padded else 2), 4 if padded else 3, trees, send=padded)
    if padded: d += [(1, 'bundles', [(L.bundles, 2, .5, 1, False)])]   # heads are padded, and the two pairs of a send are read by need
    d += [(1, 'lists', [per * rate * 86400 + 4 * DAY + 48 * DAY / 8])]   # two counts a block, digests of windows of eight blocks
    d += [(1 - s, 'receipts', L.receipt(0, 0, heads=not padded)), (s, 'receipts', L.receipt(1, DAY / sy / EPOCH / .5, heads=not padded))]
    fee_note.ledger = L; return d


@lru_cache(None)
def ladder(span):   # mean number of aligned windows in a range, and the bits an item loses because the range is sorted in pieces
    if span >= EPOCH: return 1, 0
    t = [tile(a, span, fam(2, 1)) for a in range(7, EPOCH, 61)]
    return sum(map(len, t)) / len(t), sum(w / span * log2(span / w) for x in t for w in x) / len(t)
def sorted_bits(n, width, span):   # Golomb-Rice code of n sorted values, split by window and by the bundle's epoch
    best = lambda g: min(k + 1 + 1 / (2 ** (2 ** k / g * 1.4427) - 1) for k in range(max(0, int(log2(g)) - 2), int(log2(g)) + 2))
    return sum(p * n * best(2 ** (width + ladder(span)[1]) / max(p * n, 1)) for p in (STALE, 1 - STALE))
def lists(rate, s, span, names, read, nonce=0, junk=0):
    """Widths of the two lists for a range of span blocks, and the padded numbers of pointer reads. pad_schedule.py gives the least widths, and we add bits while they save bytes."""
    n = rate * BLOCK * span; no, ns = s * n, (1 - s + junk / 2) * n; go, gs = Z.S.g['c'], Z.S.g['s']
    check = max(16, ceil(log2(no / 16))); M = ceil(122 + 1.01 * Z.tail(no * 128 / 2 ** check)); t = max(8, ceil(log2(M)))   # M bounds the labels that pass
    ko = lambda t: Z.tail(1.01 * M / 2 ** t) + go; ks = lambda b: Z.Pstp(ns, names, b)(gs) + gs; b = Z.width(ns, rate * BLOCK * 384 * 4.2 / 5, names)
    t = min(range(t, t + 30), key=lambda t: no * t / 8 + read * ko(t)); b = min(range(b, b + 30), key=lambda b: ns * b / 8 + read * ks(b))
    return dict(no=no, ns=ns, wo=27 + check + t, ws=b + nonce, check=check, t=t, b=b, ko=ko(t), ks=ks(b))
def two_action(rate, K=30, s=.2, sy=3, send=False, step=True, junk=0, mints=0, year=False):
    Z.S.w = 7; L = Ledger(rate, s, 4 if step else 3, 5, junk); span = EPOCH if year else DAY // sy
    ptr = Table('long', 13 * (1 + junk / 2) * L.n / 100 + 4 * 8191)   # 100 pointers and their path to the window's digest a record, for windows of 13 sizes
    x = lists(rate, s, span, Z.names(K, 3) if step else K, ptr.request(1 if year else .5), 0 if step else 64, junk)
    coded = (sorted_bits(x['no'], x['wo'], span) / 8, sorted_bits(x['ns'], x['ws'], span) / 8); clear = (19 * x['no'], (13 + 8 * (not step)) * x['ns'])
    def extra(f):
        a = [('openings', [coded[0] + 48 * ladder(span)[0]]), ('steps', [coded[1]]), ('pointers', [(ptr, x['ko'] + x['ks'], f, min(1, span / EPOCH / 13 / f + 2 * ladder(span)[0] / ptr.blocks(f)))])]
        return a if sum(cost(y)[0] for _, y in a) < sum(clear) else [('openings', [clear[0]]), ('steps', [clear[1]])]
    two_action.ledger, two_action.lists, two_action.ptr = L, x, ptr
    if year: return L.restore(0, 16, [z for _, y in extra(1) for z in y])
    d = L.day(sy, 16 + 2, 3, 16, extra, send)
    d += [(1 - s, 'receipts', L.receipt(0, 0)), (s, 'receipts', L.receipt(1, span / EPOCH / .5))]
    d += [(12 * s, 'locks', L.tree.passes(1)), (s * (1 + LAG), 'locks', [(L.index, 1, .5, 1)])]   # before an opening: twelve trees and the open epochs
    if mints: d += [(1, 'mints', [84 * mints * rate * 86400 + 32 * DAY * ceil(log2((L.w + 1) * BLOCK * rate))])]
    return d


def baseline(rate, layout='index', c=30, s=.2, sy=3, send=False, L=None, tags=None):
    """Tachyon's delivery flow, priced by us, with no padding: a lookup for each of c channels and five unpaid addresses."""
    L = L or Ledger(rate, s, 4, 4); span = DAY // sy; q = c + 5; tags = tags or index(L.n); on = [(f, sy / len(FILLS)) for f in FILLS] + [(1, CLOSES)]
    d = L.day(sy, 12, 0, 12, send=send); more = [(tags, 1, .5, 1, False)]
    if layout == 'tables':   # a later payment's 80 bytes in a cell; first payments of four epochs at two places each, in a table filled to 45%
        tags, first = index((1 - s) * L.n, 96), Table('long', 4 * s * L.n / .45)
        return d + [(m, 'tags', [(tags, c, f, 1), (first, 10, (f + 1.5) / 4, 1)]) for f, m in on] + [(1, 'receipts', [(tags, 1, .5, 1, False), (L.index, 1, .5, 1, False)])]
    look = lambda k: [(m, 'tags', [(tags, k, f, 1)]) for f, m in on]; n = rate * BLOCK * span; best = look(q)
    if layout == 'filter':   # a sorted list of short hashes of the new tags, then lookups of those that pass
        for w in range(ceil(log2(n)), 40):
            x = [(sy, 'tags', [sorted_bits(n, w, span) / 8])] + [(sy / len(FILLS), 'tags', [(tags, min(q, q * n / 2 ** w + 1 / sy), f, 1)]) for f in FILLS]
            if total(x)[0] < total(best)[0]: best = x
    return d + best + [(1 - s, 'receipts', L.receipt(0, 0, offer=True) + more), (s, 'receipts', L.receipt(1, span / EPOCH / .5, offer=True) + more)]


def scan(rate, size=2268): return [(1, 'scan', [DAY * HEADER + size * rate * 86400])]
