"""Counts of the engine for cores and attempts (proofs/cores.md). Bits are for one coefficient and one party unless said.

A load is a dict. show: forms of degree two that a window opens under a mask. masks: masks that these take. deal: bits over all
parties, spread evenly or onto helpers. every: bits from each preparer. signer: bits from each signer. down: bits received beside
the replies of Shows. stream: bits that one party expands. cut: points that the window loses. rows, leaves: work of check and link.
"""
import heapq
import json
from collections import Counter
from itertools import combinations
from math import ceil, comb, gcd, log, log2
from pathlib import Path

Q, E = 8380417, 33                        # bytes of an element of GF(2^260) or F_(q^11)
MATRICES = [json.loads(line) for line in (Path(__file__).resolve().parent / "_cores_matrices.txt").read_text().splitlines()]
BLOCKS = {10: 39468}                      # sets of 10 that cover all sets of 8 among 25 (coverings_sets.py)
AES, GF = 7.0e9 * 8 / 1.5, 2.0e10         # units of the counts: bits of stream a second with their sums, and products in GF(32) a second; unit_rates.py sets them beside measured rates, and the engine's crate runs streams about 2.5 times as fast (cores_engine.py)
DIGITS = {4: [(0, 3), (2, 1)], 5: [(0, 4), (2, 2), (5, 1)], 6: [(0, 5), (3, 2), (8, 1)], 7: [(0, 6), (3, 3), (6, 2), (15, 1)]}


def column_shows(cols):
    """Shows that add cols[i] bits of weight 2^i, modulo 2^len(cols). Only the parity of the carries enters the top place."""
    carry = total = 0
    for i in range(len(cols) - 1):
        carry = (cols[i] + carry) // 2
        carry = min(carry, 1) if i == len(cols) - 2 else carry
        total += carry
    return total


def network(mat):
    """Shared sums, found greedily: steps (new, a, x, b, y) for new = x a + y b, and the rows that are left."""
    rows = [{i: p[r] for i, (p, _) in enumerate(mat["cols"]) if p[r]} for r in range(mat["k"])]
    steps, new = [], len(mat["cols"])
    while True:
        pairs = Counter()
        for row in rows:
            for a, b in combinations(sorted(row), 2):
                g = gcd(abs(row[a]), abs(row[b])) * (1 if row[a] > 0 else -1)
                pairs[a, b, row[a] // g, row[b] // g] += 1
        if not pairs or max(pairs.values()) < 2:
            return steps, rows
        (a, b, x, y), _ = max(pairs.items(), key=lambda kv: (kv[1], kv[0]))
        for row in rows:
            if a in row and b in row and row[a] * y == row[b] * x:
                row[new] = row.pop(a) // x
                del row[b]
        steps.append((new, a, x, b, y))
        new += 1


def adders(mat):
    """Each adder as the shifts of its operands: inner ones, and the rows."""
    if mat["k"] == 1:
        return [], [[0] * mat["dealers"]]
    steps, rows = network(mat)
    return [[0] * c for _, c in mat["cols"] if c > 1] + [[abs(x) - 1, abs(y) - 1] for _, _, x, _, y in steps], [[abs(v) - 1 for v in r.values()] for r in rows]


_shows = {}


def shows(mat, places, extra=(), exact=True):
    """Shows for one output. extra: more bits in the top columns of each row, lowest first. exact False: a ripple for each addition."""
    key = (json.dumps(mat), places, extra, exact)
    if key not in _shows:
        inner, rows = adders(mat)
        col = lambda ops, more=(): [sum(i >= s for s in ops) + ([0] * (places - len(more)) + list(more))[i] for i in range(places)]
        _shows[key] = (sum(column_shows(col(x)) for x in inner) + sum(column_shows(col(x, extra)) for x in rows) if exact
                       else sum((len(x) - 1) * (places - 1) for x in inner + rows)) / mat["k"]
    return _shows[key]


def depth(mat, n):
    """Rounds of the adders on n places. Sums are linear, so a bit is ready once the carries into its column are."""
    def add(ops):
        cols, out = [[o[i] for o in ops if o[i] is not None] for i in range(n)], []
        for i, h in enumerate(cols):
            heapq.heapify(h)
            if i == n - 2 and len(h) > 1:
                cols[i + 1].append(max(h) + 1)
            while i < n - 2 and len(h) > 1:
                t = max(heapq.heappop(h) for _ in range(min(3, len(h))))
                cols[i + 1].append(t + 1)
                heapq.heappush(h, t)
            out.append(max(h))
        return out
    if mat["k"] == 1:
        return max(add([[0] * n] * mat["dealers"]))
    ready = {i: add([[0] * n] * c) for i, (_, c) in enumerate(mat["cols"])}
    shift = lambda t, v: [None] + t[:-1] if abs(v) == 2 else t
    steps, rows = network(mat)
    for new, a, x, b, y in steps:
        ready[new] = add([shift(ready[a], x), shift(ready[b], y)])
    return max(max(add([shift(ready[i], v) for i, v in r.items()])) for r in rows)


def replace(size, order, s):
    """Products that carry an alternating tensor to s coordinates, one receiver at a time (proofs/wedge-dealing.md)."""
    return sum(s * comb(d - 2, order - 1) for d in range(s + 1, size + 1)) if order else 0


cut = lambda weight, b: (weight - 1) * 2 ** (23 - b) + weight + 2
noise = lambda T, r, r2: ((Q - 1) >> r) * ((T + 4 ** (r - r2) - 1) / 12) ** 0.5      # what the cells leave in w
opened = lambda p, stages: sum(p ** (i / stages) for i in range(stages)) / stages      # share of a core that an opening spends


class Engine:
    """M parties prepare, f are corrupt, T sign. g None: a seed for each set of f (or block of u) parties. Else keys of g parties.
    k wires ride on a polynomial, and a point has w bits, of which three carry bits."""

    def __init__(s, M, f, T, g=None, k=1, u=None, w=5, exact=True, zero=True):
        s.M, s.f, s.T, s.g, s.k, s.w, s.exact, s.u = M, f, T, g, k, w, exact, u or f
        s.d = s.u + k - 1
        s.win, out = 2 * s.d + 1, M - f
        assert s.win <= M
        if g is None:
            s.keys = (comb(M, f) if s.u == f else BLOCKS[s.u]) * (M - s.u) / M
            s.bare = s.keys * (M - 1 - s.u) / (M - 1)                # seeds under a value that another party knows
            s.known = ((M - 1) * s.bare + s.keys) / M                # the mean over dealers, since an owner reads all seeds that it holds
            s.show, s.sbit = (1, 1) if k == 1 else (w / (3 * k), w / 3)
            s.mask = s.rnd = s.witr = s.tq = s.rd = 0
            s.inp = s.wit = 1
        else:
            sp = M - s.d - 2
            s.tg = tg = max(sp - g + 2, 0) / (g - 1)                 # values listed for a sharing
            s.keys, s.tq = comb(M - 1, g - 1), max(M - f - g, 0) / (g - 1)      # residues stay unpacked, at degree f
            s.rnd = (w * tg + (w - 3) * k) / (3 * k)
            s.inp = (w * tg + w) / 3 if k == 1 else s.rnd + 1
            cover = 0 if k == 1 or (zero and (M, f) == (25, 8)) else (k - 1) / (g - 1) / out
            s.show, s.mask = 1 if k == 1 else w / (3 * k) * (1 + cover), s.rnd / out
            s.witr = tg / k
            s.wit, s.rd = s.witr + 1, ((g - 1) * w * tg + (w - 3) * k) / (3 * k)      # a listed value is read by g - 1 receivers
            s.qin, s.qsum = 23 * s.tq + 23, 23 * (1 + s.tq / out)
            per = max(comb(sp, g - 2), 1)
            products = (replace(M - 2, g - 2, sp) + replace(M - 1, g - 1, sp + 1 + k) / M) / per
            s.elt = comb(M - 2, g - 2) / per + comb(M - 1, g - 1) / per / M + (products + 30) * AES / GF / w

    def digits(s, r2):
        """(Shows once for a core, Shows and masks for each attempt). With bits inside an element a public factor is a product."""
        if s.g is None and s.k == 1:
            return [(a, b, b) for a, b in DIGITS[r2 - 4]]
        h = (s.d + s.k) / s.win
        return [(0, r2 - 5 + h, r2 - 4), (DIGITS[r2 - 4][-1][0], 1 + 2 * h, 3)]

    def matrices(s):
        return [dict(k=1, dealers=s.f + 1, weight=s.f + 1)] + [m for m in MATRICES if m["f"] == s.u and m["dealers"] <= s.M]

    def _deal(s, m, b, nu):
        D = m["dealers"] / m["k"]
        if s.g is None:
            D -= m["k"] == 1                                         # the set of the leaders is a summand with no input
            return D * (22 + nu), 0, D * s.known * ((22 + nu) * s.sbit + 40), D * (22 + nu)
        bits, st = D * (b * s.rnd + (23 - b) * s.witr + (nu - 1) * s.inp), D * s.elt * (b + nu) * s.w / (3 * s.k)
        if D * s.qin / s.M <= s.qsum:
            return bits + D * s.qin, 0, st, 23 + D * nu + (s.g - 1) * (bits + D * (s.qin - 23)) / s.M
        return bits, s.qsum, st, s.qsum + (s.g - 2) * (s.qsum - 23) + D * nu + (s.g - 1) * bits / s.M

    def _masks(s, n): return n * s.keys * s.sbit if s.g is None else n * s.elt * s.M / (s.M - s.f) * s.w / (3 * s.k)
    def _own(s): return ((s.T - 1) * s.bare + s.keys) / s.T * s.sbit if s.g is None else s.elt * s.w / (3 * s.k)
    def _lift(s, n): return (min(n * (s.w * s.tq + s.w - 1), n * (s.w * s.tq + s.w - 3) / 3 + 4) + (n * s.rnd if s.k > 1 else 0)) / (s.M - s.f)

    def core(s, b, m, top="binary", pre=0):
        sh, (deal, every, st, dn), ring = shows(m, b + 4, exact=s.exact) + pre, s._deal(m, b, 4), top == "ring"
        return dict(show=sh + ring * (9 + 3 * (s.d + 1) / s.win), masks=sh, deal=deal, every=every + (s._lift(9) if ring and s.g else 0), signer=0, down=dn,
                    stream=st + s._masks(sh + 9 * ring), cut=cut(m["weight"], b), rows=sh + 3 + 3 * m["dealers"] / m["k"], leaves=23 * m["dealers"] / m["k"],
                    dealers=m["dealers"] - (m["k"] == 1 and s.g is None))

    def attempt(s, r, r2, top, low, masks):
        n, ev, sg, deal = s.f + 1, 0, 0, 0
        if top == "binary":
            t = column_shows([n + 2, n + 1, n + 1, n + 1]) + 4 * (s.k > 1)      # packed outputs are unpacked
            sh, mk, deal = low + t, masks + t, n * 4 * s.rnd
            st, ev = s._masks(mk) + n * 4 * s._own(), 4 * (s.w * s.tq + s.w - 1) / (s.M - s.f) if s.k > 1 and s.g else 0
        elif s.g is None:                                            # a joint dither: four bits a seed
            sh, mk = low + 4, masks - 1
            st = s._masks(mk + 4 + 4 * (s.k > 1)) + s.keys * 20
        else:                                                        # dithers of the openers, under a hash of 64 bytes
            sh, mk, ev, sg = low + 4, masks - 1, s._lift(4), 1 / 3
            st = s._masks(mk + 12)
        return dict(show=sh, masks=mk, deal=deal, every=ev, signer=r + sg, down=r2 + (deal / s.M + ev) * (s.g - 1 if s.g else 1), stream=st, cut=16, rows=sh, leaves=0, dealers=0)

    def nonce(s, b, m):
        n = s.f + 1
        sh, (deal, every, st, dn) = shows(m, b + 3, (n, n, n), s.exact) + (0 if s.exact else 2 * n), s._deal(m, b, 3)
        return dict(show=sh + 3 * (s.d + 1) / s.win, masks=sh, deal=deal + n * 3 * s.rnd, every=every, signer=0, down=dn, stream=st + n * 3 * s._own() + s._masks(sh),
                    cut=cut(m["weight"], b), rows=sh + 2 * m["dealers"] / m["k"], leaves=23 * m["dealers"] / m["k"], dealers=m["dealers"] - (m["k"] == 1 and s.g is None))

    def opening(s, bits): return bits * min(s.u + 1, s.T) / s.T      # from a signer, in blocks of f + 1 openers
    def tags(s): return s.T - s.f < (s.u if s.g is None else s.f) + 1
    def _pair(s, top): return E * (5 if top == "ring" else 2)        # one element for residues, and one for the top

    def check(s, top):
        """Bytes from a signer, and rounds, for the check before a release. Tags ride on the last opening."""
        late = int(top == "ring" and s.g is not None)                    # dithers that were not shared open last
        return (s._pair(top) * (s.T - 1) + 48 * late, late) if s.tags() else ((64 + 32 * late) * (s.T - 1) + s._pair(top) + 48 * late, 2 + late)

    def tags_ahead(s, top):
        """Bytes from a preparer for the tags of one attempt."""
        return s._pair(top) * s.T * ((2 * s.u + 1) / s.M + s.tq / (s.M - s.f)) if s.tags() else 0

    def batch(s, rows, leaves, ring=0, key_tags=0):
        """Bytes sent and received for the check, the links and the echoes of a batch, and its stream in bits."""
        inside = s.g is not None or s.k > 1
        a, el, per = (4, 32 * s.w, 3 * s.k) if inside else (16, E, 1)      # chunks of a fold, bytes of an element, rows in a wire
        share = s.win / s.M + s.mask * per / s.w
        fold = ((2 * a - 2) * ceil(log(max(rows / per, a), a)) + 12) * el * share + (3 * el if inside else 0)
        if ring:
            fold += (6 * ceil(log(max(ring / (per if s.k > 1 else 1), 4), 4)) + 12) * (el if s.k > 1 else E) * 4 * share
        n = ceil(log2(leaves / s.M + 600))
        link = (n * n + n + 7 + 2 * ceil(log2(n))) * E * s.wit + 9 * 66 / 8 * s.wit + s.M * 8 * E
        echo, keyt = 64 + (6 if s.g else 4) * 32 * (s.M - 1) + 4 * E, s.T * 256 * key_tags * 23 / 8 * (1 + s.mask * 3)
        st = 8 * (fold + 2 * keyt) * (s.elt * 2 if s.g else s.keys) + 8 * link * s.M * (s.elt if s.g else s.known)
        return dict(sent=fold + link + echo + keyt, down=fold + s.M * link * (1.5 / s.wit if s.g else 1) + echo + keyt / s.T, stream=st)

    def total(s, items, online=0.0, batch=None, per=1.0):
        """items: (load, count, coefficients). Gives kB from the busiest party, kB received and core-seconds."""
        part = lambda key: sum(l[key] * c * n for l, c, n in items)
        fixed = lambda key: batch[key] * per if batch else 0
        sh, sg = part("show") * s.show / 8, part("signer") / 8 + online
        pool = s.win * sh + part("deal") / 8
        cap = sh + sum(l["deal"] * c * n / l["dealers"] for l, c, n in items if l["dealers"]) / 8      # the most that a helper can take
        up = part("every") / 8 + part("masks") * s.mask / 8 + fixed("sent") + max((pool + s.T * sg) / s.M, sg + max(pool - (s.M - s.T) * cap, 0) / s.T)
        down = (part("show") + part("down") + part("masks") * s.rd / (s.M - s.f)) / 8 + fixed("down") + online
        return up / 1e3, down / 1e3, (part("stream") + fixed("stream")) / AES + part("rows") * 15e-9 / s.k + part("leaves") * 62e-9
