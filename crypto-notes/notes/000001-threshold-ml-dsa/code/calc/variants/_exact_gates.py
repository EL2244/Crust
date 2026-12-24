"""Binary circuits of the exact signer on seeds (proofs/yedoma.md), run in the clear on many cases at once.

A wire is (value, round). The value is an integer with one bit for each case, or the constant 0 or 1 as a string. A kept or opened place
is a sum of products plus a wire, and costs one bit. Sums are free. Circuit.count holds places and products by part.
"""
import heapq
import json
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path

Q, P = 8380417, 1021
ZERO, ONE = ("0", 0), ("1", 0)
MATRICES = [json.loads(x) for x in (Path(__file__).resolve().parent / "_cores_matrices.txt").read_text().splitlines()]


class Circuit:
    def __init__(s, cases, fault=None):
        s.all, s.count, s.part, s.fault = (1 << cases) - 1, Counter(), "", fault

    def val(s, w): return 0 if w[0] == "0" else s.all if w[0] == "1" else w[0]

    def xor(s, *ws):
        v, r, flip, live = 0, 0, False, False
        for w in ws:
            if w[0] == "1": flip = not flip
            elif w[0] != "0": v, r, live = v ^ w[0], max(r, w[1]), True
        return ((v ^ s.all if flip else v), r) if live else (ONE if flip else ZERO)

    def no(s, w): return s.xor(w, ONE)

    def place(s, pairs, lin=(), kind="kept"):
        """One place. Products with a constant are linear, and a place with no product left is free unless it opens."""
        lin, v, r, n = list(lin), 0, 0, 0
        for a, b in pairs:
            if a[0] == "0" or b[0] == "0": continue
            if a[0] == "1" or b[0] == "1": lin.append(b if a[0] == "1" else a); continue
            v, r, n = v ^ (a[0] & b[0]), max(r, a[1], b[1]), n + 1
        w = s.xor(*lin)
        if n == 0 and kind == "kept": return w
        s.count[s.part, kind if kind == "kept" else "open2" if n else "open1"] += 1
        s.count[s.part, "products"] += n
        return v ^ s.val(w), max(r, w[1]) + 1

    def mul(s, a, b): return s.place([(a, b)])
    def show(s, w): return s.place([], [w], "open")

    def every(s, ws):
        """The product of all wires, earliest first."""
        h = [(w[1], i, w) for i, w in enumerate(ws)]; heapq.heapify(h); i = len(ws)
        while len(h) > 1:
            w = s.mul(heapq.heappop(h)[2], heapq.heappop(h)[2]); heapq.heappush(h, (w[1], i, w)); i += 1
        return h[0][2] if h else ONE

    def equal(s, ws): return s.every([s.xor(a, b, ONE) for a, b in zip(ws, ws[1:])])

    def add(s, cols, width, whole=False, spill=False):
        """Adds cols[i] at weight 2^i modulo 2^width. The carry into the top digit is one place for its whole column."""
        cols = [[w for w in (cols[i] if i < len(cols) else []) if w[0] != "0"] for i in range(width)] + [[]]
        out, k = [], 0
        for i in range(width):
            ones = sum(w[0] == "1" for w in cols[i]); cols[i + 1] += [ONE] * (ones // 2)
            live = [w for w in cols[i] if w[0] != "1"]
            if i == width - 1 and not spill:
                assert not whole or len(live) + (ones & 1) <= 2          # whole: one carry reaches the top digit
                out.append(s.xor(*live, *[ONE] * (ones & 1))); break
            if i == width - 2 and len(live) + (ones & 1) > 3 and not whole and not spill:
                ws, run, pairs = sorted(live, key=lambda w: w[1]) + [ONE] * (ones & 1), ZERO, []
                for w in ws: pairs.append((w, run)); run = s.xor(run, w)
                cols[i + 1].append(s.place(pairs)); out.append(run); continue
            h = [(w[1], j, w) for j, w in enumerate(live)]; heapq.heapify(h)
            while len(h) > 2 or (len(h) == 2):
                take = [heapq.heappop(h)[2] for _ in range(min(3, len(h)))]
                if len(take) == 2: take.append(ONE if ones & 1 else ZERO); ones &= ~1
                a, b, c = take
                cols[i + 1].append(s.place([(s.xor(a, c), s.xor(b, c))], [c])); w = s.xor(a, b, c); k += 1
                heapq.heappush(h, (w[1], 10**6 + k, w))
            w = h[0][2] if h else ZERO
            if ones & 1: cols[i + 1].append(w); w = s.no(w)
            out.append(w)
        return (out, cols[width]) if spill else out             # spill: also the carries out of the top, one by one

    def onehot(s, bits, root=ONE):
        """root times [bits = k] for all k, by halves."""
        if not bits: return [root]
        if len(bits) == 1: x = s.mul(root, bits[0]); return [s.xor(root, x), x]
        h = len(bits) // 2
        lo, hi = s.onehot(bits[:h]), s.onehot(bits[h:], root)
        t = [[s.mul(a, b) for a in lo[1:]] for b in hi[1:]]
        rl = [s.mul(root, a) for a in lo[1:]]
        rows = [[s.xor(b, *x)] + x for b, x in zip(hi[1:], t)]
        first = [s.xor(rl[i], *[x[i] for x in t]) for i in range(len(lo) - 1)]
        return [s.xor(hi[0], *first)] + first + [w for x in rows for w in x]


# ---- sums of the dealers' numbers
def network(mat):
    rows = [{i: p[r] for i, (p, _) in enumerate(mat["cols"]) if p[r]} for r in range(mat["k"])]
    steps, new = [], len(mat["cols"])
    while True:
        pairs = Counter()
        for row in rows:
            for a, b in combinations(sorted(row), 2):
                g = gcd(abs(row[a]), abs(row[b])) * (1 if row[a] > 0 else -1)
                pairs[a, b, row[a] // g, row[b] // g] += 1
        if not pairs or max(pairs.values()) < 2: return steps, rows
        (a, b, x, y), _ = max(pairs.items(), key=lambda kv: (kv[1], kv[0]))
        for row in rows:
            if a in row and b in row and row[a] * y == row[b] * x: row[new] = row.pop(a) // x; del row[b]
        steps.append((new, a, x, b, y)); new += 1


def leaders(f): return {"f": f, "k": 1, "dealers": f + 1, "cols": [[[1], f + 1]], "set": True}
def circulant(M, f, s, rs, bins):
    """Line i is x1[i] + X^s prod(1 + a X^e) (x2 + X^r x3 + ...) at i, with indices modulo M. Dealer i holds entry i of each x."""
    p = [int(j == s) for j in range(M)]
    for e, a in bins: p = [p[j] + a * p[(j - e) % M] for j in range(M)]
    cols = [[[int(i == j) for i in range(M)], 1] for j in range(M)] + [[[p[(i - j - r) % M] for i in range(M)], 1] for r in [0] + rs for j in range(M)]
    return {"f": f, "k": M, "dealers": M, "cols": cols, "circ": (s, rs, bins)}
def columns(mat): return [p for p, c in mat["cols"] for _ in range(c)]


def lines(c, mat, numbers, top, extra=None, flips=None, raw=False):
    """numbers[d]: bits of dealer d, a number up to top. Gives for each line (bits, largest value, off) with bits = line + off over the integers.
    extra[s]: further operands (bits, largest value) of line s. flips[s]: the line is taken with the other sign."""
    def scale(n, x):
        bits, hi, off = n
        if abs(x) == 2: bits, hi, off = [ZERO] + bits, 2 * hi, 2 * off
        if x < 0:
            z = abs(x) - 1; full = (1 << len(bits)) - (1 << z)
            bits, hi, off = bits[:z] + [c.no(w) for w in bits[z:]], full, full - off
        return bits, hi, off
    def total(ns):
        if len(ns) == 1: return ns[0]
        hi = sum(n[1] for n in ns); w = hi.bit_length()
        return c.add([[n[0][i] for n in ns if i < len(n[0])] for i in range(w)], w), hi, sum(n[2] for n in ns)
    if "circ" in mat:
        (s, rs, bins), M = mat["circ"], mat["k"]
        x = [(b, top, 0) for b in numbers]
        u = [total([x[M * (1 + i) + (j - r) % M] for i, r in enumerate([0] + rs)]) for j in range(M)]
        for e, a in bins[:-1]: u = [total([u[j], scale(u[(j - e) % M], a)]) for j in range(M)]
        e, a = bins[-1]
        ops = [[x[i], u[(i - s) % M], scale(u[(i - s - e) % M], a)] + [(b, h, 0) for b, h in (extra[i] if extra else [])] for i in range(M)]
        return ops if raw else [total(o) for o in ops]
    node, d = {}, 0
    steps, rows = network(mat)
    used = Counter([a for _, a, _, _, _ in steps] + [b for _, _, _, b, _ in steps] + [i for r in rows for i in r])
    for i, (_, m) in enumerate(mat["cols"]):
        ns = [(numbers[d + j], top, 0) for j in range(m)]; d += m
        node[i] = [total(ns)] if used[i] > 1 else ns          # a column that is read once joins its reader whole
    for new, a, x, b, y in steps: node[new] = [total([scale(n, x) for n in node[a]] + [scale(n, y) for n in node[b]])]
    out = []
    for s, r in enumerate(rows):
        sg = -1 if flips and flips[s] else 1
        ops = [scale(n, sg * v) for i, v in r.items() for n in node[i]] + [(b, h, 0) for b, h in (extra[s] if extra else [])]
        out.append(ops if raw else total(ops))                # raw: the operands of the last addition
    return out


def fold(c, T, width, keep):
    """T - qK + 8191 on 'keep' digits modulo 2^keep, for K = T >> 23; or T - pK + 3 for width 10, where K is at most 19."""
    L, K = (T + [ZERO] * 23)[:width], T[width:]
    if width == 23: X = [[c.no(K[i]) if i < len(K) else ONE] for i in range(13)] + [[k] for k in K]
    else:
        X = [K[i:i + 1] + (K[i - 1:i] if i else []) + [ONE] * (i < 2) for i in range(7)]
    return c.add([L[i:i + 1] + (X[i] if i < len(X) else []) for i in range(keep)], keep)


def nonce(c, T):
    """Bits U of the nonce, the opened top h, and the flag that bits 9 to 19 agree. The place is kept if h is not zero."""
    m = fold(c, T, 23, 21)                                   # twenty kept carries
    c.part = "nonce top"
    L = T[:23]; assert len(T) <= 23 + 7
    d20 = c.show(m[20]); c21 = (L[20][0] & ~d20[0] & c.all, d20[1])      # a carry is linear once the digit below it is public
    d21 = c.show(c.xor(L[21], c21)); c22 = (L[21][0] & ~d21[0] & c.all, d21[1])
    d22 = c.show(c.xor(L[22], c22))
    c.part = "nonce flag"
    return m[:20], [d20, d21, d22], c.equal(m[9 + (c.fault == "flag"):20])


def nonce_first(c, ops):
    """The same from the operands of the last addition. K is read from their top columns, so that one ripple serves."""
    K = sum(n[1] for n in ops) >> 23
    over = lambda c0: [[n[0][i] for n in ops if i < len(n[0])] for i in range(c0, 30)]
    c0 = max(x for x in range(13, 20) if len(ops) * 2**x + 8191 * (K + 1) + 99 <= 2**20 - 8191)
    R, up = c.add(over(c0)[:23 - c0], 23 - c0, spill=True)
    high = over(23); high[0] = high[0] + up                   # each bit above the 23rd returns at weight 2^13 - 1
    X = [[c.no(x) for x in h] for h in high] + [[]] * 6 + high + [[]]
    X[13] = X[13] + [ONE]; k0 = 8192 + sum(len(h) << i for i, h in enumerate(high)); assert k0 < 8192 + 99
    m = c.add([([n[0][i] for n in ops] if i < c0 else [R[i - c0]]) + X[i] for i in range(21)], 21, True)
    c.part = "nonce top"
    d20 = c.show(m[20]); c21 = (R[20 - c0][0] & ~d20[0] & c.all, d20[1])
    d21 = c.show(c.xor(R[21 - c0], c21)); c22 = (R[21 - c0][0] & ~d21[0] & c.all, d21[1])
    d22 = c.show(c.xor(R[22 - c0], c22))
    c.part = "nonce flag"
    return m[:20], [d20, d21, d22], c.equal(m[9 + (c.fault == "flag"):20]), k0      # (h, U) is the residue plus this constant


def rounding(c, T, plus=False):
    """T is the line for x = (q - 1)/2 - 16 w. Gives w1, the flag, and the payload (l4 .. l12, b4, side). plus: T = x + 8191 modulo q, under 2^24."""
    L, K = T[:23], T[23:]
    c.part = "rounding high"
    if plus:
        t = K[0]; H = L[13:]; t0 = ZERO
        eq, sig, H0 = c.equal(H[1:]), H[9], H[0]
        low = [[L[i]] + [c.no(t)] * (i == 0) for i in range(13)]
    else:
        k = max(len(K), 2); assert k <= 6
        lo = c.add([[L[13 + i]] + K[i:i + 1] for i in range(k)], k + 1); c4, U = lo[k], L[13 + k:]
        equ = c.equal(U[1:]); su = U[-1]
        t0 = c.mul(c.mul(equ, c.mul(su, U[0])), c4)
        sig, H0 = lo[k - 1], lo[0]
        d = c.place([(U[0], c4)], [ONE, c4, su, U[0]])
        cons = c.place([(c.xor(ONE, su, U[0]), c.xor(ONE, U[0], c4)), (sig, d)])
        eq = c.mul(c.mul(equ, c.equal(lo[1:k])), cons)
        low = [[L[i], c.no(K[i]) if i < len(K) else ONE] + [c.no(t0 if c.fault != "t0" else ZERO)] * (i == 0) for i in range(13)]
    c.part = "rounding low"
    l = c.add(low, 14)
    beta = c.xor(c.no(t), l[13]) if plus else c.no(l[13])
    if c.fault == "beta": beta = ZERO
    c.part = "rounding flags"
    g = c.place([(H0, beta), (sig, c.xor(beta, H0)), (t0, c.xor(ONE, H0, beta))], [ONE, H0])
    j = c.mul(sig, c.xor(H0, beta)); near = c.mul(eq, g); z = c.mul(near, j)
    if c.fault == "wrap": z = ZERO
    w1, b = [], z
    for i in range(4): w1.append(c.xor(l[i], b)); b = c.mul(b, c.no(l[i]))
    return w1, near, l[4:13] + [b, c.xor(sig, j)]


# ---- sorting flagged places into slots
def conv(c, a, b, cap):
    """One-hot of a sum of two counts, up to cap."""
    if len(a) == 1 and a[0] is ONE: return b[:cap + 1]
    return [c.place([(a[i], b[s - i]) for i in range(len(a)) if 0 <= s - i < len(b)]) for s in range(min(cap, len(a) + len(b) - 2) + 1)]


def upto(c, a, r): return c.xor(*a[:r + 1])                   # [count <= r]
def sym(c, a, b, cap):                                        # elementary symmetric forms of two lists joined
    return [c.place([(a[i], b[s - i]) for i in range(len(a)) if 0 <= s - i < len(b)]) for s in range(min(cap, len(a) + len(b) - 2) + 1)]
def hot(c, e): return [c.xor(*[e[r] for r in range(k, len(e)) if (r & k) == k]) for k in range(len(e))]      # C(r, k) is odd iff k lies in r


def pick(c, f, rho, nu, cap):
    """One-hot of the flagged place of rank rho among the flags f (8 or 16 of them, at most cap set)."""
    four = lambda g: sym(c, sym(c, [ONE, g[0]], [ONE, g[1]], 2), sym(c, [ONE, g[2]], [ONE, g[3]], 2), 4)
    n, e, pre = len(f) // 4, [ONE], [[ONE]]
    for u in range(n - 1): e = sym(c, e, four(f[4 * u:4 * u + 4]), cap) if u else four(f[:4]); pre.append(hot(c, e))
    sel = [c.place([(rho[r], c.xor(upto(c, pre[u], r), upto(c, pre[u + 1], r))) for r in range(len(rho))]) for u in range(n - 1)]
    sel.append(c.xor(nu, *sel))
    star = [c.place([(sel[u], pre[u][s]) for u in range(n) if s < len(pre[u])]) for s in range(1, min(len(rho), len(pre[-1])))]
    star = [c.xor(nu, *star)] + star
    res = [c.place([(star[s], rho[s + r]) for s in range(len(star)) if s + r < len(rho)]) for r in range(1, 4)]
    res = [c.xor(nu, *res)] + res
    g = [c.place([(sel[u], f[4 * u + t]) for u in range(n)]) for t in range(3)]
    e2 = sym(c, [ONE, g[0]], [ONE, g[1]], 2); pre = [[ONE], hot(c, [ONE, g[0]]), hot(c, e2), hot(c, sym(c, e2, [ONE, g[2]], 3))]
    last = [c.place([(res[r], c.xor(upto(c, pre[t], r), upto(c, pre[t + 1], r))) for r in range(4)]) for t in range(3)]
    last.append(c.xor(nu, *last))
    t = [[c.mul(a, b) for b in last[1:]] for a in sel[1:]]
    top = [c.xor(last[i + 1], *[x[i] for x in t]) for i in range(3)]
    return [c.xor(sel[0], *top)] + top + [w for a, x in zip(sel[1:], t) for w in [c.xor(a, *x)] + x]


def sort(c, flags, payload, J, g, fan, caps, late=None):
    """flags in blocks of g, joined by fan[0], fan[1], ... up to the whole. caps[0] bounds a block, caps[i] a node of level i, J the whole,
    and late[k] the first k + 1 nodes under the root. Gives ok, and for each slot nu, the bits of its place and its payload."""
    c.part = "sort counts"
    level = []
    for b in range(len(flags) // g):
        bits = c.add([flags[g * b:g * b + g]], g.bit_length())
        e = [ONE]                                             # the symmetric form of degree r is the product of the digits of the count that r holds
        for r in range(1, g + 1): i = r.bit_length() - 1; e.append(c.mul(bits[i], e[r - (1 << i)]))
        if c.fault == "overflow": e[g] = ZERO
        row = hot(c, e)[:caps[0] + 1]
        level.append(row)
    counts, pres = level, []
    c.part = "sort prefixes"
    for i, m in enumerate(fan):
        root, nxt, pre = i == len(fan) - 1, [], []
        for u in range(len(level) // m):
            run = [[ONE]]
            for k, x in enumerate(level[m * u:m * u + m]): run.append(conv(c, run[-1], x, (late[k] if late else J) if root else caps[i + 1]))
            pre.append(run); nxt.append(run[-1])
        pres.append(pre); level = nxt
    total = level[0]; ok = c.xor(*total)                      # 0 at an overflow of any cap; it never opens
    c.part = "sort offsets"
    off, span = [[ONE]], [J - 1]
    for i in reversed(range(len(fan))):
        root, new, sp = i == len(fan) - 1, [], []
        for u, o in enumerate(off):
            for k in range(fan[i]):
                cap = min(J - 1, late[k]) if root and late else span[u]
                new.append(o if k == 0 else conv(c, o, pres[i][u][k], cap)); sp.append(cap)
        off, span = new, sp
    off.append(total)
    more = [[c.xor(*x[r + 1:]) for r in range(caps[0])] for x in counts]      # [count > r]
    slots = []
    for j in range(J):
        c.part = "slot place"
        nu = c.xor(*total[j + 1:])
        sel = [c.xor(upto(c, off[b], j), upto(c, off[b + 1], j)) for b in range(len(counts))]
        rho = [c.place([(off[b][j - r], more[b][r]) for b in range(len(counts)) if j - r < len(off[b])]) for r in range(1, min(caps[0], j + 1))]
        rho = [c.xor(nu, *rho)] + rho
        one = pick(c, [c.place([(sel[b], flags[g * b + t]) for b in range(len(counts))]) for t in range(g)], rho, nu, caps[0])
        place = [c.xor(*[one[t] for t in range(g) if t >> i & 1]) for i in range(g.bit_length() - 1)]
        place += [c.xor(*[sel[b] for b in range(len(counts)) if b >> i & 1]) for i in range((len(counts) - 1).bit_length())]
        c.part = "slot payload"
        got = [c.place([(one[t], c.place([(sel[b], payload[g * b + t][i]) for b in range(len(counts))])) for t in range(g)]) for i in range(len(payload[0]))]
        slots.append((nu, place, got))
    return ok, slots


def trim(c, nu, low, side, b4=ZERO, ok=ONE):
    """low: nine bits. A = 512 (1 - side) + low - b4. Gives nu [A > 2, not lone] and lone, both zero at an overflow, where nu is zero."""
    c.part = "slot trim"
    z = c.every([c.no(x) for x in low[2:]] + [ok]); pp = c.mul(low[0], low[1])
    cut = c.mul(z, c.mul(side, c.no(pp))) if c.fault != "trim" else ZERO
    lone = c.mul(z, c.mul(b4, c.xor(ONE, low[0], low[1], pp))) if c.fault != "lone" else ZERO
    return c.xor(nu, cut, lone), lone


def tables(c, eta, root):
    """One-hot vectors of eta < 1088: its low five bits, and root times the rest."""
    c.part = "slot tables"
    lo, hi = c.onehot(eta[:5]), c.onehot(eta[5:10], root)
    x = c.mul(root, eta[10]); y = c.mul(x, eta[5])
    return lo, [c.xor(hi[0], x, y), c.xor(hi[1], y)] + hi[2:] + [c.xor(x, y), y]


def digit(c, T, bits):
    """A uniform digit in bits and modulo p. The top four bits open first, and the place is kept if they are not zero."""
    m = fold(c, T, 10, 10); c.part = "digit top"
    top = [c.show(x) for x in m[6:]]; t = max(x[1] for x in top)
    return m[:bits], [c.show((x[0], max(x[1], t))) for x in m[bits:6]] + top


# ---- counts
from functools import lru_cache
from math import comb, log2
CODES = {(3, 1): leaders(1), (5, 2): leaders(2), (7, 3): leaders(3), (9, 4): circulant(9, 4, 8, [], [(6, 1), (2, 1)]),
         (13, 6): next(m for m in MATRICES if (m["f"], m["k"], m["dealers"]) == (6, 4, 13)), (17, 8): circulant(17, 8, 15, [16], [(4, -1), (6, -1)]),
         (11, 5): circulant(11, 5, 1, [], [(1, 1), (1, 1), (3, 1)]), (15, 7): circulant(15, 7, 2, [3], [(1, 1), (2, -1)]), (21, 8): circulant(21, 8, 8, [], [(1, -1), (5, -1), (9, 1)]),
         (25, 8): circulant(25, 8, 23, [], [(5, 1), (18, -1), (6, -1)]), (25, 12): circulant(25, 12, 15, [10], [(23, 1), (16, 1), (22, 1)])}
CODES_P = dict(CODES)                                         # modulo p a line with the payload must stay under 20 * 1024
KEEP_Q, KEEP_P = 7 * 2**20 / Q, 960 / P
NEAR = {"w": 631 / 523383, "y": 631 / 1048183}                # chance of a flag at a place that passes


def tally(c, per=1):
    out = Counter()
    for (_, kind), v in c.count.items(): out[kind] += v / per
    return out
def fresh(mat, width, r=1): return [[(0, r)] * width for _ in columns(mat)]
def entered(mat): return (len(columns(mat)) - bool(mat.get("set"))) / mat["k"]      # numbers that dealers enter, for one line


@lru_cache(None)
def place_counts(M, f):
    """For one place of a nonce (kept ones pay for dropped ones), of a rounding, and for one digit or mask modulo p. Rounds count from the inputs at round 1."""
    m, mp, out = CODES[M, f], CODES_P[M, f], {}
    best = None
    for first in (False, True):
        c = Circuit(1)
        for x in lines(c, m, fresh(m, 23), 2**23 - 1, raw=first):
            c.part = ""; U, h, near = nonce_first(c, x)[:3] if first else nonce(c, x[0] + [ZERO] * (24 - len(x[0])))
        t = tally(c, m["k"]); t["kept"] -= 9; t["products"] -= 9
        if best is None or t["kept"] < best[0]["kept"]: best = t, first, h[2][1], near[1]
    t = Counter({k: v / KEEP_Q for k, v in best[0].items()}); t["kept"] += 9; t["products"] += 9; t["in_q"] = 23 * entered(m) / KEEP_Q
    out["nonce"] = dict(t, first=best[1], top=best[2], flag=max(best[3], best[2]))
    c = Circuit(1); late = m["k"] if not m.get("set") else len(columns(m))      # the numbers that absorb D' come at round 1, and all others are long there; leaders open no D'
    num = [[(0, 1 if (i < late or (m.get("set") and i == len(columns(m)) - 1) or "circ" not in m and not m.get("set")) else -99)] * 23 for i in range(len(columns(m)))]
    for T, _, _ in lines(c, m, num, 2**23 - 1): c.part = ""; w1, near, pay = rounding(c, T + [ZERO] * (24 - len(T)), (M, f) == (3, 1)); c.part = ""
    out["rounding"] = dict(tally(c, m["k"]), in_q=23 * entered(m), open_q=int(not m.get("set")), flag=near[1], last=max(w[1] for w in w1 + pay))
    for bits in (3, 4, 5, 6):
        c = Circuit(1)
        for T, _, _ in lines(c, mp, fresh(mp, 10), 1023): c.part = ""; d, h = digit(c, T + [ZERO] * (10 - len(T)), bits); c.part = ""
        t = tally(c, mp["k"]); t["open1"] -= 6 - bits
        t = Counter({k: v / KEEP_P for k, v in t.items()}); t["open1"] += 6 - bits
        out["digit", bits] = dict(t, in_p=10 * entered(mp) / KEEP_P, prod_p=2**bits - 2, last=max(x[1] for x in h) + bits)
    for kind in "wy":
        c = Circuit(1); pay = [(0, 0)] * 9
        root, lone = trim(c, (0, 0), pay, (0, 0), (0, 0) if kind == "w" else ZERO, (0, 0)); one = tally(c); c.count.clear(); c.part = ""
        ex = [[(pay + [(0, 0)], 1023)] + [([(0, 0)], 1)] * (kind == "w")] * mp["k"]
        for T, hi, _ in lines(c, mp, fresh(mp, 10, -99), 1023, ex):
            assert hi >> 10 <= 19
            c.part = ""; lo, hi = tables(c, fold(c, T, 10, 11), root); c.part = ""
        out["mask", kind] = dict(tally(c, mp["k"]) + one, in_p=10 * entered(mp), last=max(x[1] for x in lo + hi))
    return out


def tail(n, p, c): return sum(comb(n, k) * p**k * (1 - p)**(n - k) for k in range(c + 1, min(n, c + 60) + 1))
def caps_for(n, kind, J, g, fan, bits):
    """Least caps at which each level overflows with chance under 2^-bits in an attempt that passes."""
    least = lambda size, nodes: next(c for c in range(size + 1) if nodes * tail(size, NEAR[kind], c) <= 2.0**-bits)
    caps, size = [], g
    for m in fan: caps.append(min(least(size, n // size), J)); size *= m
    part = n // fan[-1]
    return caps, [min(least(part * (k + 1), fan[-1]), J) for k in range(fan[-1] - 1)] + [J]
FANS = {1536: [(16, (4, 4, 6)), (16, (2, 2, 4, 6)), (8, (2, 4, 4, 6)), (8, (4, 4, 2, 6)), (8, (2, 2, 2, 4, 6)), (8, (2, 2, 4, 4, 3))], 1280: [(16, (4, 4, 5)), (16, (2, 2, 4, 5)), (8, (2, 4, 4, 5)), (8, (2, 2, 2, 4, 5))],
        768: [(16, (4, 4, 3)), (16, (2, 2, 4, 3)), (8, (2, 4, 4, 3)), (8, (4, 4, 6)), (8, (2, 2, 2, 4, 3))], 512: [(16, (4, 4, 2)), (16, (2, 4, 4)), (8, (4, 4, 4)), (8, (2, 4, 4, 2)), (8, (2, 2, 4, 4))]}


@lru_cache(None)
def sort_counts(n, J, bits=77):
    """The cheapest listed layout for n places and J slots. Products of one gather join, so 'rows' counts them once for each block."""
    kind, best = "w" if n == 1536 else "y", None
    for g, fan in FANS[n]:
        caps, late = caps_for(n, kind, J, g, fan, bits); c, width = Circuit(1), 11 if kind == "w" else 10
        ok, slots = sort(c, [(0, 0)] * n, [[(0, 0)] * width] * n, J, g, list(fan), caps, late); t = tally(c)
        t["rows"] = t["products"] - (J * g * (width + 1) - 2) * (n // g)
        x = dict(t, g=g, fan=fan, caps=caps, late=late, last=max(w[1] for s in slots for w in s[2]), parts={k[0]: v for k, v in c.count.items() if k[1] == "kept"})
        if best is None or x["kept"] < best["kept"]: best = x
    return best


DIGITS = {1536: (6, 5), 1280: (6, 5), 768: (5, 5), 512: (5, 4)}      # the first digit is contracted first; it leaves n / 2^bits values
def part_counts(M, f, n, J, bits=77, digits=None):
    """One part of n places with J slots: sorting, digits with their powers, the opened link of place and digits, and one set of masks with tables."""
    pc, s, d = place_counts(M, f), sort_counts(n, J, bits), digits or DIGITS[n]
    keys = ("kept", "open1", "open2", "products", "in_p", "prod_p")
    slot = Counter()
    for b in d: slot.update({k: pc["digit", b].get(k, 0) for k in keys})
    slot["open1"] += sum(d)
    mask = pc["mask", "w" if n == 1536 else "y"]
    return dict(sort=dict(kept=s["kept"], products=s["products"], rows=s["rows"]), fetch={k: J * v for k, v in slot.items()},
                masks={k: J * mask.get(k, 0) for k in keys}, rounds=s["last"] + mask["last"], first_level=n >> d[0])


def key_counts(M, f):
    """Key generation, for one coefficient: two trits from cubes modulo q, bits for five at a time, and the residue modulo p."""
    m, mp = CODES[M, f], CODES_P[M, f]; c = Circuit(1)
    for T, _, _ in lines(c, m, fresh(m, 23), 2**23 - 1): fold(c, T + [ZERO] * (24 - len(T)), 23, 20)
    t = Counter({k: v / 5 for k, v in tally(c, m["k"]).items()}); c = Circuit(1)
    for T, _, _ in lines(c, mp, fresh(mp, 10), 1023, [[([(0, 1)] * 4, 15)]] * mp["k"]): c.part = ""; digit(c, T + [ZERO] * (10 - len(T)), 0)
    t.update(tally(c, mp["k"])); t.update(prod_q=4, open_q=0.2, in_q=23 * entered(m) / 5, in_p=10 * entered(mp))
    return {k: (v - 6) / KEEP_P + 6 if k == "open1" else v / KEEP_P for k, v in t.items()}      # the six low digits open on kept lines only
