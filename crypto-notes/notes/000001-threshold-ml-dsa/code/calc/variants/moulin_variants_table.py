"""Tables, circuits and errors for the variants of Serac (proofs/serac-variants.md).

Run:  python3 moulin_variants_table.py   (about two minutes)

Section 1 deals masses to rows, section 2 runs the circuits on random bits and counts gates and rounds, section 3 bounds the tail of
the short coin, section 4 runs Lemma 4 of the main file on the table cut to 54 leading bits, and section 5 sums the errors of the test.
"""
from pathlib import Path

src = (Path(__file__).resolve().parent / "moulin_cores_table.py").read_text()
exec(src.split('print("1. The key test')[0])
exec("def sums" + src.split("def sums")[1].split('print("\\n3.')[0])
rng = np.random.default_rng(3)


def deal(mass, bits, cells=16):
    """Rows 1 to bits and a last row, each a list of cells. A cell of row G has the mass 2^(bits - G), and a cell of the last row 1."""
    left, rows = list(mass), {}
    for level in range(bits):
        n = [v & 1 for v in left]
        spare = cells * (1 + (level == 0)) - sum(n)
        if spare < 0 or spare % 2:
            return None
        for i in sorted((i for i in range(1, len(n)) if left[i] >> 1 & 1), key=lambda i: left[i])[:spare // 2]:      # a pair clears the next bit
            n[i], spare = n[i] + 2, spare - 2
        while spare:
            i = max(range(len(n)), key=lambda i: left[i] - n[i])
            if left[i] - n[i] < 2:
                return None
            n[i], spare = n[i] + 2, spare - 2
        names = [i for i, x in enumerate(n) for _ in range(x)]
        rows[bits - level] = names[:cells]
        if level == 0:
            rows[bits + 1] = names[cells:]
        left = [(a - b) // 2 for a, b in zip(left, n)]
    return None if any(left) else rows


back = lambda rows, bits, count: [sum(r.count(i) << max(bits - G, 0) for G, r in rows.items()) for i in range(count)]
cut = lambda m, s: (lambda t: [t[0] + sum(m) - sum(t)] + t[1:])([v >> max(v.bit_length() - s, 0) << max(v.bit_length() - s, 0) for v in m])
full = table(60)[0]
short = cut(full, 54)
ROWS = deal(short, 61)
print("1. Rows")
check("masses with 54 leading bits go exactly to 62 rows of 16 cells, and lie under the masses of the main file off 0", ROWS and back(ROWS, 61, 32) == short and all(a <= b for a, b in zip(short[1:], full[1:])))
check("controls: 55 leading bits and the full masses find no dealing by this rule, and neither do rows of 8 cells at 30 bits", not deal(cut(full, 55), 61) and not deal(full, 61) and not deal(cut(full, 30), 62, 8))
print("   the remainder at 0 is 2^%.1f" % log2((short[0] - full[0]) / 2 ** 65 + table(60)[1]))


class Wire:
    gates = 0

    def __init__(s, v, r=0): s.v, s.r = v, r
    def __add__(s, o): return Wire(s.v ^ o.v, max(s.r, o.r)) if isinstance(o, Wire) else Wire(s.v ^ o, s.r)


def keep(pairs, linear=None):
    """One kept place: a sum of products and a wire. It costs one gate and stands one round after its latest factor."""
    Wire.gates += 1
    v, r = (linear.v, linear.r) if linear else (0, 0)
    for a, b in pairs:
        v, r = v ^ (a.v & b.v), max(r, a.r, b.r)
    return Wire(v, r + 1)


def monomials(x):
    """All products of the bits x, by halves: 11 gates in two rounds for four bits, 57 in three for six."""
    m = {0: Wire(np.ones_like(x[0].v))} | {1 << i: w for i, w in enumerate(x)}
    for s in sorted(range(1 << len(x)), key=int.bit_count):
        if s not in m:
            ones = [1 << i for i in range(len(x)) if s >> i & 1]
            low = sum(ones[:len(ones) // 2])
            m[s] = keep([(m[low], m[s - low])])
    return m


def anf(f):
    f = list(f)
    for i in range(4):
        f = [v ^ f[j ^ 1 << i] if j >> i & 1 else v for j, v in enumerate(f)]
    return f


def xor(ws, zero):
    for w in ws:
        zero = zero + w
    return zero


def first_one(d, blocks, out):
    """out(G): for row G, a list of wires. Gives the wires of the row at the first 1 of d, as pairs for a last place."""
    size, at, zero, parts, ends = [len(d) // blocks + (i < len(d) % blocks) for i in range(blocks)], 0, Wire(np.zeros_like(d[0].v)), [], []
    for b, n in enumerate(size):
        pre = [zero + 1, d[at] + 1]
        for i in range(1, n):
            pre.append(keep([(pre[-1], d[at + i] + 1)]))
        pairs = [(pre[i] + pre[i + 1], out(at + i + 1)) for i in range(n)] + ([(pre[n], out(at + n + 1))] if b == blocks - 1 else [])
        parts.append(pairs); ends.append(pre[n]); at += n
    before = [None, ends[0]]
    for b in range(2, blocks):
        before.append(keep([(before[-1], ends[b - 1])]))
    return parts, before, zero


def draw(rows, bits, outs, blocks, count, extra=None):
    """A value from rows of 16 cells: its bits, and the value read off directly."""
    d, x = [Wire(rng.integers(0, 2, count, dtype=np.uint8)) for _ in range(bits)], [Wire(rng.integers(0, 2, count, dtype=np.uint8)) for _ in range(4)]
    for w in d[:rng.integers(0, bits)]:      # half of the samples start with a run of zeros, so that deep rows are met
        w.v[:count // 2] = 0
    m = monomials(x)
    parts, before, zero = first_one(d, blocks, lambda G: [xor((m[s] for s, c in enumerate(anf([v >> i & 1 for v in rows[G]])) if c), zero_of(d)) for i in range(outs)])
    res = [keep([(h, f[i]) for h, f in parts[0]] + [(before[b], keep([(h, f[i]) for h, f in parts[b]])) for b in range(1, blocks)], extra) for i in range(outs)]
    D, cell = np.array([w.v for w in d]), sum(w.v.astype(int) << i for i, w in enumerate(x))
    G = np.where(D.any(0), D.argmax(0) + 1, bits + 1)
    return res, np.array([rows[g] for g in range(1, bits + 2)])[G - 1, cell]


zero_of = lambda d: Wire(np.zeros_like(d[0].v))
print("\n2. Circuits. A place of a nonce, with the 61 bits in 1 to 5 blocks: gates, and rounds with the place for u")
for blocks in range(1, 6):
    good = True
    for _ in range(12):
        Wire.gates, s = 0, Wire(rng.integers(0, 2, 4000, dtype=np.uint8))
        res, true = draw(ROWS, 61, 5, blocks, 4000, s)
        good &= bool((sum((w.v ^ s.v).astype(int) << i for i, w in enumerate(res)) == true).all())
    check(f"{blocks}: {Wire.gates} gates, {max(w.r for w in res) + 1} rounds; the outputs are the magnitudes of the rows", good)
BITS, TOP, q41 = {4: 26, 5: 30, 6: 34, 7: 38, 8: 42, 9: 46}, 46, 2 ** 41


def coin_rows(L, bits=BITS, top=TOP):
    u, out = mpf(L) / q41, {}
    for g in range(10):
        t, w = bits.get(g, 0), [mexp(-mpf(L) / q41 * j * 16 ** g) for j in range(16)]
        n = [int(x / sum(w) * 2 ** (t + 4) + 0.5) for x in w]
        n[0] += 2 ** (t + 4) - sum(n)
        out[g] = (n, [x / sum(w) for x in w], t)
    return out, int(mexp(-u * 2 ** 40) * 2 ** top + 0.5)


def kit(L, count, ring, size=12):
    """The cell of o = rho + E. ring False: rho is a public reply of round 2 plus 41 bits. ring True: rho is 41 bits."""
    Wire.gates, (digits, thr), bit = 0, coin_rows(L), lambda: Wire(rng.integers(0, 2, count, dtype=np.uint8))
    E, val = [], np.zeros(count, dtype=object)
    for g in range(10):
        n, _, t = digits[g]
        res, true = draw(deal(n, t), t, 4, -(-t // size), count) if t else (lambda w: (w, sum(x.v.astype(int) << i for i, x in enumerate(w))))([bit() for _ in range(4)])
        E, val = E + res, val + true.astype(object) * 16 ** g
    d = [bit() for _ in range(TOP)]
    parts, before, zero = first_one(d, -(-TOP // size), lambda G: G <= TOP and thr >> (TOP - G) & 1)
    own = [xor((h for h, f in p if f), zero) for p in parts]
    top = keep([(before[b], own[b]) for b in range(1, len(parts))], own[0])
    D = np.array([w.v for w in d])
    on = np.array([g <= TOP and thr >> (TOP - g) & 1 for g in np.where(D.any(0), D.argmax(0) + 1, TOP + 1)], dtype=object)
    val = np.where(on == 1, val % 2 ** 29 + 2 ** 40, val)
    E = E[:29] + [keep([(w, top + 1)]) for w in E[29:]] + [top]
    beta = [bit() for _ in range(41)]
    val = val + sum(w.v.astype(object) << i for i, w in enumerate(beta))
    if ring:
        x, y = beta, E
    else:      # one layer: the reply is public, so a carry is one product with public factors
        a = [Wire(bit().v, 2) for _ in range(41)]
        val = val + sum(w.v.astype(object) << i for i, w in enumerate(a))
        x, y = [p + r + s for p, r, s in zip(a, beta, E)], [None] + [keep([(r, s)], Wire(p.v & (r.v ^ s.v), max(p.r, r.r, s.r))) for p, r, s in zip(a[:40], beta, E)]
    gp = [(keep([(p, r)]), p + r) if r else (zero, p) for p, r in zip(x[:40], y)] + [(None, x[40] + y[40])]
    join = lambda hi, lo, last: (keep([(hi[1], lo[0])], hi[0]), None if last else keep([(hi[1], lo[1])]))
    def tree(lo, hi):
        if hi - lo == 1:
            return gp[lo]
        mid = hi - (hi - lo) // 2 if lo else hi - 2 ** ((hi - lo - 1).bit_length() - 1) // 2 * (1 + (hi > 32)) if hi > 2 else 1
        return join(tree(mid, hi), tree(lo, mid), lo == 0)
    carry, run = [tree(0, 35)[0]], gp[35]
    for i in range(36, 41):
        carry.append(keep([(run[1], carry[0])], run[0]))
        run = join(gp[i], run, False) if i < 40 else None
    six = [gp[35 + i][1] + carry[i] for i in range(6)]
    m = monomials(six)
    return bool((sum(w.v.astype(object) << i for i, w in enumerate(six)) == val % q41 >> 35).all()), Wire.gates, max(w.r for w in m.values())


CIRCLE = {k: 2 ** 17 / (SIG2 * k * q / 2 ** 17) for k in (320, 384, 480)}
for ring in (False, True):
    runs = [kit(L, 3000, ring) for L in CIRCLE.values() for _ in range(4)]
    check(f"a kit, {'with the number in a ring' if ring else 'with the prime'}: {runs[0][1]} gates, {runs[0][2]} rounds; the top six bits are those of the sum", all(r[0] for r in runs))


def tail(L, bits=BITS, top=TOP):
    """A bound on the relative error of each tail: half the distance of a digit, times twice the largest mass of the digits above it."""
    digits, thr = coin_rows(L, bits, top)
    most = {g: max(max(n) / mpf(2) ** (t + 4), max(w)) for g, (n, w, t) in digits.items()}
    err = abs(thr / mpf(2) ** top - mexp(-mpf(L) / 2))
    for g, (n, w, t) in digits.items():
        err += sum(abs(a / mpf(2) ** (t + 4) - b) for a, b in zip(n, w)) / 2 * min(1, 2 * mp.fprod(most[h] for h in range(g + 1, 10)))
    return float(err / mexp(-mpf(L) / 2))


def seen(L, bits=BITS, top=TOP):
    """The largest relative error of a tail at 3,000 points."""
    (digits, thr), worst = coin_rows(L, bits, top), mpf(0)
    for y in [int(v) for v in rng.integers(1, 2 ** 40, 3000)]:
        over, same = mpf(0), mpf(1)
        for g in range(9, -1, -1):
            n, _, t = digits[g]
            j = y >> 4 * g & 15
            over, same = over + same * sum(n[j + 1:]) / mpf(2) ** (t + 4), same * n[j] / mpf(2) ** (t + 4)
        p = thr / mpf(2) ** top
        worst = max(worst, abs((p + (1 - p) * (over + same)) * mexp(mpf(L) * y / q41) - 1))
    return float(worst)


print("\n3. The short coin: four fair digits, then 26, 30, 34, 38, 42 and 46 bits, and 46 for the top bit. k: log2 of the bound, and of the largest error seen")
for k, L in CIRCLE.items():
    check(f"{k}: {log2(tail(L)):.1f}, {log2(seen(L)):.1f}; each digit goes exactly to its rows", seen(L) < tail(L) < 2.0 ** -44.6 and all(back(deal(n, t), t, 16) == n for n, _, t in coin_rows(L)[0].values() if t))
worse = {g: t - 10 for g, t in BITS.items()}
check("controls: ten bits less in each digit, or six fair digits, show errors of 2^%.1f and 2^%.1f" % (log2(seen(CIRCLE[320], worse)), log2(seen(CIRCLE[320], {g: t for g, t in BITS.items() if g > 5}))),
      min(seen(CIRCLE[320], worse), seen(CIRCLE[320], {g: t for g, t in BITS.items() if g > 5})) > 2.0 ** -43.2)
print("\n4. Lemma 4 on the table of section 1, over all shifts 1 to 196: k | x with Xi <= a^2 2^-x | log2 |N - 1| | bits lost at 2^-128 and 2^-192 with eps_t = 2^-41.5")
for k, L in CIRCLE.items():
    step = k * q / 2 ** 17
    B = NU / (3 * step)
    row = dict(step=step, lack=2.0 ** -68.7, top=exp(-9.05 * B + 2.0 ** -16), eps={P: 2.0 ** -41.5})
    shifts = [mpf(x) / step for x in range(1, 197)]
    xi, off = sums(row, moments(short, 60, mpf("1.7"), shifts, (2, 1024)), shifts)
    x = -log2(xi[1024] / (1024 * 1023) + xi[2] / 2)
    a, b = (loss(row, {o: o * o * 2.0 ** -81.5 for o in range(64, 1025, 64)}, 2.0 ** -67.4, level)[0] for level in (128, 192))
    check(f"{k} | {x:.1f} | {log2(off):.1f} | {a:.2f}, {b:.2f}", x > 81.5 and off < 2.0 ** -67.4 and b < 0.38)
print("\n5. log2 eps_t at the coin 2^-43.2: with the prime; with the number modulo 2^62; control, modulo 2^56")
eps = lambda L, n: 2.0 ** -43.2 + L / 2 ** 42 + (24.5 * L / P if n is None else L * NU ** 2 / 2 ** (n + 1))
for k, L in CIRCLE.items():
    check(f"{k}: {log2(eps(L, None)):.2f}; {log2(eps(L, 62)):.2f}; {log2(eps(L, 56)):.2f}", max(eps(L, None), eps(L, 62)) < 2.0 ** -41.5 < eps(L, 56))
sys.exit(1 if bad else 0)
