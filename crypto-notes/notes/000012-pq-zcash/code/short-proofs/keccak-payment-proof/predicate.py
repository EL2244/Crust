"""Compares the verifier's 640 constraints with the payment predicate of Section H. Run after build.sh; needs numpy; prints predicate.out.

The constraints come from 'LIST=sign,spend,cap bin/proof', as triples of affine forms (A, B, L) with AB + L = 0. A form maps variables to
coefficients in K: -1 is the constant, 0..2047 are the bits of the auxiliary cells, and 4000 + n is cell n.
"""
import itertools, os, subprocess
from collections import Counter
from functools import lru_cache
import numpy as np

here = os.path.dirname(os.path.abspath(__file__))
ONE = -1


def add(*forms):
    out = {}
    for f in forms:
        for v, c in f.items():
            out[v] = out.get(v, 0) ^ c
    return {v: c for v, c in out.items() if c}


def mul(a, b):
    r = 0
    for i in range(128):
        if b >> i & 1:
            r ^= a << i
    for i in range(254, 127, -1):
        if r >> i & 1:
            r ^= (1 << 128 | 0x87) << (i - 128)
    return r


class Listing:
    def __init__(self, program, sign, spend, cap):
        text = subprocess.run([os.path.join(here, 'bin', program)], env=dict(os.environ, LIST='%d,%d,%d' % (sign, spend, cap)),
                              capture_output=True, text=True, check=True).stdout.splitlines()
        head = [line.split() for line in text[:32]]
        self.sign, self.spend, self.cap = sign, spend, cap
        self.width, self.fee, self.era = int(head[0][1]), int(head[0][3]), int(head[0][5])
        names = 'b0 b1 rk0 rk1 nf00 nf01 nf10 nf11 old0 old1 cm00 cm01 cm10 cm11 nat0 nat1 td0 td1'.split()
        self.public = dict(zip(names, (int(x, 16) for x in head[1][1:])))
        self.entry, self.second, self.out = map(int, head[2][1:])
        self.domain = [int(h[1]) for h in head[3:30]]
        self.inputs = [[{ONE: int(x, 16)} if len(x) == 32 else {4000 + int(x): 1} for x in h[2:]] for h in head[3:30]]
        self.inputs = [[add(f) for f in call] for call in self.inputs]
        t = [int(x, 16) for x in head[30][1:]]
        self.table = lambda row, col, half: t[2 * (256 * row + col) + half]
        self.upsilon = [int(x, 16) for x in head[31][1:]]
        rows = [[add(*({int(v): int(c, 16)} for v, c in zip(part.split()[::2], part.split()[1::2]))) for part in line.split('|')[:3]]
                for line in text[32:]]
        assert len(rows) == 1280 and all(a[0] == b[0] for a, b in zip(rows[:640], rows[640:]))
        # each constraint has degree at most 1 in the variable that joins the halves of a digest, so it splits in two
        self.constraints = [((a[0], a[1], a[2]), (a[0], add(a[1], b[1]), add(a[2], b[2]))) for a, b in zip(rows[:640], rows[640:])]


# ---- names for the auxiliary bits
def bit(word, i): return 64 * word + i
SPENT, PRIOR, ISSUED, NATIVE, OUT_NATIVE, MODE, BOTH, COPY = range(52, 60)
SIDE, RESUMED, CURRENT, RESUMED_NOW = range(28, 32)
FLAGS = [bit(l, i) for l in (0, 1) for i in range(52, 60)] + [bit(16 + l, i) for l in (0, 1) for i in range(28, 32)]
SELECT = {bit(16 + l, i) for l in (0, 1) for i in range(28)}
ROWS = set(range(832, 896))
KEY, NOTE, LEAF, NODE, NOW, BEFORE, OUT0, OUT1, BIND = 0, 1, 2, 3, 10, 11, 24, 25, 26
tag = lambda t, i=0: {ONE: t | i << 8}


def flags_allowed(f, spend):
    """Condition 1. f maps a flag to 0 or 1, or to arrays of them."""
    t, ck = f[bit(0, MODE)], f[bit(1, MODE)]
    ok = (ck & t == 0) & (ck & f[bit(1, SPENT)] == 0) & (f[bit(0, OUT_NATIVE)] == 1) & (ck & f[bit(1, OUT_NATIVE)] == 0)
    if spend:
        ok = ok & (t | f[bit(0, SPENT)] == 1)
    for l in (0, 1):
        spent, current = f[bit(l, SPENT)], f[bit(16 + l, CURRENT)]
        read = spent | ck if l else spent
        ok = ok & (f[bit(l, NATIVE)] <= spent) & (f[bit(l, PRIOR)] == read & (1 ^ current)) & (f[bit(l, BOTH)] == spent & f[bit(l, ISSUED)])
        ok = ok & (f[bit(16 + l, RESUMED_NOW)] == f[bit(16 + l, RESUMED)] & current)
    return ok


def predicate(s, f):
    """Conditions 2 to 7, but for paths, roots and sums: a list of forms that must vanish."""
    word = lambda w, n=s.width, at=0, first=0: {bit(w, first + i): 1 << (at + i) for i in range(n)}
    inp = lambda c, q, n=2: s.inputs[c][q:q + n]
    out = lambda c, q=0, n=2: [{4000 + s.out + 27 * (q + i) + c: 1} for i in range(n)]
    pub = lambda name: [{ONE: s.public[name + '0']}, {ONE: s.public[name + '1']}]
    cells = lambda n: [{4000 + n: 1}, {4001 + n: 1}]
    eqs = []
    def equal(a, b): eqs.extend(add(x, y) for x, y in zip(a, b))
    t, ck = f[bit(0, MODE)], f[bit(1, MODE)]
    for l in (0, 1):
        c = 12 * l
        spent, issued, side, resumed, current = f[bit(l, SPENT)], f[bit(l, ISSUED)], *(f[bit(16 + l, i)] for i in (SIDE, RESUMED, CURRENT))
        read = spent | ck if l else spent
        entry, beside, filed, value = cells(s.entry + 4 * l), cells(s.entry + 4 * l + 2), inp(c + NOW, 2), inp(c + NOTE, 6, 1)
        carried = add(word(l), word(4 + l))
        equal(inp(c + LEAF, 2 * side), entry)
        equal(inp(c + LEAF, 4 + 2 * side), beside)
        if resumed:
            equal(entry, out(c + (NOW if current else BEFORE), 2))
            equal(beside[:1], [word(14 + l, 64, 64)])
        else:
            equal(entry, out(c + NOTE))
            equal(beside, filed)
        equal([{832 + 32 * l + p: 1 for p in range(32)}], [{ONE: read}])
        for half in (0, 1):
            equal([{1280 + 256 * l + 128 * half + i: 1 for i in range(128)}], [{ONE: int(half == current)}])
        equal(inp(c + NOW, 8, 1), [tag(1, s.era) if read else tag(4)])
        if read:
            equal(filed[:1], [add(word(28 + l), {ONE: issued << 63}, word(18 + l, 64, 64))])
            if not current:
                equal(out(c + BEFORE, 1, 1), [add({ONE: s.public['old%d' % l]}, word(16 + l, 32, 0, 32))])
        else:
            equal(filed, pub('nf0' if l else 'b'))
        if issued:
            equal(value, [{}])
            equal(inp(c + NOTE, 2), pub('nat'))
        if spent:
            equal(inp(c + KEY, 2), inp(BIND, 2))
            if issued:
                equal([carried], [word(28 + l)])
            else:  # with the carries of word 30 + l, this is value = carried + filed amount
                equal(value, [add(carried, word(28 + l), word(30 + l, s.width + 1))])
        equal([inp(OUT0 + l, 7, 1)[0], inp(OUT0 + l, 9, 1)[0]], inp(BIND, 2) if f[bit(l, COPY)] else [{}, {}])
    for i, (c, active) in enumerate(((NOTE, f[bit(0, SPENT)]), (12 + NOTE, f[bit(1, SPENT)]), (OUT0, 1), (OUT1, 1 - ck))):
        native = f[bit(i % 2, NATIVE if i < 2 else OUT_NATIVE)]
        for w, chosen, asset in ((i, native, pub('nat')), (4 + i, active and not native, cells(s.second))):
            if chosen:
                equal(inp(c, 2), asset)
            if chosen and i > 1:
                equal([word(w)], inp(c, 6, 1))
            if not chosen:
                equal([word(w)], [{}])
    equal(out(BIND), pub('td' if t else 'rk'))
    equal(inp(OUT1, 8, 1), [tag(4 if ck else 2)])
    if not t:
        equal(out(NOW), pub('nf0'))
        equal(out(OUT0), pub('cm0'))
        equal([word(12)], [{ONE: s.fee}])
        equal([{bit(11, s.width - 1): 1}], [{}])  # no carry out of cap + difference
    if ck:
        equal(out(OUT1), pub('nf1'))
        equal(out(12 + NOW, 2), pub('cm1'))
        equal(inp(OUT1, 2), pub('nf0'))
    elif not t:
        equal(out(12 + NOW), pub('nf1'))
        equal(out(OUT1), pub('cm1'))
    return {frozenset(e.items()) for e in eqs if e}


def assign(c, values):
    """The form that a constraint becomes when the bits in 'values' are fixed. These must include all variables of A."""
    fix = lambda form: add({v: k for v, k in form.items() if v not in values}, *({ONE: k} for v, k in form.items() if values.get(v)))
    a, b, l = map(fix, c)
    assert set(a) <= {ONE} and a.get(ONE, 0) <= 1
    return frozenset((add(b, l) if a else l).items())


def sort(s):
    kinds = dict(gated=[], node=[], root=[], single=[], chain=[], empty=[])
    for n, pair in enumerate(s.constraints):
        a, b, l = pair[0]
        names = set(a) - {ONE}
        chain_start = not a and l and all(0 <= v < 2048 and v not in FLAGS and k == 1 for v, k in l.items()) and len(l) < 32
        kind = ('empty' if not a and not l else 'node' if names & SELECT else 'root' if names & ROWS else 'single' if len(names) == 256
                else 'chain' if chain_start or names - set(FLAGS) or 320 <= n < 320 + s.width else 'gated')
        kinds[kind].append((n, pair))
    return kinds


def check_wiring(s):
    out = lambda c, q: {4000 + s.out + 27 * q + c: 1}
    ok, fresh = s.domain == ([2, 2, 3] + [1] * 7 + [2, 2]) * 2 + [2, 2, 2], []
    for c, call in enumerate(s.inputs):
        r, base = (c % 12, c - c % 12) if c < 24 else (c, 0)
        want = [None] * 10
        if r in (KEY, BIND): want[4:] = [{}] * 4 + [tag(5 if r == KEY else 6), {}]
        if r == NOTE: want[:2], want[8] = [out(base, 0), out(base, 1)], tag(2)
        if r == LEAF: want[8:] = [tag(3), {}]
        if r == OUT0: want[8] = tag(2)
        if r in (NOW, BEFORE):
            want[:2], want[4:8], want[9] = [out(base + 1, 0), out(base + 1, 1)], s.inputs[base][:2] + s.inputs[base + 1][4:6], {}
        if r == BEFORE: want[2:4], want[8] = s.inputs[base + NOW][2:4], tag(1, s.era - 1)
        ok &= all(w is None or w == x for w, x in zip(want, call))
        fresh += [next(iter(x)) for w, x in zip(want, call) if w is None]
    return ok and len(set(fresh)) == len(fresh) == 207 and ONE not in fresh


def check_gated(s, kinds):
    parts, owner = zip(*((c, n) for n, pair in kinds['gated'] for c in pair))
    index = np.arange(1 << 24, dtype=np.uint32)
    arrays = {v: (index >> i & 1).astype(np.uint8) for i, v in enumerate(FLAGS)}
    refusals, last = np.zeros(1 << 24, dtype=np.uint8), np.zeros(1 << 24, dtype=np.uint16)
    tables = []
    for c, n in zip(parts, owner):
        used = sorted({v for form in c for v in form if v in arrays})
        table = {vals: assign(c, dict(zip(used, vals))) for vals in itertools.product((0, 1), repeat=len(used))}
        tables.append((used, table))
        for vals, form in table.items():
            if form and all(v == ONE for v, _ in form):  # a nonzero constant: these flags are refused
                hit = np.ones(1 << 24, dtype=bool)
                for v, x in zip(used, vals):
                    hit &= arrays[v] == x
                refusals += hit
                last[hit] = n
    allowed = refusals == 0
    needed = set(map(int, np.unique(last[refusals == 1])))  # control: constraints whose removal would change the outcome
    same = np.array_equal(allowed, flags_allowed(arrays, s.spend))
    differ = 0
    for m in np.flatnonzero(allowed):
        f = {v: int(m) >> i & 1 for i, v in enumerate(FLAGS)}
        forms = [table[tuple(f[v] for v in used)] for used, table in tables]
        differ += set(forms) - {frozenset()} != predicate(s, f)
        count = Counter(forms)
        needed.update(n for n, form in zip(owner, forms) if form and count[form] == 1)
    return same, int(allowed.sum()), differ, len(needed), len(set(owner)) - (not s.spend)


def check_nodes(s, kinds):
    ok = len(kinds['node']) == 70
    for l, i in itertools.product((0, 1), range(7)):
        bits, c = [bit(16 + l, 4 * i + d) for d in range(4)], 12 * l + NODE + i
        mine = [p for _, pair in kinds['node'] if set(pair[0][0]) & set(bits) for p in pair]
        slot = [{frozenset(add(s.inputs[c][2 * d + h], {4000 + s.out + 27 * h + c - 1: 1}).items()) for h in (0, 1)} for d in range(5)]
        for vals in itertools.product((0, 1), repeat=4):
            chosen = [d for d in range(4) if vals[d]] + [4] * (sum(vals) % 2 == 0)
            ok &= {assign(p, dict(zip(bits, vals))) for p in mine} - {frozenset()} == set().union(*(slot[d] for d in chosen))
    return ok


def check_roots(s, kinds):
    seen = set()
    for _, pair in kinds['root']:
        (row,) = pair[0][0]
        l, p = divmod(row - 832, 32)
        if all(pair[h] == ({row: 1}, add({4000 + s.out + 27 * h + 12 * l + 9: 1}, {1280 + 256 * l + i: s.table(p, i, h) for i in range(256)}), {})
               for h in (0, 1)):
            seen.add(row)
    single = [pair[0] == tuple({1280 + 256 * l + i: k for i, k in enumerate(ks)} for ks in powers(tuple(s.upsilon))) and not pair[1][1] and not pair[1][2]
              and n // 32 != 12 for l, (n, pair) in enumerate(sorted(kinds['single'], key=lambda e: min(e[1][0][0])))]
    return seen == ROWS and len(kinds['root']) == 64 and single == [True, True]


@lru_cache(None)
def powers(u):
    square = [mul(a, a) for a in u]
    return u, square, [mul(a, b) for a, b in zip(u, square)]


def solutions(s, kinds, words):
    """All values of the given words (word -> bits) that satisfy the carry constraints among them."""
    names = [bit(w, i) for w, n in words.items() for i in range(n)]
    index = np.arange(1 << len(names), dtype=np.uint32)
    col = {v: (index >> i & 1).astype(np.uint8) for i, v in enumerate(names)}
    col[ONE] = np.uint8(1)
    ok, used = np.ones(len(index), dtype=bool), set()
    for n, (c, zero) in kinds['chain']:
        if all(v in col for form in c for v in form):
            a, b, l = (sum((col[v] for v in form), np.uint8(0)) & 1 for form in c)
            ok &= (a & b) == l
            used.add(n)
    return {w: sum(col[bit(w, i)][ok].astype(int) << i for i in range(n)) for w, n in words.items()}, used


def check_sums():
    ok = True
    for sign, cap in itertools.product((0, 1), range(8)):
        s = Listing('narrow', sign, 0, cap)
        kinds, covered, R = sort(s), set(), range(8)
        def compare(words, data, want):
            v, used = solutions(s, kinds, words)
            covered.update(used)
            got = list(zip(*(data(v))))
            return len(got) == len(set(got)) and set(got) == want
        if cap == 0:
            ok &= compare({0: 3, 1: 3, 2: 3, 3: 3, 12: 3, 8: 3, 9: 3}, lambda v: [v[w] for w in (0, 1, 2, 3, 12)],
                          {x for x in itertools.product(R, repeat=5) if x[0] + x[1] + (x[4] if sign else -x[4]) == x[2] + x[3]})
            ok &= compare({4: 3, 5: 3, 6: 3, 7: 3, 10: 3}, lambda v: [v[w] for w in (4, 5, 6, 7)],
                          {x for x in itertools.product(R, repeat=4) if x[0] + x[1] == x[2] + x[3]})
            for l in (0, 1):
                ok &= compare({l: 3, 4 + l: 3, 28 + l: 3, 30 + l: 4}, lambda v: [v[l], v[4 + l], v[28 + l], v[l] ^ v[4 + l] ^ v[28 + l] ^ v[30 + l]],
                              {(a, b, c, (a ^ b) + c) for a, b, c in itertools.product(R, repeat=3)})
        ok &= compare({2: 3, 11: 3}, lambda v: [v[2], v[11] >> 2], {(a, int(a < cap)) for a in R})
        ok &= cap > 0 or covered == {n for n, _ in kinds['chain']}
    return ok


def check_translation(s, kinds):
    """Each link of a full-width chain is a link of the 3-bit chain, shifted: the first, an inner, the top or the closing one."""
    shift = lambda c, i: tuple(frozenset((v if v < 0 else (v // 64, v % 64 - i), k) for v, k in form.items()) for form in c)
    narrow = [Listing('narrow', s.sign, 0, cap).constraints for cap in (0, 7)]
    ok, count = True, 0
    for n, (c, zero) in kinds['chain']:
        ok &= not zero[1] and not zero[2]
        g, i = divmod(n, 64)
        if i < s.width + (g == 2) and g not in (6, 7):
            j = 0 if i == 0 else max(1, i - s.width + 3)
            ok &= shift(c, i) == shift(narrow[s.cap >> i & 1][64 * g + j][0], j)
            count += 1
        else:
            ok &= c in [p[0] for p in narrow[0]]
    return ok and count == 8 * s.width + 1


weights = [(n % 32, 45, 53) if n // 32 == 12 else (n % 32, 32 + n // 32) for n in range(640)]
print('weights of verifier.h distinct:', len(set(weights)) == 640)
print('sums of 3-bit amounts, all values, both signs, all caps: equal to the integer conditions', check_sums())
for sign, spend in ((0, 1), (1, 0)):
    s = Listing('proof', sign, spend, 0x5a5a3c3c0f0f1 >> sign)
    kinds = sort(s)
    print('sign %d, first input must be spent %d:' % (sign, spend), {k: len(v) for k, v in kinds.items()})
    print('  wiring', check_wiring(s), '| nodes', check_nodes(s, kinds), '| roots and single column', check_roots(s, kinds),
          '| carry links', check_translation(s, kinds))
    print('  all 2^24 settings of the flags: same ones allowed %s (%d), equations differ in %d; removal noticed for %d of %d active constraints' % check_gated(s, kinds))
