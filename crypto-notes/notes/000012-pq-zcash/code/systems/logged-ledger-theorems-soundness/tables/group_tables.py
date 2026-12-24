# group_tables.py DIR NAME .. : the mechanical checks of Lemmas S2.1 and S2.2 on the group proof's tables.
# DIR holds, for each stage and capacity, the tables that the parameter digest covers (NAME.ser), the prover's own
# order of polynomials (NAME.slots) and the cells of k and vk (NAME.free). Tables are parsed by the chain's numpy Check.
import sys, os, copy, importlib.util, collections
import numpy as np
import fips197
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('group_check', HERE + '/../../logged-design/chain/payment/check.py')
gc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gc)

# Planes (bits of a byte) on which each symbol can be nonzero, read off the Check's own formula for the symbols.
def symbol_planes():
    rng = np.random.default_rng(1)
    seen = np.zeros(28, int)
    for _ in range(4):
        v = np.zeros((1664, 8), np.uint16)
        v[:, 0] = rng.integers(0, 2, 1664)
        rc = [v[:64] * 0] * 3
        for y, s in enumerate(gc.syms(v[:1600].reshape(25, 64, 8), v[1600:], rc)):
            assert not s[:, 1:].any() and s[:, 0].max() < 256
            seen[y] |= np.bitwise_or.reduce(s[:, 0])
    return seen
PLANES = symbol_planes()

def strips(T, c):
    return [(h, a) for h, row in enumerate(T['c']) for a, x in enumerate(row) if x == c]

# ---- Lemma S2.1 (1): the weights of the equations
def monomials(T):
    """A local equation is (block h, strip a, place, plane, quarter z); a cross equation has a number e.
    Coins are numbered as in the challenge string: 0-63 strips, 64-67 quarters, 68-83 planes, 128-191 and 480.. cross equations,
    192-223 blocks, 224-479 places by class."""
    places = {(x[0], x[4], x[5]) for x in T['T']} | {(x[0], x[3], x[4]) for x in T['L']} | {tuple(x[:3]) for x in T['C']}
    places |= {(T['c'][x[0]][x[1]], x[4], x[5]) for x in T['P']}
    mon = {}
    for c, to, pl in places:
        if not (c < 8 and to < 32 and pl < 16): return 'address out of range'
        for h, a in strips(T, c):
            for z in range(4):
                mon['local', h, a, to, pl, z] = (a, 64 + z, 68 + pl, 192 + h, 224 + 32 * c + to)
    for e in range(T['ne']):
        mon['cross', e] = (128 + e % 64, 480 + e // 64)
    if len(T['c']) > 32: return 'more than 32 blocks'
    if max(max(m) for m in mon.values()) >= 481 + T['ne'] // 64: return 'coin past the string'
    if len(set(mon.values())) < len(mon): return 'two equations share a monomial'
    used = {x[0] for x in T['E'] + T['R'] + T['O']}
    if max(used) >= T['ne']: return 'equation number out of range'
    return len(mon), max(map(len, mon.values()))

def independent_weights(T):
    """Bit u of byte z of a local equation weighs x^u times byte z mod 16 of the basis, and bit b of a cross equation weighs
    basis element b. Every term must land on these places, without a carry out of the byte."""
    for c, i, s, y, to, pl, sh in T['T']:
        if PLANES[y] << sh > 255: return 'a symbol is shifted out of its byte'
    for key, width in (('l', 512), ('x', 128)):
        for pat in T[key]:
            for src, dst, n, mode in pat:
                if dst + n > width: return 'a piece leaves its equation'
    if any(q > 7 for *_, q in T['O']): return 'a word leaves its equation'
    ze = [int.from_bytes(gc.M(gc.ki(1 << u), gc.ki(1 << 8 * j)).tobytes(), 'little') for j in range(16) for u in range(8)]
    return ze == [1 << b for b in range(128)] or 'the products are not the basis'

# ---- Lemma S2.1 (2), (3): positions and multipliers of the committed polynomials
def positions(T, slots):
    read = {32 * (4 * h + x[2]) + x[1] for x in T['T'] + T['L'] for h in {h for h, _ in strips(T, x[0])}}
    read |= {32 * (4 * x[1] + x[4]) + x[3] for x in T['E']} | {32 * (4 * x[0] + x[3]) + x[2] for x in T['P']}
    word = [32 * (4 * h + s) + i for _, h, i, s, _ in T['O']]
    n = len(read | set(word))
    order = list(slots[:n])
    if len(set(order)) < n: return 'a polynomial has two positions'
    if set(order) != read | set(word): return 'a polynomial that is read has no position, or one that is not read is kept'
    if order[:len(word)] != word: return 'the polynomials of the word do not come first'
    if order != T['g']: return 'prover and Check order the polynomials differently'
    # labels (set, place in the set): masks in set 0 and 1, wide rows from 16 to 62, bit rows from 64; set e weighs seed^(e + 1)
    labels = [divmod(j, 8) for j in list(range(9)) + list(range(16, 63)) + list(range(64, 64 + n))]
    top = max(e for e, _ in labels) + 1
    if len(set(labels)) < len(labels) or top >= 256: return 'labels repeat, or an exponent reaches 256'
    wide = [(16 + x // 48, 16 + x % 48) for x in range(128, 2176)] + [(62, 48)]
    if len(set(wide)) < len(wide) or max(p for p, _ in wide) > 62: return 'two bits of the wide rows share a place'
    return n, top

# ---- Lemma S2.1 (5): masked entries are 1600-1620 of every row, 1621-1661 where they exist, and the row 4 beta of the third axis
def masks_unread(T):
    for key in 'lx':
        for pat in T[key]:
            for src, dst, n, mode in pat:
                if src + (1 if mode == 1 else n) > 1600: return 'a pattern reads a masked entry'
    if any(x[6] + T['TN'] > 1600 for x in T['P']): return 'a table of public weights reads a masked entry'
    if any(x[1] >= len(T['c']) for x in T['E']) or any(x[0] >= len(T['c']) for x in T['P']): return 'a term reads the masked row'
    if any(s % 2 or h >= len(T['c']) for _, h, i, s, _ in T['O']) or len({tuple(x[1:4]) for x in T['O']}) < len(T['O']): return 'word cells'
    rng = np.random.default_rng(2)
    v = rng.integers(0, 65536, (1664, 8)).astype(np.uint16)
    w = v.copy()
    w[1600:1662] = rng.integers(0, 65536, (62, 8))
    rc = [v[:64]] * 3
    same = all((a == b).all() for a, b in zip(gc.syms(v[:1600].reshape(25, 64, 8), v[1600:], rc), gc.syms(w[:1600].reshape(25, 64, 8), w[1600:], rc)))
    return same or 'a symbol reads a masked entry'

# ---- Lemma S2.2: the AES rows. A bit is a set of variables, held as an integer; bit 0 is the constant.
class Bits:
    def __init__(s, boxes): s.boxes, s.used = boxes, set()
    add = staticmethod(lambda a, b: tuple(x ^ y for x, y in zip(a, b)))
    const = staticmethod(lambda c: tuple(c >> u & 1 for u in range(8)))
    @staticmethod
    def linear(f, a):
        out = [0] * 8
        for u in range(8):
            for t in range(8):
                if f(1 << u) >> t & 1: out[t] ^= a[u]
        return tuple(out)
    def times(s, a, c): return s.linear(lambda x: fips197.gmul(x, c), a)
    def sbox(s, a):
        box, y = s.boxes[a]   # KeyError: no row of gates has this input
        s.used.add(box)
        return s.add(s.linear(fips197.linear_layer, y), s.const(0x63))

def aes_maps(T, free):
    gates = collections.defaultdict(set)
    for c, i, s, y, to, pl, sh in T['T']:
        if y > 25: gates[c, i, s].add((y, to, pl, sh))
    busy = collections.Counter([(x[0], x[4], x[5]) for x in T['T']] + [(x[0], x[3], x[4]) for x in T['L']] + [tuple(x[:3]) for x in T['C']])
    rows = []
    for (c, i, s), g in gates.items():
        if sorted(y for y, *_ in g) != [26, 27] or any(sh or busy[c, to, pl] > 1 for _, to, pl, sh in g): return 'a gate does not stand alone'
        rows += [(h, a, i, s) for h, a in strips(T, c)]
    known, count = {}, [0]
    def fresh(cell, bits):
        for b in bits:
            count[0] += 1
            known[cell, b] = 1 << count[0]
    for name in 'k', 'vk': fresh(free[name][0], free[name][1])
    ends, rhs = collections.defaultdict(list), collections.defaultdict(list)
    for e, h, a, i, s, pat, byp in T['E']: ends[e].append(((h, a, i, s), T['x'][pat], byp))
    for e, kind, idx, lo, hi in T['R']: rhs[e].append((kind, idx, lo | hi << 64))
    near = set(rows) | {free['k'][0]}
    eqs, ports = [], {}
    for e, l in ends.items():
        if not any(c in near for c, _, _ in l) or any(b for *_, b in l) or any(k == 1 for k, _, _ in rhs[e]): continue
        terms = [[] for _ in range(128)]
        for cell, pat, _ in l:
            for src, dst, n, mode in pat:
                if mode > 3:
                    for j, m in enumerate(gc.mtab(T, mode - 4)):
                        for t in range(64):
                            if m >> t & 1: terms[dst + t].append((cell, src + j))
                else:
                    for j in range(n): terms[dst + j] += [(cell, b) for b in ([src + j], [src], range(src, src + j))[mode]]
        const = 0
        for k, _, w in rhs[e]: const ^= w * (k == 0)
        port = [idx for k, idx, _ in rhs[e] if k == 2]
        if port: ports[tuple(port)] = terms, const
        else: eqs += [(t, const >> j & 1) for j, t in enumerate(terms) if t]
    boxes, waiting = {}, [(r, z) for r in rows for z in range(64)]
    while True:   # an equation with one unknown bit defines it; a gate whose input is known gives its output, one variable for each input
        left = []
        for t, c in eqs:
            unknown = [x for x in t if x not in known]
            if len(unknown) == 1 and not (unknown[0][0] in rows and 512 <= unknown[0][1] < 1024):
                for x in t: c ^= known.get(x, 0)
                known[unknown[0]] = c
            elif unknown: left.append((t, c))
            else:
                for x in t: c ^= known[x]
                if c: return 'an equation constrains the key or the boxes'
        still = []
        for r, z in waiting:
            x = tuple(known.get((r, 64 * u + z)) for u in range(8))
            if None in x:
                still.append((r, z))
                continue
            if x not in boxes:
                boxes[x] = (r, z), tuple(1 << count[0] + u for u in range(1, 9))
                count[0] += 8
            for u in range(8): known[r, 512 + 64 * u + z] = boxes[x][1][u]
        if len(left) == len(eqs) and len(still) == len(waiting): break
        eqs, waiting = left, still
    A = Bits(boxes)
    byte = lambda name, i: tuple(known[free[name][0], free[name][1][8 * i + u]] for u in range(8))
    try:
        w = fips197.expand_key(A, [byte('k', i) for i in range(32)])
        blocks = [fips197.encrypt(A, w, fips197.counter_block(j)) for j in range(7)]
    except KeyError:
        return 'an S-box of FIPS 197 has no gate with its input'
    for j, block in enumerate(blocks):
        want = [b for x in block for b in x]
        for i in range(3):   # (M vk)_j = sum of m_(i+j) vk_i in K
            m = gc.ki(T['mu'][2 * (i + j)] | T['mu'][2 * (i + j) + 1] << 64)
            for b in range(128):
                col = int.from_bytes(gc.M(m, gc.ki(1 << b)).tobytes(), 'little')
                for t in range(128):
                    if col >> t & 1: want[t] ^= known[free['vk'][0], free['vk'][1][128 * i + b]]
        terms, const = ports.get((T['NPW'] - 7 + j,), (None, 0))
        if terms is None: return 'no equation gives a word of rk'
        for t in range(128):
            c = const >> t & 1
            for x in terms[t]:
                if x not in known: return 'a word of rk reads an undefined bit'
                c ^= known[x]
            if c != want[t]: return 'a word of rk differs from AES + M vk'
    return len(A.used), 64 * len(rows)

def box_symbols(a):   # symbols 26 and 27 alone, by the Check's formula
    b = gc.p4(a)
    return b[0] ^ gc.M(gc.sq8(a, 0), b[1]), b[1] ^ gc.M(gc.sq8(a, 8), b[0])

def gate_pairs():   # on bytes, the two symbols vanish exactly at y = x^254
    v = np.random.default_rng(4).integers(0, 65536, (1664, 8)).astype(np.uint16)
    a = v[:1600].reshape(25, 64, 8)
    if (np.array(gc.syms(a, v[1600:], [v[:64]] * 3)[26:]) != box_symbols(a)).any(): return False
    v = np.zeros((1664, 8), np.uint16)
    good = 0
    for x in range(256):
        for base in range(0, 256, 64):
            for u in range(8):
                v[64 * u:64 * u + 64, 0] = x >> u & 1
                v[512 + 64 * u:576 + 64 * u, 0] = (base + np.arange(64)) >> u & 1
            s26, s27 = box_symbols(v[:1600].reshape(25, 64, 8))
            ys = [base + z for z in range(64) if not s26[z].any() and not s27[z].any()]
            if any(y != fips197.ginv(x) for y in ys): return False
            good += len(ys)
    return good == 256

CHECKS = [('monomials (count, degree)', lambda T, s, f: monomials(T)), ('weights independent', lambda T, s, f: independent_weights(T)),
          ('polynomials (count, top exponent)', lambda T, s, f: positions(T, s)), ('masks unread', lambda T, s, f: masks_unread(T)),
          ('AES boxes (distinct inputs, room)', lambda T, s, f: aes_maps(T, f))]

def plants(T, slots, free):   # name, check that must refuse, edit
    def piece(key, pat, field, value):
        def edit(U, s): U[key][pat][0][field] = value(U[key][pat][0][field])
        return edit
    gate_rows = {(x[0], x[1], x[2]) for x in T['T'] if x[3] > 25}
    in_box = [x for x in T['E'] if (T['c'][x[1]][x[2]], x[3], x[4]) in gate_rows]
    deep = next(x for x in in_box if len(T['x'][x[5]]) > 40)
    mul = next(i for i, p in enumerate(T['x']) if p[0][3] > 3)
    key_const = next(i for i, x in enumerate(T['R']) if x[1] == 0 and x[0] in {y[0] for y in in_box})
    def set_(key, i, field, value):
        def edit(U, s): U[key][i][field] = value
        return edit
    def swap(U, s): s[5] = s[6]
    def reorder(U, s): n = len(T['g']); s[n - 2], s[n - 1] = s[n - 1], s[n - 2]
    def late(U, s): s[0], s[len(T['O'])] = s[len(T['O'])], s[0]
    def flip(U, s): U['R'][key_const][3] ^= 1
    def crowd(U, s): g = next(x for x in U['T'] if x[3] == 26); U['C'].append([g[0], g[4], g[5]] + [1] + [0] * 7)
    word = [('word past bit 127', 1, set_('O', 0, 4, 8)), ('word not first', 2, late), ('word on an odd row', 3, set_('O', 0, 3, 1))]
    return word * bool(T['O']) + [   # only the first stage has a word that the response reads
            ('equation number past the coins', 0, set_('E', 0, 0, T['ne'])), ('place 32', 0, set_('L', 0, 3, 32)),
            ('symbol shifted', 1, set_('T', 0, 6, 1)), ('piece past bit 127', 1, piece('x', 0, 1, lambda d: 127)),
            ('33 blocks', 0, lambda U, s: U['c'].extend([[7] * 64] * (33 - len(T['c'])))),
            ('two positions swapped', 2, reorder),
            ('public weights on entry 1600', 3, set_('P', 0, 6, 1600)),
            ('one position twice', 2, swap), ('new polynomial read', 2, set_('E', 0, 3, 31)),
            ('pattern reads entry 1600', 3, piece('l', 0, 0, lambda s: 1590)), ('term on the masked row', 3, set_('E', 0, 1, len(T['c']))),
            ('a box reads the next bit', 4, piece('x', deep[5], 0, lambda s: s ^ 1)), ('wrong word of M', 4, piece('x', mul, 3, lambda m: m + 4)),
            ('a constant flipped', 4, flip), ('a constant beside a gate', 4, crowd)]

if __name__ == '__main__':
    d = sys.argv[1]
    print('FIPS 197 vector', fips197.self_test(), '| gates hold exactly at the inverse', gate_pairs())
    for name in sys.argv[2:]:
        T = gc.tabs('%s/%s.ser' % (d, name))
        slots = list(np.fromfile('%s/%s.slots' % (d, name), np.int32))
        free = {}
        for line in open('%s/%s.free' % (d, name)):
            w = line.split()
            free[w[0]] = tuple(map(int, w[1:5])), range(int(w[5]), int(w[5]) + int(w[6]))
        print(name, '|', ' | '.join('%s %s' % (n, f(T, slots, free)) for n, f in CHECKS), flush=True)
        refused = []
        for what, k, edit in plants(T, slots, free):
            U, s = copy.deepcopy(T), list(slots)
            edit(U, s)
            refused.append(isinstance(CHECKS[k][1](U, s, free), str) or what)
        print(name, '| planted faults refused', refused.count(True), 'of', len(refused), *[x for x in refused if x is not True], flush=True)
