# tables.py DIR K...: the lifted group's tables (DIR/liftedK) against those of the logged design (DIR/baseK), and the checks of Lemma S2.1 on them
import os, sys, copy, collections
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../../../systems/logged-ledger-theorems-soundness/tables')
import group_tables as gt
RT, L = 18, 25      # the numbers of the public words rt and l

def cross(T, port):      # each cross equation, whatever its number
    eq = collections.defaultdict(list)
    for e, h, a, i, s, pat, byp in T['E']: eq[e] += [((h, a, i, s), byp, *p) for p in T['x'][pat]]
    for e, kind, k, lo, hi in T['R']: eq[e].append(((), kind, port(k) if kind == 2 else k, lo | hi << 64))
    return collections.Counter(tuple(sorted(e)) for e in eq.values())
def on_bits(eqs):
    """An equation as the set of its equations on bits. A term is a bit of a row, of a public word or of a port, or the constant 1."""
    out = collections.Counter()
    for e in eqs.elements():
        x = collections.defaultdict(set)
        for cell, *t in e:
            if cell:
                byp, src, dst, n, mode = t
                for j in range(n):
                    for b in ([src + j], [src], range(src, src + j))[mode] if mode < 3 else [('times', mode, src, dst)]: x[dst + j] ^= {(cell, b, byp)}
            else:
                for j in range(128):
                    if t[0] or t[2] >> j & 1: x[j] ^= {('public', t[1], j) if t[0] == 1 else ('port', t[1], j) if t[0] else 1}
        out[frozenset((j, frozenset(v)) for j, v in x.items() if v)] += 1
    return out

def difference(T, B):
    if any(T[k] != B[k] for k in ('c', 'l', 'T', 'L', 'C', 'P', 'O', 'g', 'mu', 'Rs', 'K', 'NB', 'GB')) or T['NPW'] != B['NPW'] + 4: return 'the local tables differ'
    a, b = cross(T, lambda k: k), cross(B, lambda k: k + 4 * (k >= 24)); new, gone = on_bits(a - b), on_bits(b - a)
    box = {t[0] for e in a - b for t in e} - {t[0] for e in b for t in e}
    if len(box) != 1: return 'the new equations do not meet in one idle call'
    c, = box; bit = lambda n: (c, n, 0); tag = 16 << 40 | 31 << 51 | 0x9f << 56
    rows = lambda cell: sorted(x[2:4] + [x[4] - x[1]] + x[5:] for x in T['T'] if x[:2] == [T['c'][cell[0]][cell[1]], cell[2] + 1])      # its equations are those of another call
    if not rows(c) or rows(c) != rows(next(x for x in sorted({t[0] for e in b for t in e if t[0]}) if rows(x))): return 'the new call is no call'
    want = [frozenset((j, frozenset([bit(256 + 128 * t + j)])) for j in range(128)) for t in range(2)]                                   # the salt has 32 bytes
    want += [frozenset((j, frozenset([bit(1024 + j)] + [1] * (tag >> j & 1))) for j in range(32, 64))]                                   # the tag, above 32 bits of l
    want += [frozenset((j, frozenset([bit(1088 + 128 * t + j), ('port', 24 + t, j)])) for j in range(128)) for t in range(4)]           # the output is the port
    def moved(e):      # a public bit of rt or l becomes the bit of the call's input. V's l has 32 bits
        f = lambda t: bit(512 + 128 * (t[1] - RT) + t[2]) if t != 1 and t[0] == 'public' and RT <= t[1] < RT + 4 else bit(1024 + t[2]) if t != 1 and t[:2] == ('public', L) else t
        return frozenset((j, w) for j, v in e for w in [frozenset(f(t) for t in v if t == 1 or t[:2] != ('public', L) or t[2] < 32)] if w)
    reads = lambda e: any(t != 1 and t[0] == 'public' and t[1] in (RT, RT + 1, RT + 2, RT + 3, L) for _, v in e for t in v)
    if not all(map(reads, gone)) or any(x[1] == 1 and x[2] in (RT, RT + 1, RT + 2, RT + 3, L) for x in T['R']) or sum(gone.values()) != 9: return 'the equations dropped are not those that read rt and l'
    if new != collections.Counter(want + [moved(e) for e in gone.elements()]): return 'the new equations are not those of the lift'
    return sum(new.values()), sum(gone.values())

def plants(T):
    port = next(i for i, x in enumerate(T['R']) if x[1:3] == [2, 25]); e = T['R'][port][0]; box = next(x for x in T['E'] if x[0] == e)[1:5]; mine = [i for i, x in enumerate(T['E']) if x[1:5] == box]
    tag = next(i for i, x in enumerate(T['R']) if x[1] == 0 and x[0] in {T['E'][j][0] for j in mine})
    def drop(i): return lambda U: U['E'].pop(i)
    def port_(U): U['R'][port][2] = 24
    def tag_(U): U['R'][tag][3] ^= 1 << 41
    def public(U): U['R'].append([T['E'][mine[-1]][0], 1, L, 0, 0])
    def other(U): U['E'][5][5] += 1
    return [drop(i) for i in mine] + [port_, tag_, public, other]

d = sys.argv[1]
for K in sys.argv[2:]:
    T, B = (gt.gc.tabs('%s/%s%s.ser' % (d, n, K)) for n in ('lifted', 'base')); slots = list(np.fromfile('%s/lifted%s.slots' % (d, K), np.int32)); free = {}
    for line in open('%s/lifted%s.free' % (d, K)): w = line.split(); free[w[0]] = tuple(map(int, w[1:5])), range(int(w[5]), int(w[5]) + int(w[6]))
    print('K', K, '| equations added, dropped', difference(T, B), '|', ' | '.join('%s %s' % (n, f(T, slots, free)) for n, f in gt.CHECKS), flush=True); refused = []
    for edit in plants(T): U = copy.deepcopy(T); edit(U); refused.append(isinstance(difference(U, B), str))
    print('K', K, '| planted faults refused', sum(refused), 'of', len(refused), flush=True)
