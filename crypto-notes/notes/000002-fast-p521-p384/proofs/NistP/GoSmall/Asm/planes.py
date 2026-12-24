#!/usr/bin/env python3
"""planes.py cut|spans|write: cuts the units of the field planes (ifma.S) into functions on elements (planes.fn; needs planesx), finds the ranges inside double and
steps (planes.spans; needs stagex), and writes the stages and the lemmas on residues.  Loops are cut where the product returns.  Not trusted."""
import itertools, json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
os.chdir(os.path.dirname(os.path.abspath(__file__)))
LIMBS, S = {'384': 8, '521': 11}, 1032
AT = {'384': list(range(0, 384, 48)), '521': [0, 379, 237, 95, 474, 332, 190, 48, 427, 285, 143]}
P = {'384': 2**384 - 2**128 - 2**96 + 2**32 - 1, '521': 2**521 - 1}
w521 = [48] * 4 + [47] * 7
outer = {'384': lambda c: [(0, {17: 9 << 45, 18: 6 << 48}.get(c, 3 * 2**48 - 1))] * 8, '521': lambda c: [(0, {17: 2**w + 2**13, 18: 2**(w + 4)}.get(c, 2**(w + 1) - 2)) for w in w521]}
# results, factors, sums that are added to the products in turn (a digit is a lane of the products), and last multipliers
ROUNDS = {'double': [('ee G u tt', 'H-s-t H-s-t H-s t', 'H-s-t s H-s t'), ('s eta t H', 'G G-u G-u G-u', 'ee eta G-u tt')],
          'steps': [('r I M _', 'n b-X -m _', 'e b-X e _', '_ _ w _, -2 _ _ _', [1, 4, 2, 1]), ('E _ d _', 'r I M _', 'r b+X+X b-X _', '-1 _ _ _'),
                    ('K EE j _', 'E E d _', 'r E I _', '2+0 _ 0 _'), ('D EEE jM z', 'K EE j z', 'd E M EE'), ('e X w b', 'e x K v', 'EEE z jM+EE z', '_ D _ _')]}
OTHERS = {'v': (0, 17), 'x': (1, 17), 'n': (2, 16), 'm': (3, 16)}      # number among the columns, class
terms = lambda s: [(t[0] == '-', t.lstrip('-')) for t in s.replace('-', '+-').split('+') if t not in ('', '_')]
column = lambda loop, j, k: 200 + 16 * (loop == 'steps') + 8 * j + k
result = lambda loop, j, k: column(loop, j, k) + 4

def code(label):
    """the instructions, and the places of the local labels"""
    l, at = [], {}
    for x in re.search(r'(?ms)^%s:\n(.*?)^(?=Lgo_\w+?(?<!_\d):|FASTP)' % label, open('ifma.S').read())[1].splitlines():
        if x[-1] == ':': at[int(x[:-1].split('_')[-1])] = len(l)
        else: l.append(x.strip())
    return l, at

entry = lambda label: len(re.findall(r'(?m)^  [a-z{]', open('ifma.S').read().split('\n%s:\n' % label)[0]))

def settle(l):
    """the instructions that the jump on the sign of pace skips"""
    return l.index('vzeroupper') - l.index('test %r12,%r12') - 2 if 'test %r12,%r12' in l else 0

def masks(l):
    r = []
    for a, b in zip(l, l[1:]):
        m = re.fullmatch(r'kmov[wq] %[er]ax,%k(\d)', b)
        if m and a.startswith('mov') and 'bzhi' not in a: r.append((16 + int(m[1]), int(a.split('$')[1].split(',')[0], 16)))
    return r

def stored(l, L):
    r = {}
    for x in l:
        m = re.fullmatch(r'vmovdqu(?:64)? %[yz]mm(\d+),(0x\w+)?\(%rdi\)', x)
        if m: r.setdefault(int(m[2] or '0', 16) // (8 * S), int(m[1]))
    return [r[k] for k in range(L)]

def columns(c):
    """the registers in which the product leaves its columns"""
    l = code('Lgo_mul' + c)[0]
    l = l[[x[:4] for x in l].index('call') + 1:]
    src = {r: r for r in range(32)}
    for x in l:
        m = re.fullmatch(r'vp(andq|addq) %ymm\d+,%ymm(\d+),%ymm(\d+)', x)
        if m: src[int(m[3])] = src[int(m[2])]
    return [src[r] for r in stored(l, LIMBS[c])]

def pieces(loop, j):
    """name, arguments with classes, class of the result, the two factors (or a sum), multiplier, lane, whether it is stored"""
    l = [x + ('_ _ _ _', [1] * 4)[len(x) - 3:] for x in ROUNDS[loop]]
    names = ' '.join(x[0] for x in l).split()
    def results(r):
        c = [[(False, k)] for k in range(4)]
        for g in r[3].split(','):
            c = [x + [u for s, t in terms(y) for u in ([(a != s, b) for a, b in c[int(t)]] if t.isdigit() else [(s, t)])] for x, y in zip(c, g.split())]
        return c
    fresh = lambda t: t in names and names.index(t) // 4 + 1 == j
    factor = lambda s: [u for n, t in terms(s) for u in ([(a != n, b) for a, b in results(l[j - 1])[names.index(t) % 4]] if fresh(t) else [(n, t)])]
    cls = lambda v: column(loop, j - 1, v) if isinstance(v, int) else OTHERS[v][1] if v in OTHERS else result(loop, *divmod(names.index(v), 4))
    args = lambda s: [(v, cls(v)) for v in dict.fromkeys(v for _, v in s)]
    r = [('%s%dr%d' % (loop, j, k), args(s), result(loop, j - 1, k), s, None, l[j - 1][4][k], k, True) for k, (n, s) in enumerate(zip(l[j - 1][0].split(), results(l[j - 1]))) if n != '_'] if j else []
    if j < len(l):
        r += [('%s%dc%d' % (loop, j, k), args(factor(a) + factor(b)), column(loop, j, k), factor(a), factor(b), l[j - 1][4][names.index(a) % 4] if fresh(a) else 1, k, False)
              for k, (a, b) in enumerate(zip(l[j][1].split(), l[j][2].split())) if a != '_']
    return r
raises = [('raise%d' % k, [(n, 17)], result('double', 1, k), [(False, n)], None, 1, k, True) for k, n in enumerate('s eta t H'.split())]
plain = [(n, [('a', i), ('b', 16)], 17, [(False, 'a')] + [(n == 'sub', 'b')] * (i == 18), None if i == 18 else [(False, 'b')], 1, 0, True) for n, i in (('mul', 16), ('wide', 16), ('add', 18), ('sub', 18))]
def every(): return plain + raises + [x for loop in ROUNDS for j in range(len(ROUNDS[loop]) + 1) for x in pieces(loop, j)]

def parts(c, loop, first=0):
    """for each part: where it begins and ends, its pieces with the places of arguments (from first on) and results, and the names that it keeps"""
    L, (l, at), names = LIMBS[c], code('Lgo_' + loop + c), ' '.join(x[0] for x in ROUNDS[loop]).split()
    E = len(names)
    place = lambda v: list(range(*[L * k for k in (lambda i: (i, i + 1))(E + v if isinstance(v, int) else E + 4 + OTHERS[v][0] if v in OTHERS else names.index(v))]))
    cuts = [at[1]] + [i + 1 for i, x in enumerate(l) if x[:4] == 'call'] + [next(i for i, x in enumerate(l) if i > at[1] and x[:3] in ('dec', 'sub'))]
    known, r = {'double': ['s', 'eta', 't', 'H'], 'steps': ['z', 'e', 'X', 'w', 'b']}[loop], []
    for j, (a, b) in ([(-1, (next(i for i, x in enumerate(l) if 'ymm' in x), at[1]))] if loop == 'double' else []) + list(enumerate(zip(cuts, cuts[1:]))):
        ps = raises if j < 0 else pieces(loop, j)
        new = [names[4 * (1 if j < 0 else j - 1) + x[6]] for x in ps if x[7]]
        keep = [n for n in known if j == 0 or names.index(n) // 4 != (1 if j < 0 else j - 1)]
        known = keep + new
        r.append((a, b, [(x, [[first + i for i in place(v)] for v, _ in x[1]], place(names[4 * (1 if j < 0 else j - 1) + x[6]] if x[7] else x[6])) for x in ps], keep, place))
    return r

def cut():
    out = []
    for c, L in LIMBS.items():
        planes = lambda w, n, wr: [(w, S * k, n, wr) for k in range(L)]
        for name, unit, n, sign in ('mul', 'mul', 4, 0), ('wide', 'wide', 8, 0), ('add', 'sum', 4, 0), ('sub', 'sum', 4, 2**64 - 1):
            l, at = code('Lgo_' + unit + c)
            a = at[0 if unit == 'sum' else 1]
            b = next(i for i, x in enumerate(l) if i > a and (x.startswith('cmp $0x4') or x.endswith('(%rdi)')))
            out.append(dict(label='Lgo_' + unit + c, first=a, last=b, consts=[(1, 4), (12, 2**64 - 1), (3, 1)] + (masks(l[:a]) if unit != 'sum' else [(17, sign), (18, ~sign & 0xffff)]),
                            ptrs=[(6, 0, 0), (2, 1, 0), (8, 2, 0)], runs=planes(0, n, False) + planes(1, n, False) + [(2, 0, 200, True)],
                            ins=[(1 + w, S * k + j, 0) for w in (0, 1) for j in range(n) for k in range(L)], outs=[(0, r, 0) for r in stored(l[b:], L)],
                            cuts=[dict(name=name + '_' + c, ins=[list(range(L)), list(range(n * L, n * L + L))], out=list(range(L)))], keep=[]))
        for loop in ROUNDS:
            l, at = code('Lgo_' + loop + c)
            E = 4 * len(ROUNDS[loop])
            state = [(1, S * k + i, 0) for i in range(E) for k in range(L)] + [(0, r, j) for j in range(4) for r in columns(c)]
            cols = [(w, S * k + i, 0) for w, n in ((3, 2), (4, 3)) for i in range(n) for k in range(L)] * (loop == 'steps')
            for a, b, ps, keep, place in parts(c, loop):
                out.append(dict(label='Lgo_' + loop + c, first=a, last=b, consts=[(1, 4), (12, 2**64 - 1)] + masks(l), ptrs=[(7, 0, 0), (8, 1, 0), (6, 2, 8), (2, 3, 0)],
                                runs=planes(0, E, True) + [(1, 0, 200, True)] + planes(2, 2, False) + planes(3, 3, False), ins=state + cols, outs=state,
                                cuts=[dict(name=x[0] + '_' + c, ins=i, out=o) for x, i, o in ps], keep=[i for n in keep for i in place(n)]))
    pair = lambda t: t[0] if len(t) == 1 else [t[0], pair(t[1:])]
    for x in out:
        for k in 'consts', 'ptrs', 'runs', 'ins', 'outs': x[k] = [pair(t) for t in x[k]]
    with tempfile.NamedTemporaryFile('w') as f:
        json.dump(out, f); f.flush()
        subprocess.run(['planesx', 'ifma.S', f.name, 'planes.fn'], check=True)

num = lambda s: eval(s.replace('^', '**'))
def value(name, x):
    """the function on the words x"""
    M, text = 2**64 - 1, re.search(r'^fn \d+ %s \d+\n(.*?)^end' % name, open('planes.fn').read(), re.M | re.S)[1]
    at = lambda a: x[int(a[1:])] if a[0] == 'n' else int(a, 16)
    for w in map(str.split, text.splitlines()):
        if w[0] == 'outs': return [at(a) for a in w[1:]]
        if w[0] == 'cat':
            v = s = 0
            for a, lo, k in (t.split(':') for t in w[1:]): v, s = v | (at(a) >> int(lo) & (1 << int(k)) - 1) << s, s + int(k)
        else:
            o, a, b, c = w[1], *map(at, w[2:])
            low = (a & 2**52 - 1) * (b & 2**52 - 1)
            v = {'add': a + b, 'sub': a - b, 'and': a & b, 'or': a | b, 'shl': a << b % 64, 'shr': a >> b % 64, 'sar': a - (a >> 63 << 64) >> b % 64, 'mul52lo': low & 2**52 - 1,
                 'mul52hi': low >> 52, 'tern:234': a & b | c}[o]
        x = x + [v & M]

def expr(x, more, times=' * '):
    """columns may hold a number more than the product, which the carry takes off"""
    vs = [v for v, _ in x[1]]
    var = lambda v: (lambda i, m: '(v%d - %d)' % (i, m) if m else 'v%d' % i)(vs.index(v), more.get(dict(x[1])[v]))
    total = lambda s: '(0' + ''.join(' %s %s' % ('+-'[n], var(v)) for n, v in s) + ')'
    return ('%d * ' % x[5]) * (x[5] != 1) + total(x[3]) + (' * ' + total(x[4]) if x[4] else '') + (' + %d' % more.get(x[2], 0)) * bool(more.get(x[2]))

head = lambda c: ['fmt el ' + ' '.join('2^%d' % a for a in AT['521'])]
def stage(c, x, span, more, out=True):
    L, fmt, n = LIMBS[c], 'el' if c == '521' else 'r48', x[0] + '_' + c
    rng = lambda k: ' : ' + ' '.join('%#x..%#x' % r for r in span(k))
    return ['stage %s %s' % (n, n), '  mod p' + c] + ['  in v%d %s i%dx%d%s' % (k, fmt, L * k, L, rng(a[1])) for k, a in enumerate(x[1])] + \
        ['  out r %s i0x%d%s' % (fmt, L, rng(x[2]) if out else ''), '  r = ' + expr(x, more), 'end']

def proved(c, x, span, more, out=False):
    """the ranges of the result"""
    with tempfile.TemporaryDirectory() as t:
        open(t + '/x.stages', 'w').write('\n'.join(['table %s/planes.fn' % os.getcwd()] + head(c) + stage(c, x, span, more, out)) + '\n')
        r = subprocess.run([sys.executable, '../../../tools-machine/stage.py', 'check', t + '/x.stages', '-o', t], capture_output=True, text=True)
        if ': PROVED' in r.stdout: return {int(i): (num(a), num(b)) for a, b, i in re.findall(r'out range (\S+) (\S+) : (\d+)', open('%s/%s_%s.spec' % (t, x[0], c)).read())}

def find(c):
    l = [x for x in every() if x[2] >= 200]
    s = {x[2]: outer[c](17) for x in l if x[0] == 'steps4r3' or x[0][:7] == 'steps5r'}      # steps begins with products and sums
    span, more = lambda k: outer[c](k) if k < 200 else s[k], {}
    total = lambda w: sum(v << k for v, k in zip(w, AT[c]))
    for turn in range(40):
        old = dict(s)
        for x in l:
            ins = [k for _, k in x[1]]
            if not all(k < 200 or k in s for k in ins): continue
            w = [[(a + b) // 2 for a, b in span(k)] for k in ins]
            more.pop(x[2], 0)
            more[x[2]] = (total(value(x[0] + '_' + c, sum(w, []))) - eval(expr(x, more), {'v%d' % k: total(u) for k, u in enumerate(w)})) % P[c]
            got = proved(c, x, span, more)
            if got is None: sys.exit('%s %s fails' % (c, x[0]))
            if c == '521' and x[4]:      # the checker sharpens bounds when it is asked to: columns lie near those at the corners
                corners = lambda k: [[pick(a, b, 2**n - 1) for (a, b), n in zip(span(k), w521)] for pick in (lambda a, b, m: a, lambda a, b, m: b, lambda a, b, m: min(a | m, b), lambda a, b, m: max(a, (b & ~m) - 1), lambda a, b, m: max(a, b & ~m))]
                seen = list(zip(*(value(x[0] + '_' + c, sum(w, [])) for w in itertools.product(*map(corners, ins)))))
                for room in (13 << 52, 20 << 52, 27 << 52):
                    ask = {k: (max(got[k][0], min(v) - room, 0), min(got[k][1], max(v) + room)) for k, v in enumerate(seen)}
                    if proved(c, x, lambda k: list(ask.values()) if k == x[2] else span(k), more, True): got = ask; break
            g = 40 if c == '384' else 46 if x[4] else 8      # rounded, so that the loops close
            new = [(a >> g << g, -(-b >> g) << g) for k, (a, b) in sorted(got.items())]
            s[x[2]] = [(min(a, u), max(b, v)) for (a, b), (u, v) in zip(new, s.get(x[2], new))]
        if s == old: return s, {k: v for k, v in more.items() if v}
    sys.exit('no end')

GROUPS = {'Plain': 'mul|wide|add|sub', 'Double': 'raise|double', 'Early': 'steps[012]', 'Late': 'steps[345]'}
OPTIONS = 'set_option maxRecDepth 100000\nset_option exponentiation.threshold 600\n'
def write():
    found, note = eval(open('planes.spans').read()), '-- Written by planes.py. Do not edit.\n'
    os.makedirs('Cuts', exist_ok=True)
    spans = note + 'import NistP.GoSmall.Asm.Pieces\nimport NistP.Spec.Params\nnamespace NistP.GoSmall.Asm.Cuts\nopen Isa\n'
    for c in LIMBS:
        s, more = found[c]
        span = lambda k: outer[c](k) if k < 200 else s[k]
        spans += '\ndef span%s : ℕ → List (ℕ × ℕ)\n' % c + ''.join('  | %d => [%s]\n' % (k, ', '.join('(%#x, %#x)' % r for r in span(k))) for k in [16, 17, 18] + sorted(s)) + '  | _ => []\n'
        spans += 'abbrev In%s (c : ℕ) (x : List W) (v : ZMod params%s.p) : Prop := Inside %s (span%s c) x v\n' % (c, c, AT[c], c)
        for g, which in GROUPS.items():
            out = ['# Written by planes.py. Do not edit.', 'table ../planes.fn', 'code NistP.GoSmall.Asm.PlanesCode NistP.GoSmall.Asm.cuts', 'namespace NistP.GoSmall.Asm.Cuts', 'kernel'] + head(c)
            lean = note + 'import NistP.GoSmall.Asm.Cuts.Spans\nimport NistP.GoSmall.Asm.Cuts.%s%s\nnamespace NistP.GoSmall.Asm.Cuts\nopen Isa\n%s\n' % (g, c, OPTIONS)
            for x in filter(lambda x: re.match(which, x[0]), every()):
                out += stage(c, x, span, more)
                n, k = x[0] + '_' + c, range(len(x[1]))
                lean += ('theorem %s.means (F : Calls) {%s} %s : In%s %d (cuts.%s.eval F (List.flatten [%s])) (%s) :=\n  inside (%s.refines F) [%s] (by simp only [List.map]; decide +kernel) (by decide +kernel) ((List.length_map _).trans (by decide +kernel)) (%s)\n'
                         '    (by obtain ⟨_, e, h⟩ := %s.steps %s; exact h.trans (by rw [e]; try ring_nf))\n') % (
                    n, ' '.join('x%d v%d' % (i, i) for i in k), ' '.join('(h%d : In%s %d x%d v%d)' % (i, c, x[1][i][1], i, i) for i in k), c, x[2], n, ', '.join('x%d' % i for i in k), expr(x, more), n,
                    ', '.join('(x%d, span%s %d, v%d)' % (i, c, x[1][i][1], i) for i in k), ''.join('List.forall_mem_cons.2 ⟨h%d, ' % i for i in k) + 'nofun' + '⟩' * len(k), n, ' '.join('v%d' % i for i in k))
            open('Cuts/%s%s.stages' % (g.lower(), c), 'w').write('\n'.join(out) + '\n')
            open('Cuts/Means%s%s.lean' % (g, c), 'w').write(lean + '\nend NistP.GoSmall.Asm.Cuts\n')
            r = subprocess.run([sys.executable, '../../../tools-machine/stage.py', 'lean', 'Cuts/%s%s.stages' % (g.lower(), c), '-o', 'Cuts'], capture_output=True, text=True)
            print(g, c, r.stdout.count(': PROVED'), 'of', '\n'.join(out).count('\nstage '), r.stderr[-300:])
            for x in os.listdir('Cuts/' + g.lower() + c):
                if x.endswith('.spec'): os.remove('Cuts/%s%s/%s' % (g.lower(), c, x))
    open('Cuts/Spans.lean', 'w').write(spans + '\nend NistP.GoSmall.Asm.Cuts\n')

def turn(c, loop):
    """what the parts do to residues"""
    L, n, ps, steps, more = LIMBS[c], loop + c, parts(c, loop), loop == 'steps', eval(open('planes.spans').read())[c][1]
    names, place = ' '.join(x[0] for x in ROUNDS[loop]).split(), ps[0][4]
    cls = lambda v: OTHERS[v][1] if v in OTHERS else result(loop, *divmod(names.index(v), 4))
    group = lambda v: 'group %d %d' % (L, place(v)[0] // L)
    els = lambda z, vs, k=cls: 'Els In%s %d %s [%s]' % (c, L, z, ', '.join('(%d, %d)' % (place(v)[0] // L, k(v)) for v in vs))
    def through(ps, have):
        text = ''
        for j, (a, b, l, keep, _) in enumerate(ps):
            new = {}
            for i, (x, ins, out) in enumerate(l):
                v, m = 'v%d_%d' % (j, i), more.get(x[2], 0)
                text += '  obtain ⟨%s, e%s⟩ : ∃ u, u = %s := ⟨_, rfl⟩\n' % (v, v, re.sub(r'v(\d+)', lambda q: have[x[1][int(q[1])][0]][1], expr(x, {})))
                text += '  have h%s : In%s %d (pick z%d (group %d %d)) (%s%s) := (Cuts.%s_%s.means quiet %s).as (m%d.made %d rfl (given_fn (by kernel_rfl)) fun _ => List.length_map _) (by rw [e%s]; try ring)\n' % (
                    v, c, x[2], j + 1, L, out[0] // L, v, ' + %d' % m if m else '', x[0], c, ' '.join(have[u][0] for u, _ in x[1]), j, i, v)
                new[names[out[0] // L] if x[7] else x[6]] = ('h' + v, v)
            for u in keep + [u for u in OTHERS if u in have]:
                text += '  have k%d_%s := %s.as (m%d.kept (l := %s) (by decide +kernel)) rfl\n' % (j, u, have[u][0], j, group(u))
                new[u] = ('k%d_%s' % (j, u), have[u][1])
            have = new
        return text, have
    state = ['z', 'e', 'X', 'w', 'b'] if steps else ['s', 'eta', 't', 'H']
    given = state + list(OTHERS) * steps
    opened = '  rcases h with ' + ''.join('_ | ⟨h%s, ' % v for v in given) + '⟨⟩' + '⟩' * len(given) + '\n'
    close = lambda have, by: '  exact ' + ''.join('.cons (%s.as rfl (by %s)) (' % (have[v][0], by) for v in state) + '.nil' + ')' * len(state) + '\n'
    text = 'set_option exponentiation.threshold 600\nopen Cuts\n\n'
    if not steps:
        body, have = through(ps[:1], {v: ('h' + v, v) for v in given})
        text += 'theorem %s.enter {z0 z1 s eta t H} (m0 : Moves given %d %s.start z0 z1) (h : %s [s, eta, t, H]) : %s [s, eta, t, H] := by\n%s%s%s\n' % (
            n, 12 * L, n, els('z0', state, lambda v: 17), els('z1', state), opened, body, close(have, 'subst_vars; ring'))
    ps = ps[1 - steps:]
    body, have = through(ps, {v: ('h' + v, v) for v in given})
    goal = ('let q := (Trace.ring _).turn ⟨z, e, X, w, b⟩ m (x, n) v; %s [q.z, q.e, q.X, q.w, q.b]' if steps else 'let q := (Trace.ring _).double ((Trace.ring _).plane s eta t H); %s [q.σ, q.η, q.t, q.w + q.σ]') % els('y', state)
    text += 'def %s.classes : List ℕ := %s\n' % (n, [cls(v) for v in state])
    text += 'theorem %s.turn {z0 y %s} (g : Goes given %d [%s] z0 y) (h : %s [%s]) :\n    %s := by\n' % (
        n, ' '.join(given), (len(names) + 4) * L, ', '.join('%s.part%d' % (n, j) for j in range(len(ps))), els('z0', given), ', '.join(given), goal)
    text += '  obtain ⟨%s, (e0 : y = z%d)⟩ := g\n  rw [e0]\n' % (', '.join('z%d, m%d' % (j + 1, j) for j in range(len(ps))), len(ps)) + opened
    if steps: body += '  obtain ⟨h, rfl⟩ : ∃ h, b = h + X := ⟨b - X, by ring⟩\n  obtain ⟨N, rfl⟩ : ∃ N, w = N + m * e := ⟨w - m * e, by ring⟩\n'
    return text + body + close(have, 'subst_vars; simp only [SmallBase.Ops.turn, SmallBase.Ops.double, SmallBase.Ops.plane, SmallBase.Ops.dbl, Trace.ring]; ring')

def loops():
    """the descriptions of the loops, and a module for each check"""
    os.makedirs('Loops', exist_ok=True)
    note = '-- Written by planes.py. Do not edit.\n'
    top = 'namespace NistP.GoSmall.Asm.Planes\nopen Isa\nset_option Elab.async false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
    def put(name, imports, body): open('Loops/%s.lean' % name, 'w').write(note + ''.join('import NistP.GoSmall.%s\n' % i for i in imports) + top + body + '\nend NistP.GoSmall.Asm.Planes\n')
    text = ''
    for c, L in LIMBS.items():
        at = next(i for i, x in enumerate(code('Lgo_product%sx4_local' % c)[0]) if x[:4] == 'test')
        text += 'def fence%s : Sym.Use := fence %d\n' % (c, entry('Lgo_product%sx4_local' % c) + at)
        group = lambda l: 'group %d %d' % (L, l[0] // L)
        for loop in ROUNDS:
            n, ps, steps = loop + c, parts(c, loop), loop == 'steps'
            text += 'def %s : Loop := loop ifma.data.length %d %s %d %d %s %s %s fence%s %d\n' % (
                n, L, str(steps).lower(), entry('Lgo_' + n), ps[0][0], [x[0] for x in ps[1 - steps:]] + [ps[-1][1]], [(k - 16, v) for k, v in masks(code('Lgo_' + n)[0])], columns(c), c, settle(code('Lgo_' + n)[0]))
            lean = lambda ps: '[' + ', '.join('⟨cuts.%s_%s.id, %s, %s⟩' % (x[0], c, '[' + ', '.join(map(group, i)) + ']', group(o)) for x, i, o in ps) + ']'
            first = ([], list(range(24 * L))) if steps else (parts(c, loop)[0][2], [])
            text += 'def %s.start : List Piece × List Nat := (%s, %s)\n' % (n, lean(first[0]), first[1])
            ok = lambda seg, d, o: 'cutOk ifma %s (table cuts) (%s) %s %d (value%% (stepsOf ifma %s (%s))) = true := by kernel_decide\n' % (n, seg, d, o, n, seg)
            for j, (a, b, l, keep, place) in enumerate(ps[1 - steps:]):
                text += 'def %s.part%d : List Piece × List Nat := (%s, %s)\n' % (n, j, lean(l), [i for k in keep for i in place(k)])
                put('%s%d' % (n.capitalize(), j), ['Asm.Loops.Code'], 'theorem %s.ok%d : %s' % (n, j, ok('%s.part %d' % (n, j), '%s.part%d' % (n, j), 2)))
            put(n.capitalize() + 'Ends', ['Asm.Loops.Code'],
                'theorem %s.first : %s' % (n, 'cutOk ifma %s (table cuts) (%s.first ifma.data.length) %s.start 0 0 = true := by kernel_decide\n' % (n, n, n) if steps else ok(n + '.first ifma.data.length', n + '.start', 0)) +
                'theorem %s.heads : %s.headsOk ifma (value%% ((List.range 64).map fun m => stepsOf ifma %s (%s.head ifma.data.length (0x1f80 + m)))) = true := by kernel_decide\n' % (n, n, n, n) +
                'theorem %s.again : %s.againOk ifma 1032 (value%% (stepsOf ifma %s (%s.again ifma.data.length))) = true := by kernel_decide\n' % (n, n, n, n) +
                'theorem %s.last : endOk ifma %s %d (value%% (stepsOf ifma %s (%s.last ifma.data.length))) = true := by kernel_decide\n' % (n, n, (15 if steps else 4) * L, n, n) +
                'theorem %s.fine : %s.fine ifma.data.length = true := by kernel_decide\n' % (n, n))
            put('Turn' + n.capitalize(), ['Asm.PlanesCalls', 'Asm.Loops.Code'] + ['Asm.Cuts.Means%s%s' % (g, c) for g in (['Early', 'Late'] if steps else ['Double'])], turn(c, loop))
    put('Fences', ['Asm.Loops.Code'], ''.join('theorem fenced%s : fenceOk ifma fence%s.c.entry = true := by kernel_decide\n' % (c, c) for c in LIMBS) + 'theorem plain : cuts.all (·.all noAsserts) = true := by kernel_decide\n')
    put('Code', ['Asm.Eval', 'Asm.PlanesCode', 'Check.PlanesTurns'], text)

if sys.argv[1] == 'loops': loops()
if sys.argv[1] == 'cut': cut()
if sys.argv[1] == 'spans':
    with ThreadPoolExecutor() as t: open('planes.spans', 'w').write('{' + ',\n'.join("'%s': ({%s},\n %r)" % (c, ',\n'.join('%d: [%s]' % (k, ', '.join('(%#x, %#x)' % r for r in v)) for k, v in sorted(s.items())), m) for c, (s, m) in zip(LIMBS, t.map(find, LIMBS))) + '}\n')
if sys.argv[1] == 'write': write()
