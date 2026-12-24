#!/usr/bin/env python3
"""edge_cross.py [NAME.. | --jobs FILE.json]: a second reading of the C that the commands c_program read (NistP/Edge).

For each program: (1) the tokens that Lean's preprocessor gives under the named switches against those of the compiler's own
preprocessor with its own macros; (2) the program against one that is made here from clang's syntax tree of these tokens, in which
clang has settled all types and conversions; (3) sizes and offsets of structures against clang's; (4) the text and the types under the
headers of this system against those under Edge/include.  Programs are compared up to the
numbers of variables and the grouping of sequences.  A job may name several units (NistP/Edge/test/small.py).  Needs edgex (lake build edgex), clang and, for switches of gcc, gcc."""
import concurrent.futures, glob, hashlib, json, os, re, shlex, subprocess, sys, tempfile, traceback
sys.setrecursionlimit(100000)
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
inc = root + '/NistP/Edge/include'
edgex = os.environ.get('EDGEX', root + '/.lake/build/bin/edgex')
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|\.?\d(?:[eEpP][+-]|[\w.])*|\w+|<<=|>>=|\.\.\.|<<|>>|<=|>=|==|!=|&&|\|\||\+\+|--|->|[-+*/%&|^]=|##|\S')
OPS = {'|': 'or', '^': 'xor', '&': 'and', '==': 'eq', '!=': 'ne', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge', '<<': 'shl', '>>': 'shr',
       '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'mod'}
BASE = {'char': 8, 'signed char': 8, 'unsigned char': 8, 'short': 16, 'unsigned short': 16, 'int': 32, 'unsigned int': 32, 'long': 64,
        'unsigned long': 64, 'long long': 64, 'unsigned long long': 64, '__int128': 128, 'unsigned __int128': 128}
U64, I32, U128, I128 = ('int', 64, False), ('int', 32, True), ('int', 128, False), ('int', 128, True)
QUAD = ('vec', 2, 'quarters')      # four lanes of 32 bits, two in a word


class Unit:
    def __init__(s, tree, text, signed, switches=(), unit='', data=None, shared=None):
        """data and shared (the numbers of objects that other units can name) pass from unit to unit"""
        s.generic, s.switches, s.unit, s.statics, s.enum = '__edge_generic' in switches, switches, unit, set(), {}
        s.data, s.shared = [] if data is None else data, {} if shared is None else shared
        s.text, s.signed, s.types, s.recs, s.byid, s.glob, s.funcs, s.asserts = text, signed, {}, {}, {}, {}, [], []
        for d in tree['inner']:
            if d.get('isImplicit'): continue
            s.top(d)

    # types: (int, bits, signed), (ptr, t), (arr, t, n), (struct, name), (vec, n), (func,), (void,)
    def type(s, q):
        q = q.get('desugaredQualType', q['qualType']) if isinstance(q, dict) else q
        m = re.search(r'(?:__vector_size__|ext_vector_type)\((\d+)', q)
        if m: return QUAD if re.search(r'__vector_size__\(4 \* sizeof\((uint32_t|unsigned int|int)\)', q) else ('vec', int(m[1]))
        if re.fullmatch(r'typeof \(\*.*\) \*', q): return ('ptr', ('func',))      # checked at the cast
        q = re.sub(r'__attribute__\(\(sysv_abi\)\)|\b(const|volatile|restrict)\b', ' ', q)
        q = re.sub(r'struct (\w+::)?\(unnamed[^)]*?(\d+):(\d+)\)', r'struct at_\2_\3', q)
        m = re.match(r'\s*((?:struct )?(?:\(unnamed[^)]*\)|[\w ]*\w))\s*(.*)', q)
        name, rest = ' '.join(m[1].split()), m[2]
        if name.startswith('struct at_') and name not in s.recs: s.recs[name] = s.recs[s.last]      # first named by the declaration that defines it
        t = (('void',) if name == 'void' else ('int', BASE[name], s.signed if name == 'char' else 'unsigned' not in name) if name in BASE
             else ('struct', name) if name.startswith('struct ') else ('int', 32, False) if name.startswith('enum ') else s.types[name])
        return s.derive(t, rest.strip())

    def derive(s, t, r):
        while r.startswith('*'): t, r = ('ptr', t), r[1:].strip()
        inner = ''
        if r.startswith('(') and r[1:].strip().startswith('*'):
            depth = 0
            for i, c in enumerate(r):
                depth += (c == '(') - (c == ')')
                if not depth: break
            inner, r = r[1:i].strip(), r[i + 1:].strip()
        if r.startswith('('): t = ('func',)
        else:
            for n in reversed(re.findall(r'\[(\w*)\]', r)): t = ('arr', t, int(n) if n.isdigit() else None)
        return s.derive(t, inner) if inner else t

    def size(s, t):
        return {'int': lambda: t[1] // 8, 'ptr': lambda: 8, 'vec': lambda: 8 * t[1], 'arr': lambda: t[2] * s.size(t[1]), 'struct': lambda: s.recs[t[1]][1]}[t[0]]()
    def align(s, t): return s.align(t[1]) if t[0] == 'arr' else s.recs[t[1]][2] if t[0] == 'struct' else s.size(t)
    def parts(s, t, o=0):
        if t[0] == 'arr': return [p for i in range(t[2]) for p in s.parts(t[1], o + i * s.size(t[1]))]
        if t[0] == 'vec': return [(o + 8 * i, 8) for i in range(t[1])]
        if t[0] == 'struct': return [p for u, f in list(s.recs[t[1]][0].values())[:1 if s.recs[t[1]][3] else None] for p in s.parts(u, o + f)]
        return [(o, s.size(t))]
    def cleared(s, p, t):
        """zeros in the members, not in the padding"""
        runs = []
        for o, n in s.parts(t):
            if runs and sum(runs[-1]) == o: runs[-1][1] += n
            else: runs.append([o, n])
        return [('fill', s.shift(p, o), 0, n) for o, n in runs]

    def top(s, d):
        k = d['kind']
        if k == 'RecordDecl' and d.get('completeDefinition'):
            fields, o, a, union = {}, 0, 1, d.get('tagUsed') == 'union'
            for f in d['inner']:
                if f['kind'] == 'MayAliasAttr': continue
                if f['kind'] == 'RecordDecl': s.top(f); continue      # a member of a type without a name
                t = s.type(f['type']); b = s.align(t); at = 0 if union else -(-o // b) * b
                fields[f['name']] = (t, at); o = max(o, at + s.size(t)); a = max(a, b)
            s.last = 'struct ' + d.get('name', d['id'])
            s.recs[s.last] = (fields, -(-o // a) * a, a, union)
            if 'name' in d: s.check(s.last, s.last)
        elif k == 'TypedefDecl':
            if 'ownedTagDecl' in json.dumps(d) and 'struct ' + d['name'] not in s.recs and s.last.startswith('struct 0x'):
                s.types[d['name']] = ('struct', s.last); s.recs['struct ' + d['name']] = s.recs[s.last]; s.check(d['name'], s.last); s.last = ''
            else: s.types[d['name']] = s.type(d['type'])
        elif k == 'EnumDecl':
            s.asserts += ['_Static_assert(%s == %d, "");' % x for x in s.enumerators(d)]
            if 'name' in d: s.asserts.append('_Static_assert(sizeof(enum %s) == 4 && (enum %s)-1 > 0, "");' % (d['name'], d['name']))
        elif k == 'VarDecl' and d.get('storageClass') == 'extern':      # its place is kept until it is defined
            if d['name'] not in s.shared: s.shared[d['name']] = len(s.data); s.data.append([1])
            s.glob[d['id']] = s.shared[d['name']]
        elif k == 'VarDecl': s.static(d)
        elif k == 'FunctionDecl':
            if d.get('storageClass') == 'static': s.statics.add(d['name'])
            if any(x['kind'] == 'CompoundStmt' for x in d.get('inner', [])): s.function(d)

    def enumerators(s, d):
        n, out = 0, []
        for c in d['inner']:
            if 'inner' in c: n = int(c['inner'][0]['value'])
            s.enum[c['id']] = n; out.append((c['name'], n)); n += 1
        return out
    def linked(s, f): return s.unit * (f in s.statics) + f.replace('edge__builtin', '__builtin')

    def check(s, name, rec):
        f, n, a, _ = s.recs[rec]
        s.asserts += ['_Static_assert(sizeof(%s) == %d && _Alignof(%s) == %d, "");' % (name, n, name, a)]
        s.asserts += ['_Static_assert(__builtin_offsetof(%s, %s) == %d, "");' % (name, x, o) for x, (_, o) in f.items()]

    def aligned(s, d, t):      # two is a vector with aligned(8)
        return max([8 if re.match(r'two\b', d['type']['qualType']) else s.align(t)] + [int(re.search(r'\d+', s.source(x))[0]) for x in d.get('inner', []) if x['kind'] == 'AlignedAttr'])
    def source(s, d): return s.text[d['range']['begin']['offset']:d['range']['end']['offset'] + d['range']['end']['tokLen']]
    def string(s, e):
        b = eval('b' + re.sub(r'\\([0-7]{1,3})', lambda m: '\\x%02x' % int(m[1], 8), e['value'])) + b'\0'
        return list(b)

    def leaves(s, t, e, o=0):
        if e['kind'] == 'ImplicitValueInitExpr': return []
        if e['kind'] == 'StringLiteral' and t[0] == 'arr': return [(o + i, t[1], x) for i, x in enumerate(s.string(e)[:t[2]])]
        if e['kind'] != 'InitListExpr': return [(o, t, e)]
        items = e['array_filler'][1:] if 'array_filler' in e else e.get('inner', [])
        at = ([(t[1], i * s.size(t[1])) for i in range(len(items))] if t[0] == 'arr' else [(U64, 8 * i) for i in range(len(items))] if t[0] == 'vec'
              else list(s.recs[t[1]][0].values()))
        return [l for (u, f), x in zip(at, items) for l in s.leaves(u, x, o + f)]

    def static(s, d):
        t = s.type(d['type'])
        given = {o: x if isinstance(x, int) else s.rv(x) for e in d.get('inner', []) if 'Attr' not in e['kind'] for o, u, x in s.leaves(t, e)}
        room = lambda g: sum(int(re.search(r'\d+', x)[0]) for x in s.data[g][1:])
        out, pos = [], 0
        for o, n in s.parts(t) + [(s.size(t), 0)]:
            out += ['pad%d' % (o - pos)] * (pos < o)
            v = given.get(o, 0)
            out += ['%d:%s' % (n, v if isinstance(v, int) else v[1] if v[0] == 'fn' else '&%d[0,%d)+0' % (v[1], room(v[1])) if v[0] == 'glob' else v)] * (n > 0)
            pos = o + n
        outer = d.get('storageClass') != 'static'
        g = s.glob[d['id']] = s.shared.setdefault(d['name'], len(s.data)) if outer else len(s.data)
        s.data[g:g + 1] = [[s.aligned(d, t)] + out]

    # code
    ty = staticmethod(lambda t: '%s%d' % ('ui'[t[2]], t[1]))
    val = staticmethod(lambda t, n: n - (1 << t[1]) if t[2] and n >> (t[1] - 1) else n)
    def cast(s, a, b, c):
        if isinstance(c, int): return s.val(a, c) % (1 << b[1])
        return c if a == b else ('cast', s.ty(a), s.ty(b), c)
    def op(s, o, t, a, b):
        if isinstance(a, int) and isinstance(b, int):
            x, y = s.val(t, a), s.val(t, b)
            q = lambda: abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
            if not (o in ('div', 'mod') and y == 0 or o in ('shl', 'shr') and (b >= t[1] or o == 'shl' and x < 0)):
                r = dict(add=lambda: x + y, sub=lambda: x - y, mul=lambda: x * y, div=q, mod=lambda: x - y * q(), shl=lambda: x << b, shr=lambda: x >> b,
                         xor=lambda: x ^ y, eq=lambda: x == y, ne=lambda: x != y, lt=lambda: x < y, le=lambda: x <= y, gt=lambda: x > y,
                         ge=lambda: x >= y, **{'and': lambda: x & y, 'or': lambda: x | y})[o]()
                if not t[2] or -(1 << t[1] - 1) <= r < 1 << t[1] - 1: return int(r) % (1 << t[1])
        return (o, s.ty(t), a, b)
    def choice(s, c, a, b): return (a if c else b) if isinstance(c, int) else ('ite', c, a, b)
    def step(s, n, t, p, i):
        if isinstance(i, int) and p[0] == 'step' and p[1] == n and isinstance(p[4], int):
            a, b = s.val(('int', int(p[2][1:]), p[2][0] == 'i'), p[4]), s.val(t, i)
            if a >= 0 and b >= 0: return ('step', n, 'u64', p[3], a + b)
        return ('step', n, s.ty(t), p, i)
    def shift(s, p, o): return s.step(1, U64, p, o) if o else p
    def fresh(s): s.n += 1; return s.n - 1
    def T(s, e): return s.type(e['type'])
    def bare(s, e):
        while e['kind'] in ('ParenExpr', 'ConstantExpr') or e.get('opcode') == '__extension__': e = e['inner'][0]
        return e
    def promoted(s, e):
        t, c = s.T(e), s.rv(e)
        return (I32, s.cast(t, I32, c)) if t[1] < 32 else (t, c)
    def writes(s, c): return isinstance(c, tuple) and (c[0] in ('set', 'store', 'call', 'copy', 'fill') or any(map(s.writes, c[1:])))
    def loads(s, c): return isinstance(c, (tuple, list)) and (c[0] == 'load' or any(map(s.loads, c)))

    def lv(s, e):
        """('var', x) or ('mem', address, whole, member)"""
        e = s.bare(e); k, i = e['kind'], e.get('inner')
        if k == 'DeclRefExpr':
            d = e['referencedDecl']['id']
            return ('mem', ('glob', s.glob[d]), True, False) if d in s.glob else ('mem', ('get', s.var[d]), True, False) if d in s.objects else ('var', s.var[d])
        if k == 'StringLiteral':
            s.data.append([1] + ['1:%d' % x for x in s.string(e)])
            return ('mem', ('glob', len(s.data) - 1), True, False)
        if k == 'UnaryOperator' and e['opcode'] == '*': return ('mem', s.rv(i[0]), False, False)
        if k == 'MemberExpr':
            t = s.T(i[0])
            return ('mem', s.shift(s.rv(i[0]) if e['isArrow'] else s.address(i[0])(), s.recs[(t[1] if e['isArrow'] else t)[1]][0][e['name']][1]), False, True)
        if k == 'ArraySubscriptExpr':
            t = s.T(i[0])
            p = ('narrow', s.lv(i[0])[1], s.size(t)) if t[0] == 'vec' else s.rv(i[0])
            u, c = s.promoted(i[1])
            return ('mem', s.step(s.size(s.T(e)), u, p, c), False, False)
        if k == 'CompoundLiteralExpr':
            t = s.T(e); x = s.temporary(t)
            return ('mem', ('seq', *s.cleared(('get', x), t), *[s.into(('mem', s.shift(('get', x), o)), u, y) for o, u, y in s.leaves(t, i[0])], ('get', x)), False, False)
        raise Exception('place: ' + k)

    def temporary(s, t):
        x = s.fresh(); s.temps.insert(0, ('scope', x, s.size(t), s.align(t)))
        return x
    def address(s, e):
        """of a structure; the result of a call gets its place when the function that is returned is called"""
        e = s.bare(e)
        if e['kind'] == 'ConditionalOperator':      # the one that is chosen is read where it lies
            c, a, b = s.test(e['inner'][0]), s.address(e['inner'][1]), s.address(e['inner'][2])
            x = s.choice(c, a(), b())
            return lambda: x
        if e['kind'] != 'CallExpr':
            a = s.lv(e['inner'][0] if e.get('castKind') == 'LValueToRValue' else e)[1]
            return lambda: a
        _, f, args = s.call(e)
        def placed(): x = ('get', s.temporary(s.T(e))); return ('seq', ('call', f, ('arg', x, args)), x)
        return placed

    def joined(s, lo, hi): return s.op('or', U128, s.op('shl', U128, s.cast(U64, U128, hi), 64), s.cast(U64, U128, lo))
    def read(s, l, t):
        if l[0] != 'var' and t[:2] == U128[:2]: return s.cast(U128, t, s.joined(('load', 8, l[1]), ('load', 8, s.shift(l[1], 8))))
        return ('get', l[1]) if l[0] == 'var' else ('load', s.size(t), l[1])
    def put(s, l, t, c):
        if l[0] != 'var' and t[:2] == U128[:2]:
            x = s.fresh(); w = s.cast(t, U128, ('get', x))
            return ('seq', ('set', x, c), ('store', 8, l[1], s.cast(U128, U64, w)), ('store', 8, s.shift(l[1], 8), s.cast(U128, U64, s.op('shr', U128, w, 64))), ('get', x))
        return ('set', l[1], c) if l[0] == 'var' else ('store', s.size(t), l[1], c)
    def lanes(s, e, n):
        e = s.bare(e); k, i = e['kind'], e.get('inner')
        if s.T(e)[0] != 'vec': return [s.cast(s.T(e), U64, s.rv(e))] * n
        if k == 'ImplicitCastExpr' and e['castKind'] == 'LValueToRValue': return s.held(s.lv(i[0]), n)
        if s.T(e) == QUAD:
            if e.get('castKind') == 'VectorSplat': return [s.rv(i[0]) * (2 ** 32 + 1)] * 2
            if k == 'InitListExpr': a, b, c, d = [s.cast(s.T(x), U64, s.rv(x)) for x in i]; return [s.paired(a, b), s.paired(c, d)]
            assert k == 'BinaryOperator' and s.T(i[0]) == s.T(i[1]) == QUAD, 'quarters'
            return s.quarters(e['opcode'], s.lanes(i[0], n), s.lanes(i[1], n))
        if k == 'ImplicitCastExpr' or e.get('castKind') == 'BitCast' and s.T(i[0]) == QUAD: return s.lanes(i[0], n)
        if k == 'CallExpr':
            r = s.call(e)
            if isinstance(r, list): return r
            t, w = s.fresh(), ('int', 64 * n, False)
            lane = lambda j: s.cast(w, U64, s.op('shr', w, ('get', t), 64 * j))
            return [('seq', ('set', t, r), lane(0)) if j == 0 else lane(j) for j in range(n)]
        if k == 'InitListExpr': return [s.cast(s.T(x), U64, s.rv(x)) for x in i] + [0] * (n - len(i))
        if k == 'UnaryOperator': return [s.op('xor', U64, x, 2 ** 64 - 1) for x in s.lanes(i[0], n)]
        return [s.op(OPS[e['opcode']], U64, a, b) for a, b in zip(s.lanes(i[0], n), s.lanes(i[1], n))]
    def paired(s, lo, hi): return s.op('or', U64, s.op('and', U64, lo, 2 ** 32 - 1), s.op('shl', U64, hi, 32))
    def quarters(s, o, x, y):
        f = {'+': lambda u, v: s.op('add', U64, u, v), '==': lambda u, v: s.op('sub', U64, 0, s.op('shr', U64, s.op('sub', U64, s.op('xor', U64, u, v), 1), 63))}[o]
        lo, hi = lambda c: s.op('and', U64, c, 2 ** 32 - 1), lambda c: s.op('shr', U64, c, 32)
        return [s.paired(f(lo(u), lo(v)), f(hi(u), hi(v))) for u, v in zip(x, y)]
    def held(s, l, n): return [('get', l[1] + k) if l[0] == 'var' else ('load', 8, s.shift(l[1], 8 * k)) for k in range(n)]
    def putv(s, l, cs):
        if l[0] == 'var': return ('seq', *[('set', l[1] + k, c) for k, c in enumerate(cs)])
        first = ()
        if s.loads(cs):
            x = [s.fresh() for _ in cs]
            first, cs = [('set', y, c) for y, c in zip(x, cs)], [('get', y) for y in x]
        return ('seq', *first, *[('store', 8, s.shift(l[1], 8 * k), c) for k, c in enumerate(cs)])
    def into(s, l, t, e, new=True):
        if t[0] == 'vec': return s.putv(l, s.lanes(e, t[1]))
        if t[0] != 'struct': return s.put(l, t, e if isinstance(e, int) else s.rv(e))
        e = s.bare(e)
        return s.call(e, l[1]) if e['kind'] == 'CallExpr' and new else ('copy', 'false', l[1], s.address(e)(), s.size(t))

    def intrinsic(s, f, args):
        """lanes of a call of an intrinsic, as ReadC.lean's intrinsic"""
        n = 4 if f.startswith('_mm256_') else 2
        m = 'maskz_' in f
        name = f[7 if n == 4 else 4:].replace('maskz_', '')
        k = s.rv(args[0]) if m else 2 ** n - 1
        a = args[1:] if m else args
        V = lambda e: s.lanes(e, n)
        I = lambda e: s.cast(s.T(e), U64, s.rv(e))
        def tern(i, x, y, z):
            lit = lambda v, one: v if one else s.op('xor', U64, v, 2 ** 64 - 1)
            t = [s.op('and', U64, s.op('and', U64, lit(x, j >> 2 & 1), lit(y, j >> 1 & 1)), lit(z, j & 1)) for j in range(8) if i >> j & 1]
            r = t[0] if t else 0
            for u in t[1:]: r = s.op('or', U64, r, u)
            return r
        def rot(x, c):
            if isinstance(c, int): return x if c % 64 == 0 else s.op('or', U64, s.op('shl', U64, x, c % 64), s.op('shr', U64, x, 64 - c % 64))
            q = s.op('and', U64, c, 63)
            return s.op('or', U64, s.op('shl', U64, x, q), s.op('shr', U64, s.op('shr', U64, x, 1), s.op('sub', U64, 63, q)))
        dw = lambda l, w: s.op('and', U64, s.op('shr', U64, l[w // 2], 32 * (w % 2)), 2 ** 32 - 1)
        def dwords(pick):
            out = []
            for j in range(n):
                (l, w), (q, v) = pick(2 * j), pick(2 * j + 1)
                out.append(l[w // 2] if l is q and w % 2 == 0 and v == w + 1 else s.op('or', U64, dw(l, w), s.op('shl', U64, dw(q, v), 32)))
            return out
        if name in ('loadu_si256', 'loadu_si128'): p = s.rv(a[0]); r = [('load', 8, s.shift(p, 8 * j)) for j in range(n)]
        elif name == 'setzero_si256': r = [0] * n
        elif name == 'set_epi64x': r = [I(x) for x in reversed(a)]
        elif name == 'set1_epi64x': r = [I(a[0])] * n
        elif name == 'ternarylogic_epi64': x, y, z = map(V, a[:3]); i = s.rv(a[3]); r = [tern(i, *t) for t in zip(x, y, z)]
        elif name in ('permute4x64_epi64', 'permutex_epi64'): x = V(a[0]); i = s.rv(a[1]); r = [x[i >> 2 * j & 3] for j in range(n)]
        elif name == 'shuffle_epi32': x = V(a[0]); i = s.rv(a[1]); r = dwords(lambda d: (x, d // 4 * 4 + (i >> 2 * (d % 4) & 3)))
        elif name == 'blend_epi32': x, y = V(a[0]), V(a[1]); i = s.rv(a[2]); r = dwords(lambda d: (y if i >> d & 1 else x, d))
        elif name == 'rolv_epi64': r = [rot(x, y) for x, y in zip(V(a[0]), V(a[1]))]
        elif name == 'rol_epi64': c = s.rv(a[1]); r = [rot(x, c) for x in V(a[0])]
        elif name == 'permutex2var_epi64': x, y, z = map(V, a); r = [(z if i // n & 1 else x)[i % n] for i in y]
        elif name == 'xor_epi64': r = [s.op('xor', U64, x, y) for x, y in zip(V(a[0]), V(a[1]))]
        elif name == 'unpacklo_epi64': r = [V(a[j % 2])[j // 2 * 2] for j in range(n)]
        elif name == 'unpackhi_epi64': r = [V(a[j % 2])[j // 2 * 2 + 1] for j in range(n)]
        elif name in ('storeu_si256', 'storeu_si128'): p = s.rv(a[0]); return ('seq', *[('store', 8, s.shift(p, 8 * j), c) for j, c in enumerate(V(a[1]))])
        elif name == 'zeroall': return 'unset'
        else: raise Exception('intrinsic ' + f)
        return [c if k >> j & 1 else 0 for j, c in enumerate(r)]

    def call(s, e, *first):
        d = s.bare(e['inner'][0])
        while d['kind'] == 'ImplicitCastExpr': d = d['inner'][0]
        if d.get('referencedDecl', {}).get('name', '').startswith('_mm'): return s.intrinsic(d['referencedDecl']['name'], e['inner'][1:])
        f = s.rv(e['inner'][0])
        a = [y for x in e['inner'][1:] for y in (s.lanes(x, s.T(x)[1]) if s.T(x)[0] == 'vec' else [s.address(x) if s.T(x)[0] == 'struct' else s.rv(x)])]
        a = [x() if callable(x) else x for x in a]
        own = {'memcpy': ('copy', 'false', *a), 'memset': ('fill', *a), '__builtin_memcpy': ('copy', 'false', *a), '__builtin_memset': ('fill', *a), '__builtin_alloca': ('alloca', *a), '__builtin_ctzll': ('ctz', 'u64', *a, 0),
               '__builtin_clzll': ('clz', 'u64', *a, 0), '__builtin_trap': 'stop', 'memmove': ('copy', 'true', *a), '__builtin_prefetch': ('probe', 1, *a)}
        if f[0] == 'fn' and f[1] in own: return own[f[1]]
        r = 'nil'
        for x in reversed([*first, *a]): r = ('arg', x, r)
        return ('call', f, r)

    def test(s, e):
        e = s.bare(e); i = e.get('inner')
        if e.get('opcode') == '&&': return s.choice(s.test(i[0]), s.test(i[1]), 0)
        if e.get('opcode') == '||': return s.choice(s.test(i[0]), 1, s.test(i[1]))
        if e['kind'] == 'ImplicitCastExpr' and e['castKind'] == 'IntegralCast' and s.T(i[0])[1] < 32: return s.rv(i[0])
        return s.rv(e)
    def bit(s, e): return s.rv(e) if s.bare(e).get('opcode') in ('&&', '||', '!', '==', '!=', '<', '<=', '>', '>=') else s.choice(s.test(e), 1, 0)

    def change(s, e, f, old=False, drop=False):
        l, t, first = s.lv(e), s.T(e), ()
        if l[0] == 'mem' and s.writes(l[1]):
            x = s.fresh(); first, l = (('set', x, l[1]),), ('mem', ('get', x))
        c = s.put(l, t, f(s.read(l, t)))
        if old and not drop:
            x = s.fresh(); c = ('seq', ('set', x, s.read(l, t)), c, ('get', x))
        return ('seq', *first, c) if first else c

    def drop(s, e):
        e = s.bare(e); k, i, o = e['kind'], e.get('inner'), e.get('opcode')
        if o == ',': return ('seq', s.drop(i[0]), s.drop(i[1]))
        if o in ('++', '--'): return s.rv(e, True)
        if k == 'CallExpr' and s.T(e)[0] == 'struct': return s.address(e)()
        if k == 'ImplicitCastExpr' and e['castKind'] == 'LValueToRValue' and s.lv(i[0])[0] == 'mem': return ('probe', s.size(s.T(e)), s.lv(i[0])[1])
        if e.get('valueCategory') == 'lvalue':
            l = s.lv(e)
            return ('get', l[1]) if l[0] == 'var' else ('probe', s.size(s.T(e)), l[1])
        return s.rv(e)

    def rv(s, e, drop=False):
        e = s.bare(e); k, i, o = e['kind'], e.get('inner'), e.get('opcode')
        t = s.T(e)
        if k in ('IntegerLiteral', 'CharacterLiteral'): return int(e['value'])
        if k == 'DeclRefExpr':
            d = e['referencedDecl']
            return ('fn', s.linked(d['name'])) if d['kind'] == 'FunctionDecl' else s.enum[d['id']]
        if k == 'MemberExpr': return s.read(s.lv(e), t)
        if k == 'OffsetOfExpr':
            rec, x = re.fullmatch(r'__builtin_offsetof\s*\((.*),\s*(\w+)\s*\)', s.source(e), re.S).groups()
            return s.recs[s.type(rec)[1]][0][x][1]
        if k == 'UnaryExprOrTypeTraitExpr': return s.size(s.type(e['argType']) if 'argType' in e else s.T(i[0]))
        if k in ('ImplicitCastExpr', 'CStyleCastExpr'):
            c = e['castKind']
            if c == 'LValueToRValue': return s.read(s.lv(i[0]), t)
            if c == 'ArrayToPointerDecay':
                l = s.lv(i[0])
                return l[1] if l[2] else ('narrow', l[1], s.size(s.T(i[0])))
            if c == 'IntegralCast': return s.cast(s.T(i[0]), t, s.rv(i[0]))
            if c == 'ToVoid': return s.drop(i[0])
            if c == 'IntegralToPointer' and s.bare(i[0])['kind'] == 'StmtExpr':      # a pointer to a function, read as a word through a vector register
                _, _, a, b, r = s.bare(i[0])['inner'][0]['inner']
                name = lambda x: s.bare(x['inner'][0] if x['kind'] == 'ImplicitCastExpr' else x)['referencedDecl']['id']
                assert s.T(a['inner'][1]) == t and ''.join(e['type']['qualType'].split()) == 'typeof(*(%s))*' % ''.join(s.source(a['inner'][1]).split()), 'another type'
                assert name(a['inner'][0]) == name(b['inner'][1]) and name(b['inner'][0]) == name(r), 'another word'
                return s.rv(i[0])
            if c == 'IntegralToPointer': return ('toPtr', s.rv(i[0]))
            if c == 'PointerToIntegral': return ('toInt', s.rv(i[0]))
            if c in ('NoOp', 'BitCast', 'NullToPointer', 'FunctionToPointerDecay'): return s.rv(i[0])
            raise Exception('cast: ' + c)
        if k == 'CallExpr':
            d = s.bare(i[0])
            while d['kind'] == 'ImplicitCastExpr': d = d['inner'][0]
            if d.get('referencedDecl', {}).get('name') == '__builtin_constant_p':
                return int(s.current == 'fastp_w_ld') if s.generic else ('call', ('fn', '__edge_constant_p'), ('arg', 'SITE', 'nil'))
            return s.call(e)
        if k == 'StmtExpr': return ('seq', *[c for x in i[0]['inner'][:-1] for c in s.item(x)], s.rv(i[0]['inner'][-1]))
        if k == 'ConditionalOperator': return s.choice(s.test(i[0]), s.rv(i[1]), s.rv(i[2]))
        if k == 'UnaryOperator':
            if o == '&':
                l = s.lv(i[0])
                return ('narrow', l[1], s.size(s.T(i[0]))) if l[3] else l[1]
            if o in ('++', '--'):
                if t[0] == 'ptr': return s.change(i[0], lambda x: s.step(s.size(t[1]) * (1 if o == '++' else -1), I32, x, 1), e['isPostfix'], drop)
                u = I32 if t[1] < 32 else t
                return s.change(i[0], lambda x: s.cast(u, t, s.op(OPS[o[0]], u, s.cast(t, u, x), 1)), e['isPostfix'], drop)
            if o == '!':
                if s.T(i[0])[0] == 'ptr': return ('ite', s.rv(i[0]), 0, 1)
                u, c = s.promoted(i[0])
                return s.op('eq', u, c, 0)
            return {'+': lambda c: c, '-': lambda c: s.op('sub', t, 0, c), '~': lambda c: s.op('xor', t, c, (1 << t[1]) - 1)}[o](s.rv(i[0]))
        if k == 'CompoundAssignOperator':
            if t[0] == 'vec':
                l = s.lv(i[0])
                if t == QUAD: return s.putv(l, s.quarters(o[:-1], s.held(l, 2), s.lanes(i[1], 2)))
                return s.putv(l, [s.op(OPS[o[:-1]], U64, a, b) for a, b in zip(s.held(l, t[1]), s.lanes(i[1], t[1]))])
            if t[0] == 'ptr':
                u, c = s.promoted(i[1])
                return s.change(i[0], lambda x: s.step(s.size(t[1]) * (1 if o == '+=' else -1), u, x, c))
            u, c = s.type(e['computeLHSType']), s.rv(i[1])
            return s.change(i[0], lambda x: s.cast(s.type(e['computeResultType']), t, s.op(OPS[o[:-1]], u, s.cast(t, u, x), c)))
        if k == 'BinaryOperator':
            if o == ',': return ('seq', s.drop(i[0]), s.rv(i[1]))
            if o == '=': return s.into(s.lv(i[0]), t, i[1], False)
            if o == '&&': return s.choice(s.test(i[0]), s.bit(i[1]), 0)
            if o == '||': return s.choice(s.test(i[0]), 1, s.bit(i[1]))
            u = s.T(i[0])
            if u[0] != 'ptr':
                r = s.op(OPS[o], u, s.rv(i[0]), s.rv(i[1]))
                match r:      # the words up to the next cache line, which a switch names
                    case ('and', 'u64', ('div', 'u64', ('sub', 'u64', 0, ('toInt', _)), 8), 7): return [k for k in range(8) if 'skew%d' % k in s.switches][0]
                return r
            if o in ('==', '!='): return ('ite', s.rv(i[0]), int(o == '!='), int(o == '=='))
            p = s.rv(i[0]); w, c = s.promoted(i[1])
            return s.step(s.size(u[1]) * (1 if o == '+' else -1), w, p, c)
        raise Exception('value: ' + k)

    def declare(s, d):
        """statements, and the heads of scopes"""
        if d['kind'] == 'EnumDecl':
            s.enumerators(d); return []
        if d.get('storageClass') == 'static': s.static(d); return []
        t, init = s.type(d['type']), [x for x in d.get('inner', []) if 'Attr' not in x['kind']] if 'init' in d else []
        x = s.var[d['id']] = s.n
        s.n += t[1] if t[0] == 'vec' else 1
        if t[0] not in ('arr', 'struct') and d['id'] not in s.taken:
            return [s.into(('var', x), t, init[0])] if init else [('set', x + k, 'unset') for k in range(s.n - x)]
        s.objects.add(d['id'])
        if t[0] == 'arr' and t[2] is None:
            n = re.search(r'\[(\w+)\]', d['type']['qualType'])[1]
            return [('scope', x, ('mul', "u64'", ('get', s.names[n]), s.size(t[1])), s.aligned(d, t))]
        given = s.leaves(t, init[0]) if init else []
        zeros = init and sum(s.size(u) for _, u, _ in given) < s.size(t)
        puts = [s.into(('mem', s.shift(('get', x), o)), u, e, len(given) == 1 and u == t) for o, u, e in given]
        return [('scope', x, s.size(t), s.aligned(d, t))] + (s.cleared(('get', x), t) if zeros else []) + [p for p in puts if not (zeros and p[-1] == 0)]

    def block(s, items):
        r = []
        for c in reversed(items): r = [c + (('seq', *r),)] if isinstance(c, tuple) and c[0] == 'scope' and len(c) == 4 else [c] + r
        return ('seq', *r)
    def item(s, e):
        if e.get('kind') != 'DeclStmt': return [s.stmt(e)]
        r = []
        for d in e['inner']:
            if d['kind'] == 'TypedefDecl': s.types[d['name']] = s.type(d['type']); continue
            r += s.declare(d)
            if d['id'] in s.var: s.names[d['name']] = s.var[d['id']]
        return r

    def stmt(s, e):
        if not e: return 'unset'
        k, i = e['kind'], e.get('inner', [])
        guard = lambda c: s.choice(c, 'unset', 'brk')
        if k == 'CompoundStmt': return s.block([c for x in i for c in s.item(x)])
        if k == 'NullStmt': return 'unset'
        if k == 'IfStmt': return s.choice(s.test(i[0]), s.stmt(i[1]), s.stmt(i[2]) if len(i) > 2 else 'unset')
        if k == 'WhileStmt': return ('loop', ('seq', guard(s.test(i[0])), s.stmt(i[1])), 'unset')
        if k == 'DoStmt': return ('loop', s.stmt(i[0]), guard(s.test(i[1])))
        if k == 'ForStmt':
            first = s.item(i[0]) if i[0].get('kind') == 'DeclStmt' else [s.drop(i[0])] if i[0] else []
            return s.block(first + [('loop', ('seq', guard(s.test(i[2]) if i[2] else 1), s.stmt(i[4])), s.drop(i[3]) if i[3] else 'unset')])
        if k == 'BreakStmt': return 'brk'
        if k == 'ContinueStmt': return 'cont'
        if k == 'ReturnStmt':
            if s.hidden: return ('seq', s.into(('mem', ('get', 0)), s.T(i[0]), i[0]), ('ret', 'unset'))
            if i and s.T(i[0])[0] == 'vec':
                n = s.T(i[0])[1]; w = ('int', 64 * n, False)
                l = [s.op('shl', w, s.cast(U64, w, c), 64 * j) for j, c in enumerate(s.lanes(i[0], n))]
                r = l[0]
                for c in l[1:]: r = s.op('or', w, r, c)
                return ('ret', r)
            return ('ret', s.rv(i[0]) if i else 'unset')
        if k == 'SwitchStmt':
            x, t, groups = s.fresh(), s.T(i[0]), []
            c = s.rv(i[0])
            for y in i[1]['inner']:
                if y['kind'] in ('CaseStmt', 'DefaultStmt'): groups.append([[], False, []])
                while y['kind'] in ('CaseStmt', 'DefaultStmt'):
                    if y['kind'] == 'CaseStmt': groups[-1][0].append(('eq', s.ty(t), ('get', x), s.rv(y['inner'][0])))
                    else: groups[-1][1] = True
                    y = y['inner'][-1]
                groups[-1][2].append(s.stmt(y))
            r = ([('seq', *g[2]) for g in groups if g[1]] + ['unset'])[0]
            for g in reversed([g for g in groups if not g[1]]):
                test = g[0][-1]
                for y in reversed(g[0][:-1]): test = ('ite', y, 1, test)
                r = ('ite', test, ('seq', *g[2]), r)
            return ('seq', ('set', x, c), ('loop', ('seq', r, 'brk'), 'unset'))
        if k == 'GCCAsmStmt':
            text = ''.join(re.findall(r'"([^"]*)"', re.search(r'\(\s*((?:"[^"]*"\s*)+)', s.source(e))[1])).strip()
            if text == 'xgetbv': return ('seq', *[s.put(s.lv(i[j]), s.T(i[j]), ('call', ('fn', text), ('arg', s.rv(i[2]), ('arg', j, 'nil')))) for j in (0, 1)])
            if text == r'.rept 64\n\tmovq %1, %0\n\t.endr': return s.put(s.lv(i[0]), U64, 0)      # stores of zero
            if 'aarch64' in s.switches:      # barriers, and PSTATE.DIT
                if text in ('.inst 0xd50330ff', r'dsb nsh\n\tisb') and not i: return 'unset'
                if text == r'mrs %0, s3_3_c4_c2_5\n\t.inst 0xd503415f': return s.put(s.lv(i[0]), U64, ('call', ('fn', '__edge_dit_on'), 'nil'))
                if text == 'msr s3_3_c4_c2_5, %0': return ('call', ('fn', '__edge_dit_set'), ('arg', s.rv(i[0]), 'nil'))
            if not (text == '' or text == 'lfence' and s.signed or re.match('vpxord|kxorw', text) and not i):
                src = s.source(e)
                words = re.findall(r'"([^"]*)"(\s*\()?', re.sub(r'"\s+"', '', src[src.find(':'):])) if ':' in src else []
                if r := s.parking(text, [w for w, e in words if e], i, [w for w, e in words if not e]): return r
                return s.table(text, [w for w, e in words if e], i, [w for w, e in words if not e])
            if not s.signed and re.search(r'""\s*:\s*:\s*"S"\s*\(\s*\w+\s*\)\s*\)$', s.source(e)) and s.rv(i[0])[0] == 'fn': return 'unset'
            def operand(x):
                if x['valueCategory'] != 'lvalue': return s.rv(x)
                l, t = s.lv(x), s.T(x)
                if t[0] == 'vec': return ('seq', *s.held(l, t[1]))
                if t[0] != 'arr': return s.read(l, t)
                a = l[1][1] if l[1][0] == 'toPtr' and l[1][1][0] == 'toInt' else l[1]      # "+m": the object is read anew
                a = a[1] if a[0] == 'toInt' else a
                return ('seq', *[('probe', 8, s.shift(a, 8 * k)) for k in range(s.size(t) // 8)])
            return ('seq', *[operand(x) for x in i])
        return s.drop(e)

    def parking(s, text, cons, ops, clobbers):
        """ReadC.lean's parking and clearing, written again"""
        m = re.fullmatch(r'xor \{%%\|\}(edx|rbx|r1[2-5]), \{%%\|\}\1' if s.signed else r'mov (x19|x2[0-8]), xzr|movi (v[89]|v1[0-5])\.16b, #0', text)
        if m and not ops:
            assert m[m.lastindex].replace('edx', 'rdx') in clobbers and ('cc' in clobbers) == s.signed, 'clobbers'
            return 'unset'
        word = lambda x: s.T(x)[0] == 'ptr' or s.T(x)[:2] == ('int', 64)
        if not s.signed or cons[:1] not in (['=x'], ['=r']) or s.lv(ops[0])[0] != 'var': return None
        x = s.lv(ops[0])[1]
        if text == 'movq {%1, %0|%0, %1}' and not clobbers:
            if cons in (['=x', 'r'], ['=x', 'm']) and s.T(ops[0]) == ('vec', 2) and word(ops[1]):
                return ('seq', ('set', x, s.read(s.lv(ops[1]), s.T(ops[1])) if cons[1] == 'm' else s.rv(ops[1])), ('set', x + 1, 0))
            if cons == ['=r', 'x'] and s.T(ops[1]) == ('vec', 2) and word(ops[0]): return ('set', x, s.lanes(ops[1], 2)[0])
        if text == 'lea {%1, %0|%0, %1}' and cons == ['=r', 'm'] and not clobbers and s.T(ops[0]) == ('ptr', s.T(ops[1])): return ('set', x, s.lv(ops[1])[1])
        if text == 'xor %k0, %k0' and cons == ['=r'] and clobbers == ['cc'] and s.T(ops[0])[:2] == ('int', 64): return ('set', x, 0)

    def table(s, text, cons, ops, clobbers):
        """the rows of ReadC.lean's asmTable, written again"""
        op = s.op
        word = lambda c: s.cast(U128, U64, c)
        wide = lambda c: s.cast(U64, U128, c)
        high = lambda c: word(op('shr', U128, c, 64))
        mul = lambda a, b: op('mul', U128, wide(a), wide(b))
        def smul(a, b):
            sx = lambda x: ('cast', "i64'", 'u128', ('cast', 'u64', "i64'", x))
            return op('mul', U128, sx(a), sx(b))
        halves = lambda o, a, b: [word(op(o, U128, a, b)), high(op(o, U128, a, b))]
        cout = lambda a, b, c: high(op('add', U128, op('add', U128, wide(a), wide(b)), wide(c)))
        bout = lambda a, b, c: op('and', U64, high(op('sub', U128, op('sub', U128, wide(a), wide(b)), wide(c))), 1)
        nz = lambda c: op('ne', U64, op('and', U64, c, 0xffffffff), 0)
        def shl(v):
            c = op('and', U64, v[2], 63)
            return [('ite', op('eq', U64, c, 0), v[0], op('or', U64, op('shl', U64, v[0], c), op('shr', U64, v[1], op('sub', U64, 64, c))))]
        def shr(v):
            c = op('and', U64, v[2], 63)
            t = s.cast(I128, U128, op('shr', I128, s.cast(U128, I128, s.joined(v[0], v[1])), c))
            return [word(t), high(t)]
        m = lambda i, j: [word(mul(i, j)), high(mul(i, j))]
        rows = {'mul %4\n\tadd {%2, %0|%0, %2}\n\tadc {%3, %1|%1, %3}': lambda v: halves('add', s.joined(v[0], v[1]), mul(v[2], v[4])) + m(v[2], v[4]),
                'mulx {%5, %2, %3|%3, %2, %5}\n\tadd {%2, %0|%0, %2}\n\tadc {%3, %1|%1, %3}': lambda v: halves('add', s.joined(v[0], v[1]), mul(v[4], v[5])) + m(v[4], v[5]),
                'mulx {%3, %0, %1|%1, %0, %3}': lambda v: m(v[2], v[3]), 'mul{q|} %3': lambda v: m(v[2], v[3]),
                'imul{q|} %3': lambda v: [word(smul(v[2], v[3])), high(smul(v[2], v[3]))],
                'shld{q|} {%2, %1, %0|%0, %1, %2}': shl, 'shrd{q|} {%2, %1, %0|%0, %1, %2}\n\tsar{q|} {%2, %1|%1, %2}': shr,
                'mov{q %c2(,%1,1), %0| %0, [%1 * 1 + %c2]}': lambda v: [v[3]], 'mov{q (%1,%2,8), %0| %0, [%1 + %2 * 8]}': lambda v: [v[3]],
                'add {%2, %0|%0, %2}\n\tadc {%3, %1|%1, %3}': lambda v: halves('add', s.joined(*v[:2]), s.joined(*v[2:4])), 'sub {%2, %0|%0, %2}\n\tsbb {%3, %1|%1, %3}': lambda v: halves('sub', s.joined(*v[:2]), s.joined(*v[2:4])),
                'adds %0, %x2, %x3': lambda v: [op('add', U64, v[2], v[3]), cout(v[2], v[3], 0)],
                'cmp %w4, 1\n\tadcs %0, %x2, %x3': lambda v: [op('add', U64, op('add', U64, v[2], v[3]), nz(v[4])), cout(v[2], v[3], nz(v[4]))],
                'subs %0, %x2, %x3': lambda v: [op('sub', U64, v[2], v[3]), bout(v[2], v[3], 0)],
                'cmp wzr, %w4\n\tsbcs %0, %x2, %x3': lambda v: [op('sub', U64, op('sub', U64, v[2], v[3]), nz(v[4])), bout(v[2], v[3], nz(v[4]))]}
        rows.update({'vmovd {%%0, %%%%xmm%d|xmm%d, %%0}' % (n, n): (lambda v: []) for n in range(16, 32)})
        if text == '.byte 0xc5, 0xf8, 0x77': return 'unset'
        f = rows[text.replace('\\n', '\n').replace('\\t', '\t')]
        want = re.findall(r'%%(xmm\d+)', text) or ['cc'] * bool(re.search(r'\b(i?mul|add|sub|sh[lr]d)\b', text))
        assert [c for c in clobbers if c != 'memory'] == want, 'clobbers'
        value = lambda x: s.read(s.lv(x), s.T(x)) if x['valueCategory'] == 'lvalue' else s.rv(x)
        if text.startswith('vmovd'): assert value(ops[0]) == 0, 'a register is not cleared'
        if 'm' in cons:      # the load is from the address that %1 and %2 give
            i = value(ops[2])
            if 'i' in cons: i = i // 8 if isinstance(i, int) and i % 8 == 0 and i < 2 ** 31 else i[3] if i[:3] == ('mul', 'u64', 8) else None
            assert s.T(ops[1])[0] == 'ptr' and s.lv(ops[3])[:2] == ('mem', s.step(s.size(s.T(ops[1])[1]), s.T(ops[2]), value(ops[1]), i)), 'address'
        for k, (c, x) in enumerate(zip(cons, ops)):
            bits = [32] if c[:4] == '=@cc' or '%%w%d' % k in text or text.startswith('vmovd') else [32, 64] if c in 'Ji' else [64]
            assert 'm' in cons and k == 1 or s.T(x)[0] == 'int' and s.T(x)[1] in bits, 'width'
        def spot(a):      # outputs: variables, or fixed places in objects of the function, all apart
            if a[0] == 'narrow': return spot(a[1])
            if a[0] == 'step': x, o = spot(a[3]); return x, o + a[1] * s.val(('int', int(a[2][1:]), a[2][0] == 'i'), a[4])
            assert a[0] == 'get' and a[1] in [s.var[d] for d in s.objects], 'output'
            return a[1], 0
        places = [(l[1], 0) if l[0] == 'var' else spot(l[1]) for l in (s.lv(x) for c, x in zip(cons, ops) if c[0] in '=+')]
        assert all(x != y or abs(o - p) >= 8 for k, (x, o) in enumerate(places) for y, p in places[:k]), 'outputs'
        first, vals = [], []
        for c, x in zip(cons, ops):
            if c.startswith('='): vals.append('unset'); continue
            v = value(x)
            if s.T(x)[0] != 'ptr': v = s.cast(s.T(x), U64, v)
            t = s.fresh(); first.append(('set', t, v)); vals.append(('get', t))
        news = f(vals)
        puts = [s.put(s.lv(x), s.T(x), s.cast(U64, s.T(x), c)) for x, c in zip(ops, news)]
        return ('seq', *first, *puts)

    def function(s, d):
        def walk(e):
            if e.get('opcode') == '&' and e['kind'] == 'UnaryOperator' and s.bare(e['inner'][0])['kind'] == 'DeclRefExpr':
                s.taken.add(s.bare(e['inner'][0])['referencedDecl']['id'])
            if e.get('kind') != 'UnaryExprOrTypeTraitExpr':
                for x in e.get('inner', []) + e.get('array_filler', []): walk(x)
        s.var, s.objects, s.taken, s.names, s.temps, s.current = {}, set(), set(), {}, [], d['name']
        walk(d)
        s.hidden = s.type(d['type']['qualType'].split('(')[0])[0] == 'struct'
        ps = [p for p in d['inner'] if p['kind'] == 'ParmVarDecl']
        width = lambda p: s.type(p['type'])[1] if s.type(p['type'])[0] == 'vec' else 1
        s.n = s.hidden + sum(map(width, ps))
        first, held = [], []
        for k, p in enumerate(ps):
            x = s.var[p['id']] = s.hidden + sum(map(width, ps[:k]))
            q, t = p['type']['qualType'], s.type(p['type'])
            n = re.search(r'\[\s*(?:restrict\s*)?(\d+)\s*\]$', s.source(p))
            if t[0] == 'ptr': held.append((('get', x), 'restrict' in q, q.startswith('const'), n and int(n[1]) * s.size(t[1])))
        if any(h[1] for h in held):
            first += [('set', x[1], ('narrow', x, ('ite', ('lt', 'u64', ('span', x), n), ('span', x), n) if n else ('span', x))) for x, _, _, n in held]
            first += [('apart', a[0], ('span', a[0]), b[0], ('span', b[0])) for k, a in enumerate(held) for b in held[k + 1:] if (a[1] or b[1]) and not (a[2] and b[2])]
        for p in ps:
            t = s.type(p['type'])
            if p['id'] in s.taken or t[0] == 'struct':
                x, n = s.var[p['id']], s.size(t)
                y = s.var[p['id']] = s.fresh(); s.objects.add(p['id'])
                first += [('scope', y, n, s.align(t)), ('copy', 'false', ('get', y), ('get', x), n) if t[0] == 'struct' else ('store', n, ('get', y), ('get', x))]
        empty = 'empty:' + d['name'] in s.switches and d['type']['qualType'].startswith('void (void)')
        body = 'unset' if empty else s.stmt([x for x in d['inner'] if x['kind'] == 'CompoundStmt'][0])
        body = s.block(s.temps + first + [body])
        s.funcs.append((s.linked(d['name']), s.hidden + sum(map(width, ps)), body))


def parse(text):
    stack = [[]]
    for t in re.findall(r'[()]|[^\s()]+', text):
        if t == '(': stack.append([])
        elif t == ')': x = tuple(stack.pop()); stack[-1].append(x)
        else: stack[-1].append(int(t) if re.fullmatch(r'-?\d+', t) else t)
    return stack[0][0]


def normal(params, c):
    seen = {k: k for k in range(params)}
    def go(c):
        if not isinstance(c, tuple): return c
        if c[0] == 'seq':
            l = [y for x in map(go, c[1:]) for y in (x[1:] if isinstance(x, tuple) and x[0] == 'seq' else [x])]
            l = [x for x in l if x != 'unset']
            return 'unset' if not l else l[0] if len(l) == 1 else ('seq', *l)
        if c[0] in ('get', 'set', 'scope'): return (c[0], seen.setdefault(c[1], len(seen)), *map(go, c[2:]))
        if c[:2] == ('call', ('fn', '__edge_constant_p')): return ('call', ('fn', '__edge_constant_p'), ('arg', 'SITE', 'nil'))
        return (c[0], *map(go, c[1:]))
    return go(c)


def differ(a, b):
    if isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0]:
        for x, y in zip(a, b):
            if x != y: return differ(x, y) if max(len(str(x)), len(str(y))) > 200 else (a if len(str(a)) < 600 else x, b if len(str(a)) < 600 else y)
    return str(a)[:600], str(b)[:600]


def cross(switches, files, units=1):
    """None, or what differs; the first files are the units"""
    run = lambda *a, **k: subprocess.run(a, capture_output=True, text=True, **k)
    files = [os.path.realpath(f) for f in files]
    sw, stubs = switches.split(), sorted(glob.glob(inc + '/*.h'))
    other = '!__x86_64__' in sw      # neither of the two: RISC-V stands for it
    target = ['--target=%s-linux-gnu' % ('riscv64' if other else 'aarch64' if 'aarch64' in sw else 'x86_64')]
    flags = ['-O2' if 'optimised' in sw else '-O0'] + ['-mavx512f', '-mavx512vl'] * ('x86Avx512' in sw) + ['-mbranch-protection=bti'] * ('__ARM_FEATURE_BTI_DEFAULT=1' in sw) + ['-D' + x for x in sw if x[0].isupper() or x == '__APPLE__'] + ['-U__ELF__'] * ('!__ELF__' in sw)
    gcc = [x for x in sw if x.startswith('gcc')]
    if gcc:      # this machine's gcc, if it is that one; else clang with that one's macros
        own = run('gcc', '-dumpmachine').stdout[:3] == target[0][9:12] and run('gcc', '-dumpversion').stdout.startswith(gcc[0][3:])
        cc = ['gcc'] if own else ['clang', *target, '-U__clang__', '-D__GNUC__=' + gcc[0][3:], '-D__has_builtin(x)=%d' % (gcc[0] != 'gcc13'), '-w']
    else: cc = ['clang', *target]
    every, texts = files, []
    for files in ([f] + every[units:] for f in every[:units]):
        pre = run(*cc, *flags, '-E', '-P', '-nostdinc', '-I' + inc, *sorted({'-I' + os.path.dirname(f) for f in files}), '-include', inc + '/builtin.h', '-x', 'c', files[0])
        if pre.returncode: return pre.stderr
        text = re.sub(r'^\s*#pragma GCC (diagnostic|visibility|unroll).*$', '', pre.stdout, flags=re.M)
        mine = run(edgex, 'tokens', switches, *files, *stubs)
        a, b = TOKEN.findall(text), mine.stdout.split('\n')[:-1]
        if a != b:
            k = next((k for k, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            return 'tokens: %s | %s %s' % (' '.join(a[max(k - 9, 0):k + 9]), ' '.join(b[max(k - 9, 0):k + 9]), mine.stderr)
        with tempfile.TemporaryDirectory() as d:      # with the compiler's own headers, the text outside them is the same
            native = run(cc[0], '-dumpmachine').stdout[:3] == target[0][9:12]
            os.mkdir(d + '/last'); os.symlink(inc + '/string.h', d + '/last/string.h')
            open(d + '/cpuid.h', 'w').write('#include_next <cpuid.h>\n#undef __cpuid\n#undef __cpuid_count\n')
            dirs = sorted({'-I' + os.path.dirname(f) for f in files})
            real = ['-I' + d, *dirs] + ['-ffreestanding', '-nostdlibinc', '-idirafter', d + '/last'] * (not native)
            own = lambda *a: TOKEN.findall(''.join(part for f, part in re.findall(r'^# \d+ "(.*?)".*\n((?:(?!# \d).*\n)*)', run(*cc, *flags, '-E', *a, '-x', 'c', files[0]).stdout, re.M)
                                                   if os.path.realpath(f) in files))
            if own(*real) != own('-nostdinc', '-I' + d, '-I' + inc, *dirs) or not own(*real): return 'the headers of the system change the text'
            seen = {os.path.realpath(f) for f in run(*cc, *flags, '-M', *real, '-x', 'c', files[0]).stdout.replace('\\', ' ').split()[1:]}
            if any(os.path.dirname(f) == os.path.realpath(x[2:]) for f in seen - set(files) for x in dirs): return 'a file that is not named is included'
            open(d + '/t.c', 'w').write('#include <stdint.h>\n#include <string.h>\n#include <stddef.h>\n_Static_assert(__LP64__ && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "");\n' +
                                        ''.join(re.sub(r'#define.*|static inline |(?<=\)) \{.*', lambda m: ';' * (m[0][0] == ' '), open(f).read()) for f in stubs if 'std' in f or 'string' in f * native))
            if run(*cc, '-fsyntax-only', '-Werror', *real, d + '/t.c').returncode: return 'the headers of the system declare other types'
        texts.append(text)
    mine = run(edgex, 'exact', switches, *every, *stubs, env=dict(os.environ, UNITS=str(units)))
    if mine.returncode: return mine.stderr
    seen = os.path.join(os.environ.get('SEEN', '/nowhere'), hashlib.sha256(repr((texts, target, [x for x in flags if x[:2] != '-D'], mine.stdout)).encode()).hexdigest())
    if os.path.exists(seen): return      # the same text and reading have been compared
    data, shared, funcs = [], {}, []
    for f, text in zip(every, texts):
        text = re.sub(r'__builtin(?!_constant_p|_offsetof)', 'edge__builtin', text)
        with tempfile.TemporaryDirectory() as d:
            clang = ['clang', *target, *flags, '-w', '-fno-builtin', '-fsyntax-only', '-x', 'cpp-output', d + '/u.i']
            open(d + '/u.i', 'w').write(text)
            tree = run(*clang, '-Xclang', '-ast-dump=json')
            if tree.returncode: return tree.stderr[:2000]
            u = Unit(json.loads(tree.stdout), text, 'aarch64' not in sw and not other, sw, (os.path.basename(f) + ':') * (units > 1), data, shared)
            open(d + '/u.i', 'a').write('\n'.join(u.asserts) + '\n')
            if run(*clang).returncode: return 'layout of a structure'
            funcs += u.funcs
    head, *fs = re.split(r'^func ', mine.stdout, flags=re.M)
    if [l.split()[2:] for l in head.splitlines()] != [list(map(str, x)) for x in data]: return 'data'
    theirs = {f: (n, c) for f, n, c in funcs}
    names = [f.split()[0] for f in fs]
    if [f for f, _, _ in funcs if f in names or not f.split(':')[-1].startswith(('__', 'strlen'))] != names: return 'the functions: %s' % (set(names) ^ set(theirs))
    for f in fs:
        name, n, _, body = f.split(None, 3)
        a, b = normal(int(n), parse(body)), normal(*theirs[name])
        if a != b or int(n) != theirs[name][0]: return '%s: %s | %s' % (name, *differ(a, b))
    if 'SEEN' in os.environ: open(seen, 'w').close()


def programs():
    for f in sorted(glob.glob(root + '/NistP/**/*.lean', recursive=True)):
        text = open(f).read()
        if 'c_program ' not in text: continue
        for m in re.finditer(r'^c_program (\w+)(?: like \[.*?\])?((?:\s+"(?:\\.|[^"\\])*")+)', text, re.M):
            sw, *files = [json.loads(x) for x in re.findall(r'"(?:\\.|[^"\\])*"', m[2])]
            yield m[1], sw, [os.path.realpath(os.path.join(os.path.dirname(f), x)) for x in files]


def job(p):
    try: return cross(*p[1:])
    except Exception: return traceback.format_exc()[-700:]


if __name__ == '__main__':
    todo = json.load(open(sys.argv[2])) if sys.argv[1:2] == ['--jobs'] else [p for p in programs() if len(sys.argv) < 2 or p[0] in sys.argv]
    with tempfile.TemporaryDirectory() as os.environ['SEEN'], concurrent.futures.ProcessPoolExecutor(int(os.environ.get('JOBS', len(os.sched_getaffinity(0))))) as pool: r = list(pool.map(job, todo))
    for p, x in zip(todo, r): print(p[0], 'agrees' if x is None else 'DIFFERS ' + ' '.join(x.split()))
    sys.exit(any(x is not None for x in r))
