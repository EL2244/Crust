#!/usr/bin/env python3
"""parse.py WORK [SET..]: reads the C in code/SET with clang and compares what it reads with the trees under the claims printed*, which
build.py leaves in WORK/trees-SET.json. clang expands macros, resolves names and gives the types; the trees hold numbers for names.
What has no tree (prelude, header, workspace, the wrappers of the entries) is compared with the forms below. The rest of the text may
hold no directive, attribute or macro that could make another compiler or build read it differently.
Then faults are planted in the text, and each has to be refused. It needs clang 18. The last line is PASSED or begins with FAILED."""
import functools, json, os, re, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
sys.setrecursionlimit(100000)
CODE = os.path.dirname(os.path.realpath(__file__)) + '/../../code'
class Differs(Exception): pass
def need(ok, *why):
    if not ok: raise Differs(' '.join(str(w)[:160] for w in why))
def run(cmd, text):
    p = subprocess.run(cmd, input=text, capture_output=True, text=True)
    need(p.returncode == 0 and not p.stderr, 'compiler:', p.stderr)
    return p.stdout
def pairs(a, b, what):
    need(len(a) == len(b), 'number of', what, len(a), len(b)); return zip(a, b)
class Scope:
    """numbers of variables, arrays and lengths, to declarations"""
    def __init__(s, io=None): s.io, s.at = io, {}
    def declare(s, key, decl): need(key not in s.at, 'declared twice', key); s.at[key] = decl
    def block(s): t = Scope(s.io); t.at = dict(s.at); return t
    def same(s, key, decl): need(s.at.get(key, 0) == decl, 'another object than', key)
def deepest(defs, l):
    """bytes of local arrays along the deepest chain of calls"""
    n = 0
    for k, *p in l:
        if k == 'if': n = max(n, deepest(defs, p[1]), deepest(defs, p[2]))
        elif k == 'for': n = max(n, deepest(defs, p[-1]))
        elif k == 'call': n = max(n, held(defs[p[0]][-3]) + deepest(defs, defs[p[0]][-2]))
    return n
held = lambda local: sum(int(t[1:]) // 8 * n for t, n, _ in local)
def burnt(trees, sizes, stack):
    """the wipe of the stack covers the local arrays and 8 KiB, and the stack that is asked for covers the wipe and 1 KiB"""
    for e, n in pairs(trees['entries'], sizes, 'entries'): need(n >= deepest(trees['defs'], e[3]) + 8192, 'wipe of the stack', e[0])
    need(stack == max(sizes) + 1024, 'size of the stack')

PRELUDE_C = r'''#include "mldsa.h"
#include <limits.h>
#if !defined(__x86_64__) && !defined(__aarch64__) && !defined(MLDSA_ANY_TARGET)
#error "On other targets compilers were seen to branch on secrets. Define MLDSA_ANY_TARGET to build all the same."
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
typedef char mldsa_int_has_32_bits[INT_MAX == 2147483647 ? 1 : -1];
#if defined(__GNUC__)
static inline uint32_t hide32(uint32_t x) { __asm__("" : "+r"(x)); return x; }
static inline uint64_t hide64(uint64_t x) { __asm__("" : "+r"(x)); return x; }
static inline void wipe(void *p, uint64_t n) { __builtin_memset(p, 0, n); __asm__ __volatile__("" : : "r"(p) : "memory"); }
#define MLDSA_APART __attribute__((noinline))
#else
#define MLDSA_APART
static inline uint32_t hide32(uint32_t x) { volatile uint32_t y = x; return y; }
static inline uint64_t hide64(uint64_t x) { volatile uint64_t y = x; return y; }
static inline void wipe(void *p, uint64_t n) { volatile uint8_t *q = p; for (uint64_t i = 0; i < n; i++) q[i] = 0; }
#endif
static MLDSA_APART void burn(uint64_t n) { uint8_t stack[n]; wipe(stack, n); }
static inline void patch(uint8_t *restrict dst, const uint8_t *src, uint64_t n) { for (uint64_t i = 0; i < n; i++) dst[i] = src[i]; }
static inline void reveal(const mldsa_io *io, uint8_t *dst, const uint8_t *src, uint64_t n) {
  patch(dst, src, n);
  io->reveal(io->ctx, dst, n);
}
static inline uint64_t reveal64(const mldsa_io *io, uint64_t x) {
  uint8_t b[8];
  for (int i = 0; i < 8; i++) b[i] = (uint8_t)(x >> (8 * i));
  io->reveal(io->ctx, b, 8);
  x = 0;
  for (int i = 0; i < 8; i++) x |= (uint64_t)b[i] << (8 * i);
  return x;
}
'''
PARAM = r'const mldsa_io \*io|mldsa_work \*work|uint\d+_t \w+|(?:const )?uint\d+_t (?:\*(?:restrict )?\w+|\w+\[(?:restrict )?[1-9]\d*\])'
HEADER = re.escape('''#ifndef MLDSA_H
#define MLDSA_H
#include <stdint.h>
typedef struct mldsa_io {
  void *ctx;
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
} mldsa_io;
typedef union mldsa_work {
  uint64_t align_;
''') + r'''(?:  struct \{ uint8_t none_;(?: uint\d+_t \w+\[[1-9]\d*\];)* \} \w+;\n)*\} mldsa_work;
#define MLDSA_WORK_BYTES sizeof\(mldsa_work\)
#define MLDSA_STACK_BYTES ([1-9]\d*)
(?:void mldsa_\w+\((?:%s)(?:, (?:%s))*\);\n)*#endif\n''' % (PARAM, PARAM)
def lines_c(text, header):  # gives the unit without comments, and the stack that the header asks for
    text, header = (re.sub(r'(?m)^( */\*[^*"\\?]*\*/)?\n', '', x) for x in (text, header))
    m = re.fullmatch(HEADER, header); need(m, 'header'); need(text.startswith(PRELUDE_C), 'prelude')
    odd = re.search(r'[^\w\s()\[\]{}<>=!+*/%&|^~;,.-]|[^\x00-\x7e]|/[*/]|\[\s*\[|\b(?!UINT64_C\b|MLDSA_APART\b)(_\w*|[A-Z][A-Z\d_]+|linux|unix|asm|typeof)\b', text[len(PRELUDE_C):])
    need(not odd, 'outside the fragment:', odd and odd[0]); return header + text.partition('\n')[2], int(m[1])
TYPE_C = {'unsigned char': 'u8', 'unsigned short': 'u16', 'int': 'int', 'unsigned int': 'u32', 'unsigned long': 'u64', 'unsigned __int128': 'u128'}
SIGN_C = dict(mul='*', div='/', mod='%', add='+', sub='-', shl='<<', shr='>>', lt='<', le='<=', eq='==', ne='!=', xor='^', land='&&', lor='||', **{'and': '&', 'or': '|'})
@functools.lru_cache(4)
def clang(text, target):
    """the text after the preprocessor, and its declarations after those of stdint.h"""
    cc = ['clang', '-std=c99', '-ffreestanding', '--target=' + target, '-w']
    text, system = (run(cc + ['-E', '-P', '-x', 'c', '-'], t) for t in (text, '#include <stdint.h>\n'))
    at = len(system.rstrip()); need(text.startswith(system[:at]), 'text before stdint.h')
    unit = json.loads(run(cc + ['-fsyntax-only', '-Xclang', '-ast-dump=json', '-x', 'cpp-output', '-'], text))['inner']
    unit, between = [d for d in unit if not d.get('isImplicit') and d['range']['begin']['offset'] >= at], ''
    for d in sorted(unit, key=lambda d: d['range']['begin']['offset']):
        d['at'] = d['range']['begin']['offset'], d['range']['end']['offset'] + d['range']['end']['tokLen']
        between += text[at:d['at'][0]]; at = max(at, d['at'][1])
    need(re.fullmatch(r'([;\s]|#pragma GCC diagnostic ignored "-Wunused-\w+")*', between + text[at:]) and text.count('#') == 2, 'text between the declarations')
    return text, unit
class C:
    def __init__(c, text, trees, target):
        c.text, unit = clang(text, target); c.burns = []
        c.top, c.defs, c.done, c.nodes = {d['id']: d for d in unit}, trees['defs'], set(), 0
        named = {d['name']: d for d in unit if d['kind'] != 'RecordDecl'}
        for e in trees['entries']: c.entry(named['mldsa_' + e[0]], *e[1:])
        seen, rest = {i for i, _ in c.done}, []
        for d in unit:  # what no tree covers
            if d['id'] not in seen and d['name'] not in ['mldsa_' + e[0] for e in trees['entries']]: rest.append(d['name'])
        need(rest == 'mldsa_io mldsa_io mldsa_work mldsa_work mldsa_int_has_32_bits hide32 hide64 wipe burn patch reveal reveal64'.split(), 'declarations', rest)
        for i in seen: need(re.fullmatch(r'(p|ct|mldsa)_\w+|rotl\d+', c.top[i]['name']), 'name', c.top[i]['name'])  # no name of the C library
        need(len(unit) == len(rest) + len(seen) + len(trees['entries']), 'declarations')
    def ty(c, n, key='type'): return TYPE_C.get(re.sub('^const ', '', n[key].get('desugaredQualType', n[key]['qualType'])))
    def bare(c, n, casts=()):
        while n['kind'] == 'ParenExpr' or n['kind'] == 'ImplicitCastExpr' and n['castKind'] in casts: n, = n['inner']
        return n
    def kind(c, n, k, **fields):
        c.nodes += 1; need(n['kind'] == k and all(n.get(f) == v for f, v in fields.items()), 'expected', k, fields, 'found', n['kind'], n.get('opcode', n.get('value', n.get('name', ''))))
        return n.get('inner', [])
    def ref(c, n): n = c.bare(n, ('LValueToRValue', 'ArrayToPointerDecay', 'FunctionToPointerDecay', 'NoOp')); c.kind(n, 'DeclRefExpr'); return n['referencedDecl']['id']
    def member(c, n, name, arrow): n = c.bare(n, ('LValueToRValue', 'ArrayToPointerDecay')); x, = c.kind(n, 'MemberExpr', isArrow=arrow, **name); return x, n
    def call(c, n, name):
        f, *args = c.kind(c.bare(n), 'CallExpr'); d = c.top.get(c.ref(f)); need(d and name in (None, d['name']), 'call of', name); return d, args
    def expr(c, s, e, n, *to):
        """n is e, converted without a cast to one of the types to"""
        need(c.ty(n) in (to or [e[1]]), 'conversion to', c.ty(n), 'not', to, e)
        n = c.bare(n)
        if n['kind'] == 'ImplicitCastExpr' and n['castKind'] == 'IntegralCast': n = c.bare(n['inner'][0])
        n = c.bare(n, ('LValueToRValue',)); k, t, *p = e
        need(c.ty(n) == t, 'type', c.ty(n), 'not', e)
        if k == 'lit': c.kind(n, 'IntegerLiteral', value=str(p[0]))
        elif k in ('var', 'len'): s.same((k, p[0]), c.ref(n))
        elif k in ('get', 'tab'):
            a, i = c.kind(n, 'ArraySubscriptExpr')
            if k == 'get': s.same(('arr', p[0]), c.ref(a))
            else: c.table(c.ref(a), p[0])
            c.expr(s, p[1], i, p[1][1], p[2])
        elif k == 'cast': a, = c.kind(n, 'CStyleCastExpr'); need(n['castKind'] in ('IntegralCast', 'NoOp'), 'cast'); c.expr(s, p[0], a)
        elif k == 'not': a, = c.kind(n, 'UnaryOperator', opcode='~'); c.expr(s, p[0], a, t)
        elif k == 'bin': a, b = c.kind(n, 'BinaryOperator', opcode=SIGN_C[p[0]]); c.expr(s, p[3], a, p[1]); c.expr(s, p[4], b, p[2])
        elif k == 'call':
            _, barrier, ret, ps, body = c.defs[p[0]]; d, args = c.call(n, barrier)
            for (x, y), u in pairs(list(pairs(p[1], args, 'arguments')), ps, 'arguments'): c.expr(s, x, y, u)
            if barrier: need(barrier == 'hide' + ret[1:] and ps == [ret] and body == ['var', ret, 0], 'barrier')  # its text is in the prelude
            else: c.function(d, p[0], False, ps, [], [], [], [], [ret, body])
        else: need(False, 'no rule for', k)
    def table(c, i, k):
        _, t, data = c.defs[k]; d = c.top.get(i, {'kind': 'local'}); c.done.add((i, k))
        x, = c.kind(d, 'VarDecl', storageClass='static', type={'qualType': 'const uint%s_t[%d]' % (t[1:], len(data))})
        for v, y in pairs(data, c.kind(x, 'InitListExpr', array_filler=None), 'entries'): need(v < 2 ** int(t[1:]), 'entry'); c.kind(c.bare(y, ('IntegralCast',)), 'IntegerLiteral', value=str(v))
    def span(c, s, y, args, shown=None):
        a, off, size, show, up = y; n = c.bare(args.pop(0), ('NoOp',))
        if off[0] == 'lit' and off[2] == 0: s.same(('arr', a), c.ref(n))
        else: p, o = c.kind(n, 'BinaryOperator', opcode='+'); s.same(('arr', a), c.ref(p)); c.expr(s, off, o, off[1], up)
        if show if shown is None else shown: c.expr(s, size, args.pop(0), 'u64')
    def place(c, s, x, n):
        """x = value, with or without declaration; gives the value"""
        t, k, new = x
        if new: d, = c.kind(n, 'DeclStmt'); v, = c.kind(d, 'VarDecl', storageClass=None, type=dict(d['type'], qualType='uint%s_t' % t[1:])); s.declare(('var', k), d['id'])
        else: d, v = c.kind(n, 'BinaryOperator', opcode='='); s.same(('var', k), c.ref(d))
        need(c.ty(d) == t == c.ty(v), 'type of object', k); return v
    def assign(c, s, o, e, n):
        if not o: p, v = c.kind(n, 'BinaryOperator', opcode='='); c.expr(s, e, v, c.ty(p)); return p
        p, v = c.kind(n, 'CompoundAssignOperator', opcode=SIGN_C[o[0]] + '=')
        need(c.ty(n, 'computeLHSType') == o[1] == c.ty(n, 'computeResultType'), 'type of', o); c.expr(s, e, v, o[2]); return p
    def block(c, s, l, ns):
        for (k, *p), n in pairs(l, ns, 'statements'):
            if k == 'ret': need(not c.kind(n, 'ReturnStmt'), 'return')
            elif k == 'set' and p[1]: need(not p[0][2], 'new'); c.expr(s, ['var', *p[0][:2]], c.assign(s, p[1], p[2], n))
            elif k == 'set': c.expr(s, p[2], c.place(s, p[0], n), p[0][0])
            elif k == 'put': c.expr(s, p[0], c.assign(s, p[1], p[2], n))
            elif k == 'if':
                q, a, *b = c.kind(n, 'IfStmt', hasInit=None, hasVar=None); c.expr(s, p[0], q); c.block(s.block(), p[1], c.kind(a, 'CompoundStmt'))
                c.block(s.block(), p[2], b if not b or b[0]['kind'] == 'IfStmt' else c.kind(b[0], 'CompoundStmt'))
            elif k == 'for':
                x, lo, hi, last, body = p; t = s.block(); first, none, test, step, b = c.kind(n, 'ForStmt'); i, *end = c.kind(first, 'DeclStmt')
                need(not none and len(end) == last, 'loop'); c.expr(t, lo, c.place(t, ['u64', x, True], {'kind': 'DeclStmt', 'inner': [i]}), 'u64')
                if last:  # the bound has no number in the tree, so that only the test can name it
                    c.expr(t, hi, c.place(t, ['u64', 'last', True], {'kind': 'DeclStmt', 'inner': end}), 'u64')
                    c.expr(t, ['bin', 'int', 'lt', 'u64', 'u64', ['var', 'u64', x], ['var', 'u64', 'last']], test); del t.at['var', 'last']
                else: c.expr(t, hi, test)
                j, = c.kind(step, 'UnaryOperator', opcode='++'); t.same(('var', x), c.ref(j)); c.block(t, body, c.kind(b, 'CompoundStmt'))
            elif k == 'call':
                f, dst, es, ys = p; _, io, ps, only, shown, local, body, res = c.defs[f]
                d, args = c.call(c.bare(c.place(s, dst, n), ('IntegralCast',)) if dst else n, None)
                if io: need(c.ref(args.pop(0)) == s.io, 'io')
                for e, t in pairs(es, ps, 'arguments'): c.expr(s, e, args.pop(0), t)
                for y in ys: c.span(s, y, args)
                need([str(y[2][2]) for y in ys if not y[3] and y[2][2]] == re.findall(r'\[(?:restrict )?(\d+)\]', c.opening(d)), 'sizes of parameters', d['name'])
                need(not args, 'arguments'); c.function(d, f, io, ps, only, shown, local, body, res)
            elif k == 'reveal':
                v = c.place(s, p[0], n); x, = c.kind(v, 'CStyleCastExpr'); _, (io, a) = c.call(x, 'reveal64')
                need(c.ref(io) == s.io, 'io'); c.expr(s, p[1], a, 'u64')
            elif k == 'reveals':
                _, (io, *args) = c.call(n, 'reveal'); need(c.ref(io) == s.io, 'io'); c.span(s, p[0], args, False); c.span(s, p[1], args, True); need(not args, 'arguments')
            elif k == 'reply':
                f, ctx, *args = c.kind(n, 'CallExpr')
                need(c.ref(c.member(f, {'name': 'reply'}, True)[0]) == s.io == c.ref(c.member(ctx, {'name': 'ctx'}, True)[0]), 'io')
                c.span(s, p[0], args, True); c.span(s, p[1], args, True)
            else: need(False, 'no rule for', k)
    def opening(c, d): return c.text[d['at'][0]:c.text.index('{', d['at'][0])]
    def head(c, d, storage, first, ps, only, shown, res, apart):
        """the scope of the parameters, the first ones, and the statements"""
        inner = [x for x in c.kind(d, 'FunctionDecl', storageClass=storage, variadic=None) if x['kind'] != 'NoInlineAttr']
        mark = r'static __attribute__\(\(noinline\)\) ' if apart else 'static (inline )?' if storage else ''
        need(re.fullmatch(r'%s\w+ \w+\((%s)(, (%s))*\) ' % (mark, PARAM, PARAM), c.opening(d)), 'head of', d['name'])
        *params, body = inner; s = Scope(); need(all('inner' not in x for x in params), 'attribute')
        need(d['type']['qualType'].startswith('uint%s_t (' % res[0][1:] if res else 'void ('), 'result of', d['name'])
        lead = [params.pop(0) for t in first]
        for x, t in zip(lead, first): c.kind(x, 'ParmVarDecl', type={'qualType': t})
        s.io = lead[0]['id'] if lead else None
        for k, t in enumerate(ps): x = params.pop(0); c.kind(x, 'ParmVarDecl', storageClass=None); need(c.ty(x) == t, 'parameter', x['name']); s.declare(('var', k), x['id'])
        for a, (o, n) in enumerate(pairs(only, shown, 'arrays')):
            x = params.pop(0); c.kind(x, 'ParmVarDecl'); s.declare(('arr', a), x['id'])
            need(re.fullmatch(r'(const )?uint(8|16|32|64)_t \*' + ('(restrict)?' if o else ''), x['type']['qualType']), 'parameter', x['name'])
            if n: x = params.pop(0); c.kind(x, 'ParmVarDecl'); need(c.ty(x) == 'u64', 'length'); s.declare(('len', a), x['id'])
        need(not params, 'parameters'); return s, lead, list(c.kind(body, 'CompoundStmt'))
    def function(c, d, k, io, ps, only, shown, local, body, res):
        if (d['id'], k) in c.done: return
        c.done.add((d['id'], k)); s, _, ns = c.head(d, 'static', ['const mldsa_io *'] * io, ps, only, shown, res, held(local) >= 1024)
        for a, (t, n, _) in enumerate(local):
            x, = c.kind(ns.pop(0), 'DeclStmt'); v, = c.kind(x, 'VarDecl', storageClass=None, type={'qualType': 'uint%s_t[%d]' % (t[1:], max(n, 1))})
            c.kind(v, 'InitListExpr'); fill = v.get('array_filler', [{'kind': 'ImplicitValueInitExpr'}] + v.get('inner', []))
            z, = fill[1:]; c.kind(fill[0], 'ImplicitValueInitExpr'); c.kind(c.bare(z, ('IntegralCast',)), 'IntegerLiteral', value='0'); s.declare(('arr', len(only) + a), x['id'])
        last = ns.pop() if res else None
        c.block(s, body, ns)
        if res: v, = c.kind(last, 'ReturnStmt'); c.expr(s, res[1], v, res[0])
    def entry(c, d, params, local, body):
        """wipe(&work->e, sizeof work->e); body(all parameters); the same wipe; burn(n);"""
        first, marks = ['const mldsa_io *', 'mldsa_work *'], ([False] * len(params), [p[1] is None for p in params])
        s, lead, (w, call, w2, burn) = c.head(d, None, first, [], *marks, None, False)
        for p, x in zip(params, [x for x in d['inner'] if x['id'] in [v for k, v in s.at.items() if k[0] == 'arr']]): need(p[0] == 'u8' and x['type']['qualType'] == 'const uint8_t *', 'input')
        def part(n, work): x, m = c.member(n, {}, True); need(c.ref(x) == work, 'work'); return m['referencedMemberDecl']
        def wipe(n):
            _, (p, size) = c.call(n, 'wipe'); a, = c.kind(c.bare(p, ('BitCast',)), 'UnaryOperator', opcode='&'); b, = c.kind(size, 'UnaryExprOrTypeTraitExpr', name='sizeof')
            return {part(a, lead[1]['id']), part(b, lead[1]['id'])}
        mine = wipe(w) | wipe(w2); b, args = c.call(call, None); need(len(mine) == 1, 'wipe')
        need([c.ref(x) for x in args] == [x['id'] for x in d['inner'][:-1]], 'arguments of the body')
        _, (n,) = c.call(burn, 'burn'); n = c.bare(n, ('IntegralCast',)); c.kind(n, 'IntegerLiteral'); c.burns.append(int(n['value']))
        for x in (d, b, c.top[d['previousDecl']]): need(re.findall(r'\[(\d+)\]', c.text[x['at'][0]:c.text.index(')', c.text.index('mldsa_io', x['at'][0]))]) == [str(p[1]) for p in params if p[1]], 'sizes of inputs')
        s, lead, ns = c.head(b, 'static', first, [], *marks, None, True); c.done |= {(d['id'], 'entry'), (b['id'], 'body')}
        for x in lead: y, = c.kind(ns.pop(0), 'CStyleCastExpr', castKind='ToVoid'); need(c.ref(y) == x['id'], 'void')
        fields = set()
        for a, (t, n, _) in enumerate(local):
            x, = c.kind(ns.pop(0), 'DeclStmt'); v, = c.kind(x, 'VarDecl', storageClass=None, type={'qualType': 'uint%s_t *const' % t[1:]})
            y, m = c.member(v, {'type': {'qualType': 'uint%s_t[%d]' % (t[1:], max(n, 1))}}, False)
            need({part(y, lead[1]['id'])} == mine and m['name'] not in fields, 'local array', x['name']); fields.add(m['name']); s.declare(('arr', len(params) + a), x['id'])
        c.block(s, body, ns)

# ---- the files, and planted faults: file, pattern, replacement; each is put at the first, a middle and the last place in ML-DSA-65
PLANTS = [
  ('c', r'\((\w+) \^ (\w+)\) - 1', r'\1 ^ \2 - 1'), ('c', r'\((~\w+ & \w+)\)', r'\1 | 0'), ('c', r' \^ \(~', ' | (~'), ('c', r' \+ ', ' - '), ('c', r' < (\w+_end)', r' <= \1'),
  ('c', r' << ', ' >> '), ('c', r'(\d) && ', r'\1 || '), ('c', r'(\d) && (\w+ < \w+)', r'\1 & (\2)'), ('c', r'16 \* \((\w+ & 15)\)', r'16 * \1'), ('c', r' \+= ', ' -= '), ('c', r' \^= ', ' = '), ('c', r'  uint32_t (\w+) = ', r'  uint64_t \1 = '), ('c', r'  uint64_t (\w+) = ', r'  int64_t \1 = '),
  ('c', r'  uint64_t (\w+) = 0', r'  static uint64_t \1 = 0'), ('c', r'\(uint64_t\)(\w+) \*', r'(uint32_t)\1 *'), ('c', r'\(uint32_t\)(s\[)', r'\1'), ('c', r'fu;', 'ful;'), ('c', r' & 7\)', ' & 7u)'), ('c', r'8380417', '8380416'), ('c', r' (\d{7}), ', r' \g<1>0, '),
  ('c', r'\n(    )(\w+) = ([^;]+;\n)', r'\n\1uint64_t \2 = \3'), ('c', r'i = 0; i < m_len; i\+\+(\) \{\s+p_sponge_xor\(pos, m\[)i', r'rate = 0; rate < m_len; rate++\1rate'), ('c', r'ct_(\w+)\((\w+), (\w+)\);', r'ct_\1(\3, \2);'), ('c', r'shake256_2\((\w+, \w+), (\w+, \w+), ', r'shake256_2(\2, \1, '), ('c', r'p_shake256_2\(', 'p_shake128_2('),
  ('c', r'\[(\d+)\] = \{0\}', r'[\g<1>0] = {0}'), ('c', r'\] = \{0\}', '] = {1}'), ('c', r'\] = \{0\}', ']'), ('c', r'const (uint\d+_t \*)(m\d)', r'const \1restrict \2'), ('c', r'hide64\(\(', 'hide32(('), ('c', r'hide32\((ct_\w+\(b, a\) \^ 1)\)', r'(\1)'),
  ('c', r'    return;\n', ''), ('c', r'(\w+)\+\+\) \{', r'\1 += 2) {'), ('c', r'\n  wipe\([^;]*;\n  mldsa', '\n  mldsa'), ('c', r'sizeof work->sign\b', 'sizeof work->align_'), ('c', r'work->verify\.tr', 'work->verify.mu'), ('c', r'msg, msg_len, priv, priv_len, coins\)', 'priv, priv_len, msg, msg_len, coins)'),
  ('c', r'patch\(dst, src, n\);', ''), ('c', r'"" : "\+r"', '"nop" : "+r"'), ('c', r'x >> \(8 \* i\)', 'x >> (4 * i)'), ('c', r'\nstatic uint64_t p_sponge', '\n#define p_keccak_f(a) ((void)a)\nstatic uint64_t p_sponge'), ('c', r'\nstatic const', '\n#pragma pack(1)\nstatic const'), ('c', r'\nstatic const', '\nint spare;\nstatic const'),
  ('c', r'burn\(\d+\)', 'burn(8192)'), ('c', r'MLDSA_APART (void (p|mldsa)_)', r'\1'), ('c', r'\[restrict (\d+)\]', r'[restrict (0, \1)]'), ('c', r'\[restrict (\d+)\]', r'[restrict \g<1>0]'), ('c', r'coins\[32\]', 'coins[(msg_len = 0, 32)]'),
  ('c', r'\n  (out\[0\] = )', r'\n#ifdef __OPTIMIZE__\n  return;\n#endif\n  \1'), ('c', r'\nstatic void ', r'\nstatic __attribute__((noreturn)) void '), ('c', r'volatile uint', 'uint'), ('c', r'#if !defined\(__x86.*', '#if 0'),
  ('c', r'^((?s:.*?)\n  )(wipe\(&)', r'/*\n#define while(x)\n/*/\n\1while (0) \2'), ('c', r'p_keccak_rc((?s:.*))p_keccak_rc((?s:.*))p_keccak_rc', r'memset\1memset\2memset'),
  ('h', r'STACK_BYTES \d', 'STACK_BYTES '), ('h', r'sizeof\(mldsa_work\)', '8'), ('h', r'uint64_t align_', 'uint8_t align_'), ('h', r'\nvoid ', r'\n__attribute__((const)) void '),
  ('h', r'uint8_t mu\[64\]', 'uint8_t mu[63]'), ('h', r'struct \{ uint8_t none_;', 'union { uint8_t none_;'), ('h', r'uint64_t len, const', 'uint32_t len, const')]
def check(trees, text, header):
    """the number of nodes that agree"""
    unit, stack = lines_c(text, header); read = [C(unit, trees, t) for t in ('x86_64-linux-gnu', 'aarch64-linux-gnu')]
    for c in read: burnt(trees, c.burns, stack)
    return min(c.nodes for c in read)
def refused(job):
    """None if the comparison refuses the text"""
    try: check(*job)
    except Differs as e: return 'compiler' if str(e).startswith('compiler') else None
    except (ValueError, IndexError, KeyError, TypeError): return None  # a node with other parts
    return 'accepted'
def plants(trees, files):
    jobs = []
    for k, (part, old, new) in enumerate(PLANTS):
        t = files[part]; found = list(re.finditer(old, t)); need(found, 'no place for', old)
        for m in {m.start(): m for m in (found[0], found[len(found) // 2], found[-1])}.values():
            f = dict(files, **{part: t[:m.start()] + m.expand(new) + t[m.end():]}); jobs.append((k, (trees, f['c'], f['h'])))
    with ProcessPoolExecutor(len(os.sched_getaffinity(0))) as ex: got = list(zip([k for k, _ in jobs], ex.map(refused, [j for _, j in jobs])))
    for k, p in enumerate(PLANTS): mine = [g for j, g in got if j == k]; need('accepted' not in mine and None in mine, 'plant', p, mine)
    n = sum(g is None for _, g in got); print('plants: %d kinds in %d places, %d refused by the comparison, %d by the compiler' % (len(PLANTS), len(got), n, len(got) - n))
if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    print(run(['clang', '--version'], '').split('\n')[0])
    try:
        for s in sys.argv[2:] or ['44', '65', '87']:
            trees = json.load(open('%s/trees-%s.json' % (sys.argv[1], s)))
            files = {k: open('%s/%s/c/mldsa.%s' % (CODE, s, k)).read() for k in 'ch'}
            n = check(trees, files['c'], files['h'])
            print('parse %s: %d entries with %d functions, helpers and tables, %d nodes equal' % (s, len(trees['entries']), len(trees['defs']), n), flush=True)
            if s == '65': plants(trees, files)
    except Differs as e: sys.exit('FAILED: %s' % e)
    print('PASSED')
