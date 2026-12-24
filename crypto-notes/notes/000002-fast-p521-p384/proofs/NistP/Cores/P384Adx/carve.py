#!/usr/bin/env python3
"""Proves the stages of a stage file whose elements are six saturated words (used by gen.py).

The additions, subtractions, doublings and halvings that lie between multiplications are cut out of the extracted word
functions as small functions ("parts"), so that such a stage is a sequence of calls.  Nothing here is trusted:
Lean compares each sequence with the extracted function."""
import hashlib, os, random, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__))
TOOLS = os.environ.get('NISTP_TOOLS', os.path.join(HERE, '..', '..', '..', 'tools-machine'))
sys.path.insert(0, TOOLS)
import stage as S

P, M, FIRST = S.MOD['p384'], 2**64 - 1, 48
H = (2**384 - P - 1) // 2      # elements of the class Y lie from H to H + p
COMM = {'add', 'and', 'or', 'xor', 'adc', 'carry:64', 'mul', 'umulh'}


def read(path):
    fns, cur = [], None
    for l in open(path):
        w = l.split()
        if w[0] == 'extern':
            fns.append((w[2], None))
        elif w[0] == 'fn':
            cur = dict(n=int(w[3]), body=[])
            fns.append((w[2], cur))
        elif w[0] == 'outs':
            cur['outs'] = w[1:]
        elif w[0] != 'end':
            cur['body'].append(w)
    return fns


def text(i, name, f):
    if f is None:
        return 'extern %d %s\n' % (i, name)
    return 'fn %d %s %d\n%souts %s\nend\n' % (i, name, f['n'], ''.join(' '.join(s) + '\n' for s in f['body']), ' '.join(f['outs']))


def args(s):
    return s[2:] if s[0] == 'op' else s[3:] if s[0] == 'app' else [x.split(':')[0] for x in s[1:]]


def rename(s, m):
    r = lambda a: m[a] if a[0] == 'n' else a
    if s[0] == 'cat':
        return ['cat'] + [':'.join([r(x.split(':')[0])] + x.split(':')[1:]) for x in s[1:]]
    k = {'op': 2, 'app': 3}.get(s[0], 1)
    return s[:k] + [r(a) for a in s[k:]]


def run(f, x):
    v = list(x)
    g = lambda a: v[int(a[1:])] if a[0] == 'n' else int(a, 16)
    for s in f['body']:
        if s[0] == 'cat':
            r = p = 0
            for y in s[1:]:
                a, lo, n = y.split(':')
                r |= (g(a) >> int(lo) & (1 << int(n)) - 1) << p
                p += int(n)
        else:
            a, b, c = map(g, s[2:])
            r = {'add': lambda: a + b, 'sub': lambda: a - b, 'adc': lambda: a + b + (c & 1), 'sbb': lambda: a - b - (c & 1),
                 'carry:64': lambda: a + b + (c & 1) >> 64, 'borrow:64': lambda: int(a < b + (c & 1)), 'and': lambda: a & b,
                 'or': lambda: a | b, 'xor': lambda: a ^ b}[s[1]]()
        v.append(r & M)
    return [g(a) for a in f['outs']]


words = lambda v, n=6: [v >> 64 * i & M for i in range(n)]
value = lambda w: sum(x << 64 * i for i, x in enumerate(w))


class Parts:
    def __init__(s):
        s.fns, s.key, s.stages, s.upto = [], {}, {}, False

    def fn(s, f):
        k = text(0, '', f)
        if k not in s.key:
            s.key[k] = len(s.fns)
            s.fns.append(f)
        return s.key[k]

    def linear(s, f, classes):
        """the stage of a part that is linear modulo p; its name and the class of its result"""
        i = s.fn(f)
        name = 'part%d%s' % (i, '_' + ''.join(classes) if classes else '')
        if name not in s.stages:
            n = len(classes)
            ev = lambda a: value(run(f, [w for x in a for w in words(x)]))
            z = [H * (c == 'Y') for c in classes]
            co = [(ev([z[j] + (j == k) for j in range(n)]) - ev(z)) % P for k in range(n)]
            c0 = (ev(z) - sum(x * y for x, y in zip(co, z))) % P
            rnd = random.Random(1)
            pick = lambda c: H * (c == 'Y') + rnd.choice([0, 1, P - 1, P - 2, P // 2, P // 2 + 1, rnd.randrange(P)] + ([P, 2**384 - 1, 2**384 - 2] if c == 'L' else [P] * (c in 'PY')))
            out = 'T'
            for _ in range(400):
                a = [pick(c) for c in classes]
                r = ev(a)
                assert (r - c0 - sum(x * y for x, y in zip(co, a))) % P == 0, (name, classes, text(i, name, f))
                out = out if r < P else 'P' if r == P and out != 'L' and s.upto else 'L'
            small = lambda c: str(c) if c < 2**20 else '(0 - %d)' % (P - c) if P - c < 2**20 else hex(c)
            term = lambda c, k: 'a%d / 2' % k if 2 * c % P == 1 else '%s * a%d' % (small(c), k)
            t = 'stage %s part%d\n  mod p384\n' % (name, i)
            for k, c in enumerate(classes):
                t += '  in a%d r64 i%dx6\n' % (k, 6 * k) + ('  in bound a%d 0..p384%s\n' % (k, '-1' * (c == 'T')) if c in 'TP' else '  in bound a%d %#x..%#x\n' % (k, H, H + P) if c == 'Y' else '')
            t += '  out r r64 i0x6\n' + ('  out bound r 0..p384%s\n' % ('-1' * (out == 'T')) if out in 'TP' else '')
            t += '  r = %s\nend\n' % ' + '.join([term(c, k) for k, c in enumerate(co)] + [small(c0)] * (c0 != 0))
            s.stages[name] = (t, out)
        return name, i, s.stages[name][1]


def cone(defs, outs, stop):
    """the statements that compute outs from the nodes in stop, in a canonical order; the nodes of stop that are met"""
    order, met = [], []

    def go(a):
        if a[0] != 'n' or a in order or a in met:
            return
        if a in stop:
            met.append(a)
            return
        for b in args(defs[a]):
            go(b)
        order.append(a)
    for a in outs:
        go(a)
    return order, met


def part(defs, order, ins, outs):
    m = {a: 'n%d' % i for i, a in enumerate(ins)}
    body = []
    for a in order:
        s = rename(defs[a], m)
        if s[0] == 'op' and s[1] in COMM and s[2][0] == s[3][0] == 'n':
            s = s[:2] + sorted(s[2:4], key=lambda x: (x[0] != 'n', len(x), x)) + s[4:]
        m[a] = 'n%d' % (len(ins) + len(body))
        body.append(s)
    return dict(n=len(ins), body=body, outs=[m.get(a, a) for a in outs])


def elems(side):
    t = {tuple(i for i, _ in e): {(0, P - 1): 'T', (0, P): 'P'}.get(r, 'Y') for e, r in side.sums if r in ((0, P - 1), (0, P), (H, H + P))}
    return [([i for i, _ in p], t.get(tuple(i for i, _ in p), 'L')) for _, _, p in side.elems]


def carve(st, f, by, parts):
    """the function as calls only, and the stages of the parts that it uses"""
    defs, k, pos = {}, f['n'], []
    for s in f['body']:
        pos.append(k)
        for j in range(int(s[2]) if s[0] == 'app' else 1):
            defs['n%d' % (k + j)] = s
        k += int(s[2]) if s[0] == 'app' else 1
    used = {a for s in f['body'] for a in args(s)}
    carry = {tuple(s[2:]): 'n%d' % p for s, p in zip(f['body'], pos) if s[0] == 'op' and s[1] in ('carry:64', 'borrow:64')}
    total = {tuple(s[2:]): 'n%d' % p for s, p in zip(f['body'], pos) if s[0] == 'op' and s[1] in ('add', 'sub', 'adc', 'sbb')}
    want = []           # elements that loose statements compute
    for s, p in zip(f['body'], pos):
        if s[0] == 'op' and s[1] in ('adc', 'sbb') and carry.get(tuple(s[2:])) not in used:
            chain = ['n%d' % p]
            while len(chain) < 7 and s and s[4] in defs and defs[s[4]][1] in ('carry:64', 'borrow:64'):
                a = total.get(tuple(defs[s[4]][2:]))
                chain.append(a)
                s = defs.get(a)
            if len(chain) == 6 and None not in chain:
                want.append(chain[::-1])
        elif s[0] == 'app':
            want += [[s[3 + i] for i in e] for e, _ in elems(by[int(s[1])].i)]
    want += [[f['outs'][i] for i in e] for e, _ in elems(st.o)]
    cls, of = {}, {}

    def learn(e, c):
        cls[tuple(e)] = c
        for a in e:
            of.setdefault(a, tuple(e))
    for e, c in elems(st.i):
        learn(['n%d' % i for i in e], c)
    last = lambda e: max([int(a[1:]) for a in e if a[0] == 'n'] + [-1])
    todo = sorted({tuple(e) for e in want if any(a in defs and defs[a][0] != 'app' for a in e)}, key=last)
    m = {'n%d' % i: 'n%d' % i for i in range(f['n'])}
    body, nxt, uses = [], f['n'], []
    events = sorted([(p, 0, s) for s, p in zip(f['body'], pos) if s[0] == 'app'] + [(last(e), 1, e) for e in todo], key=lambda x: x[:2])
    for p, kind, x in events:
        if kind == 0:
            body.append(rename(x, m))
            for j in range(int(x[2])):
                m['n%d' % (p + j)] = 'n%d' % (nxt + j)
            nxt += int(x[2])
            for e, c in elems(by[int(x[1])].o):
                learn(['n%d' % (p + i) for i in e], c)
            continue
        order, met = cone(defs, x, of)
        ins = []
        for a in met:
            if of[a] not in ins:
                ins.append(of[a])
        assert all(len(e) == 6 for e in ins), (st.name, x)
        name, i, c = parts.linear(part(defs, order, [a for e in ins for a in e], x), [cls[e] for e in ins])
        uses.append(name)
        body.append(['app', str(i), '6'] + [m[a] for e in ins for a in e])
        for j, a in enumerate(x):
            if a[0] == 'n':
                m[a] = 'n%d' % (nxt + j)
        nxt += 6
        learn(x, c)
    return dict(n=f['n'], body=body, outs=[m.get(a, a) for a in f['outs']]), sorted(set(uses))


def negated(st, f, parts):
    """minus a square: the square with its carry, then the masked subtraction"""
    defs = {'n%d' % (f['n'] + i): s for i, s in enumerate(f['body'])}
    r = [defs[a][3] for a in f['outs']]
    c = [s[4] for s in f['body'] if s[:4] == ['op', 'sbb', '0x0', '0x0']][-1]
    ins = ['n%d' % i for i in range(f['n'])]
    a = parts.fn(part(defs, cone(defs, r + [c], ins)[0], ins, r + [c]))
    b = parts.fn(part(defs, cone(defs, f['outs'], r + [c])[0], r + [c], f['outs']))
    seven = '  %s r r64 i0x7 : 0..2^64-1x6 0..1\n  %s bound r 1..2^384+p384\n'
    parts.stages['part%d' % a] = ('stage part%d part%d\n  mod p384\n  in a r64 i0x6\n' % (a, a) + seven % ('out', 'out') + '  r = a^2 + %s\nend\n' % hex(2**384 - P), '')
    parts.stages['part%d' % b] = ('stage part%d part%d\n  mod p384\n' % (b, b) + seven % ('in', 'in') + '  out s r64 i0x6\n  s = %s - r\nend\n' % hex(2**384 - P), '')
    return dict(n=6, body=[['app', str(a), '7'] + ins, ['app', str(b), '6'] + ['n%d' % i for i in range(6, 13)]],
                outs=['n%d' % i for i in range(13, 19)]), ['part%d' % a, 'part%d' % b]


def put(path, t):
    if not os.path.exists(path) or open(path).read() != t:
        open(path, 'w').write(t)


HEAD = '-- Generated by gen.py. Do not edit.\n'
OPEN = 'open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Arith NistP.Arith.Net NistP.Arith.Glue\n\n'


def main(path, d, ns):
    """writes DIR/{Code,Parts,Words,Routines}.lean with their data; returns the stages that are sequences of calls"""
    import stage_lean
    F = S.File(path)
    os.makedirs(d, exist_ok=True)
    jobs = 'first %d\n' % FIRST + F.jobs()
    open(d + '/code.jobs', 'w').write(jobs)
    r = subprocess.run(['symx', d + '/code.jobs', d + '/code'] + F.files, capture_output=True, text=True)
    if r.returncode or 'check false' in r.stdout:
        sys.exit(r.stdout + r.stderr)
    os.remove(d + '/code.probes')
    os.remove(d + '/code.jobs')
    fns = read(d + '/code.fn')
    by = {FIRST + i: s for i, s in enumerate(F.stages)}
    names = [n for n, _ in fns[FIRST:]]
    parts, glued, plain = Parts(), {}, {}
    parts.upto = any(c == 'P' for s in F.stages if not s.raw for _, c in elems(s.o))
    for i, s in by.items():
        f = fns[i][1]
        if s.raw:
            continue
        if s.name in ('head', 'sqr_neg'):
            glued[s.name] = negated(s, f, parts)[0]
        elif any(x[:2] == ['op', 'umulh'] for x in f['body']):
            plain[s.name] = f
        else:
            glued[s.name] = carve(s, f, by, parts)[0]
    assert len(parts.fns) <= FIRST
    # the half that ends in shifts is proved by hand (Half.lean)
    halves = [n for n in parts.stages if parts.fns[int(n.split('_')[0][4:])]['body'][-1][0] == 'cat']
    for n in halves:
        del parts.stages[n]
    small = ''.join(text(i, 'part%d' % i, parts.fns[i] if i < len(parts.fns) else None) for i in range(FIRST))
    put(d + '/parts.fn', small + ''.join(text(FIRST + i, n, glued.get(n)) for i, n in enumerate(names)))
    open(d + '/words.fn', 'w').write(small + ''.join(text(FIRST + i, n, plain.get(n)) for i, n in enumerate(names)))
    t = 'table words.fn\ncode %s.Parts words\nnamespace %s\n' % (ns, ns) + ''.join(x for x, _ in parts.stages.values())
    st = None
    for l in open(path):
        w = l.split()
        if w[:1] in (['seg'], ['file'], ['stage'], ['entry']):
            st = next((s for s in F.stages if s.name == w[1] and s.name in plain), None)
            if st:
                called = {by[int(x[1])].name for x in plain[st.name]['body'] if x[0] == 'app'}
                u = [s.name for s in F.stages if s.name in called]
                t += 'stage %s %s\n' % (w[1], w[1]) + ('  use %s\n' % ' '.join(u) if u else '')
        elif st and w and w[0] in ('in', 'out') and w[1] not in ('bound', 'tie'):
            side = st.i if w[0] == 'in' else st.o
            t += '  %s %s %s %s\n' % (w[0], w[1], w[2], ' '.join('i%d' % side.places.index(p) for p in S.words(w[3:])))
        elif st and w and (w[0] in ('in', 'out', 'mod', 'end', 'given', 'opt') or '=' in w):
            t += l
    put(d + '/words.stages', t)
    if subprocess.run([sys.executable, os.path.join(TOOLS, 'stage.py'), 'lean', d + '/words.stages', '-o', d]).returncode:
        sys.exit('not proved')
    os.remove(d + '/words.fn')
    for x in os.listdir(d + '/words'):
        if x.endswith('.spec'):
            os.remove(os.path.join(d, 'words', x))
    rel = lambda p: os.path.relpath(os.path.realpath(p), os.path.realpath(d))
    digest = lambda fs: '-- Digest of the files that are read: %s\n' % hashlib.sha256(b''.join(open(x, 'rb').read() for x in fs)).hexdigest()[:16]
    put(d + '/Code.lean', HEAD + digest(F.files + [d + '/code.con', d + '/code.fn']) + 'import Mathlib.Data.Nat.ModEq\nimport Isa.AbiExtract\nimport NistP.Machine.Compiled\nimport Isa.Sym.Extract\n/-! # The program, and the contracts of its segments -/\nnamespace %s\n' % ns +
        'open Isa Isa.Core Isa.X86 Isa.Sym\n\nx86_program prog %s\n\nsym_extract code prog "code"\n\nabi_extract code prog "code"\n\nend %s\n' % (
            ' '.join('"%s"' % rel(p) for p in F.files), ns))
    t = HEAD + digest([d + '/parts.fn']) + 'import %s.Code\nimport NistP.Word.Table\n/-! # The small parts, and the meaning of all functions -/\nnamespace %s\n' % (ns, ns)
    t += 'open Isa Isa.Sym NistP.Word Isa.Word\n\nfn_table words from "parts.fn"\n\n'
    t += ''.join('def words.%s : Fn := code.%s.fn\n' % (n, n) for n in plain)
    t += '\ndef table : Table := [%s]\n\n' % stage_lean.wrap(', '.join(
        ['some~words.part%d' % i if i < len(parts.fns) else 'none' for i in range(FIRST)] + ['some~code.%s.fn' % n for n in names]))
    t += 'def calls : Calls := close ⟨fun _ _ => [], fun _ _ => True⟩ 0 table\n\n'
    t += 'theorem implements : Implements calls table := close_implements _ _ (by cert_decide)\n\n'
    t += 'theorem impl {i : Nat} {f : Fn} (e : table[i]? = some (some f)) : Impl calls i f :=\n'
    t += '  ⟨fun x => (implements i f e x).1, fun x => (implements i f e x).2.1⟩\n\n'
    t += 'theorem pre_all : ∀ i x, calls.pre i x :=\n  implements.pre_all (by cert_decide) (by cert_decide) fun i h x => by\n'
    t += '    rw [calls, (close_open _ _ i h).2]; trivial\n\nend %s\n' % ns
    put(d + '/Parts.lean', t)
    W = open(d + '/Words.lean').read()
    t = HEAD + 'import %s.Words\nimport NistP.Cores.P384Adx.Half\n/-! # The routines that the stages call -/\n' % ns
    t += 'set_option exponentiation.threshold 600\nset_option maxRecDepth 8000\nnamespace %s\n' % ns + OPEN
    segs, names = names, [(n, n.split('_')[0]) for n in sorted(parts.stages, key=lambda n: parts.upto * (n.count('P') + 9 * n.count('L')))] + [(n, n) for n in plain]
    t += 'def routines : List Routine := [\n%s]\n\n' % ',\n'.join('  ⟨%s.inp, %s.out, words.%s.id, %s.chain⟩' % (n, n, f, n) for n, f in names)
    t = t[:-3] + ''.join(',\n  ⟨anyElement, anyElement, words.%s.id, ⟨1, [], [.mul (.const oneHalf) (.var 0)]⟩⟩' % n.split('_')[0] for n in halves) + ']\n\n'
    t += 'theorem routines_ok : ∀ r ∈ routines, r.Ok calls :=\n'
    for n, f in names:
        k = len(re.findall(r'\(h_', re.search(r'namespace %s\n.*?theorem refines(.*?):=' % n, W, re.S)[1]))
        t += '  ok_cons (ok_of_refines (implements _ _ rfl) (%s.refines calls%s)) <|\n' % (n, ' (implements _ _ rfl)' * k)
    t += '  ok_cons (half_ok (implements _ _ rfl) (by native_decide)) <|\n' * len(halves)
    t += '  ok_nil\n\n'
    for s in F.stages:
        if s.name in glued:
            t += 'namespace %s\n\n' % s.name + stage_lean.side(S, 'inp', s.i, {}, 'The input words.') + stage_lean.side(S, 'out', s.o, {}, 'The result words.')
            t += 'theorem same : sameFn (pickTable (· < 48) table 0) 1 code.%s.fn words.%s = true := by native_decide\n\nend %s\n\n' % (s.name, s.name, s.name)
    put(d + '/Routines.lean', t + 'end %s\n' % ns)
    return list(glued), segs
