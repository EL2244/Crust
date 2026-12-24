#!/usr/bin/env python3
"""gen.py [SMALL]: the proof of [k]P on P-384 in words (gen/times384.go), from the text of SMALL/asm/machine_aarch64.S and the lines that the generator states (lines.json, from LINES384).
Each piece is cut into parts (carve.py); Words.lean proves the parts and their sequences, Main.lean compares them with the code.  symx64 and stagex on PATH.
The theorem is about code.S; Small/RoutineA64/Linked.lean finds that text in the machine's.  paciasp and autiasp, first and last, are read as nop.  The rest is not trusted."""
import collections, json, os, re, subprocess, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.realpath(__file__))
PROOFS = os.path.realpath(HERE + '/../../../..')
sys.path[:0] = [HERE + '/..', HERE + '/../words']
NAME, NS, FIRST, RECODE = 'fastp384_core_mul_a64_v2', 'NistP.Routines.A64.Times384', 64, 62
import carve
put = lambda p, t: open(HERE + '/' + p, 'w').write(t)


def text(small):
    s = open(small + '/asm/machine_aarch64.S').read()
    s = re.sub(r'/\*.*?\*/', '', s[s.index('L%s:' % NAME):s.index('L%s_to:' % NAME)], flags=re.S)
    l = [x.strip() for x in s.split('\n') if x.strip() and not x.strip().startswith('.cfi')]
    assert [(i, x) for i, x in enumerate(l) if x.startswith('hint')] == [(1, 'hint #25'), (len(l) - 2, 'hint #29')] and l[-1] == 'ret'
    l[1] = l[-2] = 'nop'
    l.insert(l.index('str x0, [sp, #624]') - 2, 'Ltimes384_rows_end:')
    put('code.S', '#include "fastp_asm_a64.h"\n/* Written by gen.py; do not edit. */\nFASTP_TEXT times_384\n' + ''.join((x if x.endswith(':') else '  ' + x) + '\n' for x in l).replace('Lfastp', 'Lm_fastp').replace('Ltimes', 'Lm_times'))
    return l


def recipes():
    """raise: v = n + H"""
    import carve, routines, lines384
    reads, formula, line = routines.reads, routines.formula, carve.Lines.line
    routines.reads = lambda e: [w for w in reads(e) if w != 'raise']
    routines.formula = lambda e: '%s + %s' % (e[6:-1], hex(carve.H)) if e.startswith('raise') else formula(e)
    def more(s, text, n):
        if m := re.fullmatch(r'(\w+) = raise\((\w+)\)', text):
            return m[1], lines384.Value(s.o.note(s.o.add(s.get(m[2]).words, lines384.C.words(carve.H))[0], carve.OFFSET, 'linear'), carve.OFFSET, None)
        return line(s, text, n)
    carve.Lines.line = more


class Place:
    def __init__(s, base, at, n): s.base, s.at, s.n = base, at, n


def pieces(order):
    """name -> lines, {name: (place, class)} in the order of the formulas"""
    import carve
    code = open(HERE + '/code.S').read()
    cls, found = [carve.T, carve.L, carve.WIDE, carve.OFFSET], collections.OrderedDict()
    for r in json.load(open(HERE + '/lines.json')):
        if 'Lm_times384_%s_end:' % r['Piece'] not in code: continue
        lines, where, made = found.setdefault(r['Piece'], ([], {}, set()))
        see = lambda x: re.fullmatch(r'(\d) \{(\w*) (\d+)\}', x).groups()
        for x in r['Reads'] or []:
            n, x = x.split(' ', 1)
            c, b, a = see(x)
            if n not in made: where.setdefault(n, (Place(b, int(a), 12 if c == '2' else 6), cls[int(c)]))
        c, b, a = see(r['Writes'])
        n = r['Line'].split()[0]
        lines.append(r['Line']); made.add(n)
        if b and not (b == 'sp' and 288 <= int(a) < 624): where.setdefault(n, (Place(b, int(a), 12 if c == '2' else 6), cls[int(c)]))
    return {p: (l, dict(sorted(w.items(), key=lambda e: order.get(p, '').split().index(e[0]) if p in order else 0))) for p, (l, w, _) in found.items()}


ORDER = dict(twice='X N Z K E S', tangent='S E', add='X N Z K E x v', start='F x v X N E', last='X N Z F x y z')
LEAVES = 'mul square plus sub minus half unh raise'.split()      # each also with its result over an operand, or over both
FRONT, TANGENT, BACK, TWICE, ADD = range(57, 62)


def called(found):
    """start and last are calls of leaves; a doubling and an addition of the model are two pieces each"""
    at = lambda b, a, c=carve.T: (Place(b, a, 6), c)
    found['start'] = 'N = unh(v); X ~ x; A = F*F; g = (x - A)*(x + A); E = g + g + g'.split('; '), dict(F=at('sp', 1168), x=at('x0', 0), v=at('x0', 48, carve.OFFSET), X=at('sp', 0), N=at('sp', 48), E=at('sp', 192))
    found['last'] = 'x ~ X; y = half(N); z = Z*F'.split('; '), dict(X=at('sp', 0), N=at('sp', 48), Z=at('sp', 96), F=at('sp', 1168), x=at('x0', 0), y=at('x0', 48), z=at('x0', 96))
    state = {x: found['twice'][1][x] for x in 'XNZKE'}
    return dict(twice=(found['twice'][0] + found['tangent'][0], state), add=(found['twice'][0] + found['add'][0], state | {x: found['add'][1][x] for x in 'xv'}), start=found['start'], last=found['last'])


def jobs(found, to=HERE, only=None):
    from routines import sides
    t, segs = 'first %d\n' % FIRST, collections.OrderedDict()
    words = lambda p: ' '.join('[%s+%d]' % (p.base or 'B9', p.at + 8 * i) for i in range(p.n))
    for name, (lines, where) in sorted(found.items(), key=lambda e: e[0] not in LEAVES):
        for k in range((4 if len(where) == 3 else 2) if name in LEAVES else 1):
            seg = name + '_%d' % k * bool(k)
            if only and seg not in only: continue
            segs[seg] = name
            ins, outs = sides(lines, where)
            t += 'seg %s Lm_times384_%s\n' % (seg, name) + ' stop Lm_times384_%s_end\n' % name * (name in ORDER) + ' align sp 16 0\n gap 0\n' + ' strict\n use %s\n' % ' '.join(x for x in segs if segs[x] in LEAVES) * (name in ('start', 'last'))
            if k: t += ' region B1 0 48 w\n ptr x0 B1 0\n' + ''.join(' ptr x%d B1 0\n' % r for r in (1, 2) if k & r)
            if k == 3: ins = ins[:1]
            if any(not p.base for p, _ in where.values()): t += ' region B9 0 96 r\n ptr [sp+624] B9 0\n'
            t += ' in %s\n out %s\nend\n' % tuple(' '.join(words(where[x][0]) for x in l) for l in (ins, outs))
    table = [s for s in segs if segs[s] not in ORDER]
    t += 'seg table Lm_%s+16\n stop Lm_times384_planes-4\n align sp 16 0\n use %s\n in [x2]x18\n out [sp+1472]x384 [sp+1168]x6\nend\n' % (NAME, ' '.join(table))
    t += 'seg planes Lm_times384_planes-4\n stop Lm_times384_digits\n align sp 16 0\n in [sp+1472]x384\n out [sp+4544]x384\nend\n'
    t += 'seg rows Lm_times384_bytes\n stop Lm_times384_rows_end\n align sp 16 0\n in x8 x9 x10 x11 x12 x13 x7 [sp+4544]x384\n out [sp+7616]x768\nend\n'
    t += 'entry core Lm_%s out:144 in:48 in:144\n apart\n keeps\n void\n use table planes rows start twice tangent add last\nend\n' % NAME
    open(to + '/code.jobs', 'w').write(t)
    r = subprocess.run(['symx64', to + '/code.jobs', to + '/code', to + '/code.S'], capture_output=True, text=True)
    if r.returncode or 'check false' in r.stdout: sys.exit(r.stdout + r.stderr)
    if only: return segs
    ids, fns = list(segs), carve.read(to + '/code.fn')      # again, without the forms of leaves that nothing calls
    return jobs(found, to, set(ORDER) | {'plus'} | {ids[int(x[1]) - FIRST] for n in ('table', 'start', 'last') for x in fns[n]['body'] if x[0] == 'app'})


N = lambda a, n: ['n%d' % i for i in range(a, a + n)]
HEAD = '-- Generated by gen.py. Do not edit.\n'


def flat(f, id, cuts):
    """f with its pieces as sequences of parts"""
    m, body, k, nxt = {a: a for a in N(0, f['n'])}, [], f['n'], f['n']
    for x in f['body']:
        g = cuts[id[int(x[1])]]
        loc = [m.get(a, a) for a in x[3:]]
        at = lambda a: loc[int(a[1:])] if a[0] == 'n' else a
        for y in g['body']:
            body.append(y[:3] + [at(a) for a in y[3:]]); loc += N(nxt, int(y[2])); nxt += int(y[2])
        m.update({'n%d' % (k + j): at(a) for j, a in enumerate(g['outs'])})
        k += int(x[2])
    return dict(n=f['n'], body=body, outs=[m[a] for a in f['outs']])


VEIL = '0x5555555555555555'


def unveiled(f):
    """f without the flips of the top word of E"""
    m, body = {a: a for a in N(0, f['n'])}, []
    for i, s in enumerate(f['body']):
        s = carve.rename(s, lambda a: m.get(a, a))
        if s[:2] == ['op', 'xor'] and VEIL in s: m['n%d' % (f['n'] + i)] = next(a for a in s[2:4] if a != VEIL)
        else: m['n%d' % (f['n'] + i)] = 'n%d' % (f['n'] + len(body)); body.append(s)
    return dict(n=f['n'], body=body, outs=[m[a] for a in f['outs']])


def veiled(id, n, m, before):
    """a call from n words to m, with a flip of the last word before or after it"""
    if before: return dict(n=n, body=[['op', 'xor', 'n%d' % (n - 1), VEIL, '0x0'], ['app', str(id), str(m)] + N(0, n - 1) + ['n%d' % n]], outs=N(n + 1, m))
    return dict(n=n, body=[['app', str(id), str(m)] + N(0, n), ['op', 'xor', 'n%d' % (n + m - 1), VEIL, '0x0']], outs=N(n, m - 1) + ['n%d' % (n + m)])


PAIRS = dict(twice=dict(n=36, body=[['app', str(FRONT), '30'] + N(0, 36), ['app', str(TANGENT), '12'] + N(60, 6)], outs=N(36, 24) + N(66, 12)),
             add=dict(n=48, body=[['app', str(FRONT), '30'] + N(0, 36), ['app', str(BACK), '36'] + N(48, 18) + N(36, 12)], outs=N(78, 36)))


def ladder(id, k):
    """a window; the look-ups, the highest digit first; the core as calls"""
    window = dict(n=48, body=[['app', id['twice'], '36'] + N(0 if j == 0 else 12 + 36 * j, 36) for j in range(5)] + [['app', id['add'], '36'] + N(192, 36) + N(36, 12)], outs=N(228, 36))
    select = dict(n=392, body=[['app', id['planes'], '384'] + N(8, 384), ['app', id['rows'], '768'] + N(0, 6) + ['n7'] + N(392, 384)], outs=[a for i in range(63, -1, -1) for a in N(776 + 12 * i, 12)])
    rows, F, st = 24 + 390 + 7, N(24 + 384, 6), 24 + 390 + 7 + 768
    body = [['app', id['table'], '390'] + N(6, 18), ['app', str(RECODE), '7'] + N(0, 6), ['app', str(k + 1), '768'] + N(414, 6) + ['0x0', 'n420'] + N(24, 384), ['app', id['start'], '18'] + F + N(rows, 12)]
    state = N(st, 12) + ['0x1'] + ['0x0'] * 11 + N(st + 12, 6) + ['0x0'] * 6
    for j in range(63):
        body.append(['app', str(k), '36'] + state + N(rows + 12 * (j + 1), 12)); state = N(st + 18 + 36 * j, 36)
    body.append(['app', id['last'], '18'] + state[:18] + F)
    steps, at = body[:4], st + 18      # the same step by step, with the flips
    state = N(st, 12) + ['0x1'] + ['0x0'] * 11 + N(st + 12, 6) + ['0x0'] * 6
    for j in range(63 * 6):
        if j: steps.append(['op', 'xor', 'n%d' % (at - 1), VEIL, '0x0']); state, at = state[:35] + ['n%d' % at], at + 1
        steps += [['app', id['add' if j % 6 == 5 else 'twice'], '36'] + state + N(rows + 12 * (j // 6 + 1), 12) * (j % 6 == 5), ['op', 'xor', 'n%d' % (at + 35), VEIL, '0x0']]
        state, at = N(at, 36), at + 37
    steps.append(['app', id['last'], '18'] + state[:18] + F)
    return window, select, dict(n=24, body=body, outs=N(st + 18 + 36 * 63, 18)), dict(n=24, body=steps, outs=N(at, 18))


def stage(name, lines, where, uses):
    import carve, routines as R
    s = '## %s.\nstage %s %s\n  use %s\n  mod p384\n' % ('; '.join(lines), name, name, ' '.join(dict.fromkeys(uses)))
    for t, names in zip(('in', 'out'), R.sides(lines, where)):
        at = 0
        for x in names:
            p, c = where[x]
            s += '  %s %s r64 i%dx%d\n' % (t, x, at, p.n) + ('  %s bound %s %s\n' % (t, x, carve.BOUND[c]) if c in carve.BOUND else '')
            at += p.n
    return s + ''.join('  %s = %s\n' % (d, R.formula(e)) for d, _, e in map(R.split, lines)) + 'end\n'


if __name__ == '__main__':
    if sys.argv[1:]: text(sys.argv[1])
    recipes()
    found = pieces(ORDER)
    whole = called(found)
    segs = jobs(found)
    for x in ('jobs', 'probes'):
        if os.path.exists(HERE + '/code.' + x): os.remove(HERE + '/code.' + x)
    fns, parts, cuts, t = carve.read(HERE + '/code.fn'), carve.Parts(), {}, ''
    names = list(segs) + ['table', 'planes', 'rows', 'core_1', 'core_2']
    id = {FIRST + i: n for i, n in enumerate(names)}
    for s, n in segs.items():
        if s.endswith('_3'): cuts[s] = flat(dict(n=6, body=[['app', '0', '6'] + N(0, 6) * 2], outs=N(6, 6)), [n], cuts)
        elif n not in ('start', 'last'): cuts[s], _ = carve.carve(unveiled(fns[s]), *found[n], False, parts)
    assert len(parts.fns) <= FRONT
    pieces = {n: flat(PAIRS[n], {FRONT: 'twice', TANGENT: 'tangent', BACK: 'add'}, cuts) if n in PAIRS else flat(fns[n], id, cuts) for n in whole}
    for n in whole: t += stage(n, *whole[n], [x for x, (i, _) in parts.stages.items() if str(i) in {y[1] for y in pieces[n]['body']}])
    k = FIRST + len(names)
    window, select, core, steps = ladder({n: str(FIRST + i) for i, n in enumerate(names)} | dict(twice=str(TWICE), add=str(ADD)), k)
    table = flat(fns['table'], id, cuts)
    put('flat.fn', ''.join('extern %d x%d\n' % (i, i) for i in range(k)) + ''.join(carve.text(k + i, n, g) for i, (n, g) in enumerate((
        ('window', window), ('select', select), ('table', table), ('core', core), ('steps', steps), ('twice', veiled(FRONT, 36, 30, True)), ('tangent', veiled(TANGENT, 6, 12, False)), ('add', veiled(BACK, 30, 36, False)),
        ('double', PAIRS['twice']), ('sum', PAIRS['add']), ('front', cuts['twice']), ('behind', cuts['tangent']), ('back', cuts['add'])))))
    put('words.fn', ''.join(carve.text(i, 'part%d' % i, g) for i, g in enumerate(parts.fns)) + ''.join(carve.text(len(parts.fns) + i, n, pieces[n]) for i, n in enumerate(whole)))
    put('words.stages', 'table words.fn\ncode %s.Parts words\nnamespace %s\n' % (NS, NS) + parts.text().replace(' Hand.', ' Cores.A64P384.Hand.') + t)
    import hashlib
    digest = lambda *p: '-- Digest of the files that are read: %s\n' % hashlib.sha256(b''.join(open(HERE + '/' + x, 'rb').read() for x in p)).hexdigest()[:16]
    put('Parts.lean', HEAD + digest('words.fn') + 'import Isa.Word.Text\n/-! # The parts, and the pieces as sequences of parts -/\nnamespace %s\nopen Isa Isa.Word\n\nfn_table words from "words.fn"\n\nend %s\n' % (NS, NS))
    if subprocess.run([sys.executable, PROOFS + '/tools-machine/stage.py', 'lean', HERE + '/words.stages', '-o', HERE]).returncode: sys.exit('NOT PROVED')
    put('Code.lean', HEAD + digest('code.S', 'code.con', 'code.fn', 'code.abi64', 'flat.fn') + ''.join('import %s\n' % m for m in 'Isa.Sym.Extract NistP.Machine.Compiled Isa.A64.AbiExtract Isa.A64.AbiJobsSound Isa.A64.LayerSound Isa.Word.Text'.split()) +
        '/-! # The program, and the contracts of its pieces -/\nnamespace %s\nopen Isa Isa.Core Isa.X86 Isa.Sym\n\na64_program prog "code.S"\n\nsym_extract code prog "code"\n\nabi_extract64 code prog "code"\n\nfn_table flat from "flat.fn"\n\nend %s\n' % (NS, NS))
    W = open(HERE + '/Words.lean').read()
    hyps = lambda x: ' (implements _ _ rfl)' * len(re.findall(r'\(h_part\d+', re.search(r'namespace %s\n.*?theorem holds(.*?):=' % x, W, re.S)[1]))
    hand = lambda n: '  by ' in parts.stages[n][1]
    used = {n: v for n, v in parts.stages.items() if str(v[0]) in {x[1] for x in table['body']}}
    t = open(HERE + '/Main.lean.in').read()
    t = t.replace('TABLE', ',\n  '.join(['some words.part%d' % i if i < len(parts.fns) else {FRONT: 'some flat.front', TANGENT: 'some flat.behind', BACK: 'some flat.back', TWICE: 'some flat.double', ADD: 'some flat.sum', RECODE: 'some recodeFn'}.get(i, 'none') for i in range(FIRST)] + ['some flat.' + n if n in ('twice', 'tangent', 'add') else 'some code.%s.fn' % n for n in names] + ['some flat.window', 'some flat.select']))
    t = t.replace('PARTS', ',\n  '.join('⟨%s.spec.inp, %s.spec.out, words.part%d.id, %s⟩' % (n, n, i, n + ('.spec.prog.chain' if hand(n) else '.chain')) for n, (i, _) in used.items()))
    t = t.replace('OKS', ''.join('  ok_cons (%s) <|\n' % ('ok_of_holds (implements _ _ rfl) (%s.holds calls%s) rfl rfl' % (n, hyps(n)) if hand(n) else 'ok_of_refines (implements _ _ rfl) (%s.refines calls)' % n) for n in used))
    for n in whole: t = t.replace('HOLDS_' + n, '(%s.holds calls%s)' % (n, hyps(n)))
    t = t.replace('IMPLS', ' '.join('impl_' + n if n in ('twice', 'tangent', 'add') else '(impl rfl)' for n in [x for x in names[:-2] if x not in ORDER] + ['start', 'twice', 'tangent', 'add', 'last']))
    put('Main.lean', HEAD + t)
    both = open(HERE + '/Code.lean').read() + t.replace('import %s.Code\n' % NS, '')
    put('whole.txt', ''.join(re.findall(r'^import .*\n', both, re.M)) + re.sub(r'^import .*\n', '', both, flags=re.M))      # for faults.py
    subprocess.run([sys.executable, PROOFS + '/tools-kernel/intree.py', NS + '.Main'], check=True)
