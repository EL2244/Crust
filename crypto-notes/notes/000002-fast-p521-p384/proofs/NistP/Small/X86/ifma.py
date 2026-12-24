#!/usr/bin/env python3
"""ifma.py [spans|faults]: writes the stage files and the modules Code and Means of the IFMA fields from FIELD.fn and FIELD.fn.pieces, which smallx writes.
With faults it changes one instruction at a time, which has to be refused (needs smallx).  With spans it finds the ranges of the classes inside TWICE and STEP instead (Check/IfmaSpans.lean; needs stagex).  Not trusted."""
import concurrent.futures, hashlib, json, itertools, os, re, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
w521 = [47 + (14 - k) // 11 for k in range(11)]
outer = {'ifma384': lambda c: [(0, 9 << 45 if c == 0 else 6 << 48 if c == 100 else 3 * 2**48 - 1)] * 8, 'ifma521': lambda c: [(0, 2**w + 2**13 if c == 0 else 2**(w + 4) if c == 100 else 2**(w + 1) - 2) for w in w521]}
head = {'ifma384': '', 'ifma521': 'fmt el 2^0 2^379 2^237 2^95 2^474 2^332 2^190 2^48 2^427 2^285 2^143\n'}

for f in ('384', '521'): head['ifma128' + f] = head['ifma' + f]
span_of = lambda f: outer['ifma' + f[-3:]]
num = lambda s: eval(s.replace('^', '**'))

def pieces(f):
    have = set(re.findall(r'^fn \d+ (\w+)', open('%s/%s.fn' % (here, f)).read(), re.M))
    rows = [[x.strip() for x in l.split(';')] for l in open('%s/%s.fn.pieces' % (here, f))]
    return [(n, eval(i), int(o), a.removeprefix('1 * '), b) for n, i, o, a, b in rows if n in have]

def value(f, name, x):
    """the function on the words x"""
    M, text = 2**64 - 1, re.search(r'^fn \d+ %s \d+\n(.*?)^end' % name, open('%s/%s.fn' % (here, f)).read(), re.M | re.S)[1]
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

def less(t, ins, more): return re.sub(r'v(\d+)', lambda m: '(%s - %d)' % (m[0], more[ins[int(m[1])]]) if more.get(ins[int(m[1])]) else m[0], t)

def stage(f, x, span, more, out=True):
    n, ins, o, a, b = x
    a, b = less(a, ins, more), less(b, ins, more)
    L, fmt = len(span(0)), 'el' if head[f] else 'r48'
    rng = lambda c: ' : ' + ' '.join('%#x..%#x' % r for r in span(c))
    return ['stage %s %s' % (n, n), '  mod p' + f[-3:]] + ['  in v%d %s i%dx%d%s' % (k, fmt, L * k, L, rng(c)) for k, c in enumerate(ins)] + \
        ['  out r %s i0x%d%s' % (fmt, L, rng(o) if out else ''), '  r = ' + a + (' * ' + b) * bool(b) + (' + %d' % more.get(o, 0)) * bool(more.get(o)), 'end']

def proved(f, x, span, more, out=False):
    """the ranges of the result"""
    with tempfile.TemporaryDirectory() as t:
        open(t + '/x.stages', 'w').write('table %s/%s.fn\n%s%s\n' % (here, f, head[f], '\n'.join(stage(f, x, span, more, out))))
        r = subprocess.run([sys.executable, here + '/../../../tools-machine/stage.py', 'check', t + '/x.stages', '-o', t], capture_output=True, text=True)
        if ': PROVED' in r.stdout: return {int(i): (num(a), num(b)) for a, b, i in re.findall(r'out range (\S+) (\S+) : (\d+)', open('%s/%s.spec' % (t, x[0])).read())}

def find(f):
    l, fresh = pieces(f), outer[f](0)
    s = {x[2]: fresh for x in l if x[0] == 'step4r3' or x[0][:6] == 'step5r'}      # STEP begins with products and sums
    span, more = lambda c: outer[f](c) if c < 200 else s[c], {}
    p, at = (2**521 - 1, [0, 379, 237, 95, 474, 332, 190, 48, 427, 285, 143]) if head[f] else (2**384 - 2**128 - 2**96 + 2**32 - 1, range(0, 384, 48))
    total = lambda w: sum(v << k for v, k in zip(w, at))
    for turn in range(40):
        old = dict(s)
        for x in l:
            if x[2] < 200 or not all(c < 200 or c in s for c in x[1]): continue
            w = [[(a + b) // 2 for a, b in span(c)] for c in x[1]]
            v = {'v%d' % k: total(u) - more.get(c, 0) for k, (u, c) in enumerate(zip(w, x[1]))}
            more[x[2]] = (total(value(f, x[0], sum(w, []))) - eval(x[3], v) * eval(x[4] or '1', v)) % p
            got = proved(f, x, span, more)
            if got is None: sys.exit('%s %s fails' % (f, x[0]))
            if head[f] and x[4]:      # the checker sharpens bounds when it is asked to: columns lie near those at the corners
                corners = lambda c: [[pick(a, b, 2**k - 1) for (a, b), k in zip(span(c), w521)] for pick in (lambda a, b, m: a, lambda a, b, m: b, lambda a, b, m: min(a | m, b), lambda a, b, m: max(a, (b & ~m) - 1), lambda a, b, m: max(a, b & ~m))]
                seen = list(zip(*(value(f, x[0], sum(w, [])) for w in itertools.product(*map(corners, x[1])))))
                for room in (13 << 52, 20 << 52, 27 << 52):
                    ask = {k: (max(got[k][0], min(v) - room, 0), min(got[k][1], max(v) + room)) for k, v in enumerate(seen)}
                    if proved(f, x, lambda c: list(ask.values()) if c == x[2] else span(c), more, True): got = ask; break
            g = 40 if f == 'ifma384' else 46 if x[4] else 8      # rounded, so that the loops close
            new = [(a >> g << g, -(-b >> g) << g) for k, (a, b) in sorted(got.items())]
            s[x[2]] = [(min(a, c), max(b, d)) for (a, b), (c, d) in zip(new, s.get(x[2], new))]
        if s == old: return s, more
    sys.exit('no end')

def spans():
    text = '-- Written by X86/ifma.py. Do not edit.\n/-! # The least and the most of each limb in the classes inside TWICE and STEP (Check/Ifma) -/\nnamespace NistP.Small.X86.Ifma\n'
    for f in outer:
        s, more = find(f)
        text += '\ndef more%s : List (Nat × Nat) := [%s]\n' % (f[4:], ',\n  '.join('(%d, %#x)' % x for x in sorted(more.items()) if x[1]))
        text += '\ndef spans%s : List (Nat × List (Nat × Nat)) := [\n%s]\n' % (f[4:], ',\n'.join('  (%d, [%s])' % (c, ', '.join('(%#x, %#x)' % r for r in l)) for c, l in sorted(s.items())))
    open(here + '/../Check/IfmaSpans.lean', 'w').write(text + '\nend NistP.Small.X86.Ifma\n')

def expr(ins, o, a, b, more):
    var = lambda v: '.sub (.var %s) (.num %d)' % (v, more[ins[int(v)]]) if ins[int(v)] in more else '.var ' + v
    def one(t):
        l = re.findall(r'([+-]) v(\d+)', t)
        e, l = (var(l[0][1]), l[1:]) if l[0][0] == '+' else ('.num 0', l)
        for s, v in l: e = '.%s (%s) (%s)' % ('add' if s == '+' else 'sub', e, var(v))
        return '.mul (.num %s) (%s)' % (t[0], e) if t[0] != '(' else e
    e = '.mul (%s) (%s)' % (one(a), one(b)) if b else one(a)
    if m := re.fullmatch(r'\(0 - v(\d+)\)', a): e = '.sub (.num 0) (.mul (%s) (%s))' % (var(m[1]), one(b) if b else '.num 1')
    return '.add (%s) (.num %d)' % (e, more[o]) if o in more else e

def write(f):
    c, cap = f[-3:], f.capitalize()
    L, W, fmt = (8, 6, 'r48') if c == '384' else (11, 9, 'el')
    inner, more = (dict(eval(re.search(r'def %s%s .*? := (\[.*?\])\n\n' % (k, c), open(here + '/../Check/IfmaSpans.lean').read(), re.S)[1])) for k in ('spans', 'more'))
    span = lambda k: span_of(f)(k) if k < 200 else inner[k]
    full, p, n = '0..2^64-1', 'p' + c, 'n' + c
    top = {'p384': 2**384 - 2**128 - 2**96 + 2**32 - 1, 'p521': 2**521 - 1, 'n384': 2**384 - 2**189, 'n521': 2**521 - 2**258}
    below = lambda x, i, m, k: ['  in %s r64 i%dx%d : %s' % (x, i, k, ' '.join('0..%d' % min(2**64 - 1, (top[m] - 1) >> (64 * j)) for j in range(k))), '  in bound %s 0..%s-1' % (x, m)]
    el = lambda side, x, k: ['  %s %s %s i0x%d : %s' % (side, x, fmt, L, ' '.join('%#x..%#x' % r for r in span(k)))]
    out = ['# Generated by ifma.py. Do not edit.', 'table %s.fn' % f, 'code NistP.Small.X86.%sCode NistP.Small.X86.%s' % (cap, f), 'namespace NistP.Small.X86.%sArith' % cap, 'kernel'] + head[f].splitlines()
    out += ['stage add add', '  mod w576', '  in a r64 i0x9 : ' + full, '  in b r64 i9x9 : ' + full, '  out r r64 i0x9 : ' + full, '  r = a + b', 'end']
    out += ['stage mont mont', '  mod ' + n] + below('a', 0, n, 9) + below('b', 9, n, W) + ['  out r r64*2^%d i0x9 : %s' % (64 * W, full), '  out bound r 0..2*%s-1' % n, '  r = a b', 'end']
    out += ['stage set set', '  mod ' + p] + below('a', 0, p, W) + el('out', 'r', 0) + ['  r = a', 'end']
    out += ['stage sum sum', '  mod ' + p] + el('in', 'a', 1) + ['  out r r64 i0x9 : ' + full, '  out bound r 0..4*%s-1' % p, '  r = a', 'end']
    l = pieces(f)
    for x in l: out += stage(f, x, span, more)
    links = json.load(open('%s/%s.links.json' % (here, f)))      # turns.py
    out[5:5] = links['head']; out += links['stages']
    open('%s/%sArith.stages' % (here, f), 'w').write('\n'.join(out) + '\n')
    open('%s/%sCode.lean' % (here, cap), 'w').write('-- Generated by ifma.py. Do not edit.\n-- Digest of the file that is read: %s\nimport Isa.Word.Text\nnamespace NistP.Small.X86\nfn_table %s from "%s.fn"\nend NistP.Small.X86\n' % (
        hashlib.sha256(open('%s/%s.fn' % (here, f), 'rb').read()).hexdigest()[:16], f, f))
    C, par, X, cls, K = 'P' + c, 'params' + c, 'formatIfma' + c, 'classIfma' + c, '(by decide +kernel)'
    nine = lambda i: ".data 0 (List.range' %d 9)" % i
    number = lambda name, ins, w: '[{ name := "%s", ins := [%s], outs := [.data 0 (List.range %d) 0] }]' % (name, ', '.join(ins), w)
    one = lambda s: '(same (%s.refines G) rfl fun a => by obtain ⟨_, e, h⟩ := %s.steps a; exact h.trans (by rw [e]))' % (s, s)
    two = lambda s: '(fun a b => by obtain ⟨_, e, h⟩ := %s.steps a b; exact h.trans (by rw [e]))' % s
    cases = {}
    def case(s, g, k, lanes, proof): cases[s] = 'means_of (f := %s) (k := %d) (l := %s) h (by kernel_decide) fun x => %s' % (g, k, lanes, proof)
    for s, m in (('P', par + '.p'), ('N', par + '.n')):
        case('check' + s, 'checkRef (wordsOf %s)' % m, 1, number('check', ['.data 0 [0]', nine(1), '.const ' + m], 1), 'checkRef_lane %s x' % K)
        case('reduce' + s, 'reduceRef (wordsOf %s)' % m, 9, number('reduce', ['.const ' + m, nine(0)], 9), 'reduceRef_lane %s x' % K)
    case('wmul', 'thenFn 18 4 3 1', 9, number('mul', ['.const %s.n' % par, nine(0), nine(9)], 9),
         'wmul_then (C := %s) (w := %d) (c := 2 ^ %d) (mont.refines G) %s rfl rfl (h 4 _ (by kernel_decide)) (h 3 _ (by kernel_decide)) (by rw [Int.cast_pow, Nat.cast_pow]; rfl) ne %s %s %s %s x' % (C, W, 64 * W, two('mont'), K, K, K, K))
    case('get', 'thenFn %s.sum.nIn 6 2 3' % f, 9, number('id', [".elem 1 (List.range' 0 %d)" % L], 9),
         'raise rfl (get_then (C := %s) (h 6 _ (by kernel_decide)) (h 2 _ (by kernel_decide)) rfl %s x fun _ r => sum_limbs (cls := %s) %s rfl %s %s r)' % (C, K, cls, one('sum'), K, K))
    case('add', f + '.add', 9, number('add', [nine(0), nine(9)], 9), 'add_lane (add.refines G) rfl %s rfl rfl rfl %s %s' % (two('add'), K, K))
    case('status', f + '.status', 1, number('status', ['.data 0 [0]'], 1), 'status_lane rfl (by kernel_rfl) (by kernel_rfl)')
    case('set', f + '.set', L, '[{ name := "set", ins := [%s], outs := [.elem 0 (List.range %d) (.cast 0)] }]' % (nine(0), L), 'raise rfl (set_short (C := %s) (cls := %s) (w := %d) %s %s %s %s)' % (C, cls, W, one('set'), K, K, K))
    for s, ins, o, a, b in l:
        v, lane = ['a%d' % i for i in range(len(ins))], 'onElems %d %s %d (%s)' % (L, ins, o, expr(ins, o, a, b, more))
        case(s, '%s.%s' % (f, s), L, '%s :: %s.map (%s).zeroed' % (lane, [i for i, k in enumerate(ins) if k < 200], lane),
             'with_zeros (C := %s) long rfl (on_spans (%s.refines G) %s %s (fun | [%s], _ => by obtain ⟨_, e, h⟩ := %s.steps %s; exact h.trans (by simp only [e, Expr.value, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring_nf)) none)' % (
                 C, s, K, K, ', '.join(v), s, ' '.join(x + '.1' for x in v)))
    for k, n, w in links['links']:
        s, v = 'link%d' % k, ['a%d' % i for i in range(n)]
        case(s, '%s.%s' % (f, s), w, '[(Ifma.links%s.getD %d ⟨[], (0, 0), .num 0⟩).lane]' % (c, k), 'on_groups (gs := ((Ifma.links%s.getD %d ⟨[], (0, 0), .num 0⟩).groups)) (%s.refines G) %s %s (fun | [%s], _ => by obtain ⟨_, e, h⟩ := %s.steps %s; exact h.trans (by simp only [e, Ifma.links%s, Expr.value, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring_nf)) none' % (
            c, k, s, K, K, ', '.join(v), s, ' '.join(x + '.1' for x in v), c))
    names = re.findall(r'^(?:fn|extern) \d+ (\w+)', open('%s/%s.fn' % (here, f)).read(), re.M)
    R = '((2 ^ %d : ℕ) : %s.S)' % (64 * W, C)
    means = lambda i: 'Means (p := %s.p) %s (ideal %s %s) (G.fn %s) ((field "%s").width %s) ((field "%s").baseLanes %s.p %s.n %s %s)' % (C, X, C, R, i, f, i, f, C, C, f, i)
    given = '(ne : %s ≠ 0) (G : Calls) (h : Gives G ((field "%s").fns %s.p %s.n %s))' % (R, f, C, C, f)
    open('%s/%sMeans.lean' % (here, cap), 'w').write('''-- Generated by ifma.py. Do not edit.
import NistP.Small.X86.Ifma
import NistP.Kernel.All
import NistP.Small.X86.%(cap)sArith
namespace NistP.Small.X86.%(cap)sArith
open Isa
set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option linter.unusedVariables false
variable [Routines]

theorem long (c : ℕ) : (Ifma.most %(L)d c).length = %(L)d := by simp [Ifma.most]
theorem none (j : ℕ) : ((ideal %(C)s %(R)s).fn "" []).getD j [] = [] := by simp [ideal, gives]

%(each)s
theorem means %(given)s (i : ℕ) : %(all)s := by
  have nothing {i} (e : (field "%(f)s").baseLanes %(par)s.p %(par)s.n %(f)s i = []) : %(all)s := fun _ L hL => nomatch (show L ∈ [] from e ▸ hL)
  by_cases hi : i < %(k)d
  case neg => exact nothing (if_neg (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ((show %(f)s.length = %(k)d from rfl) ▸ Nat.le_of_not_lt hi)]; simp; omega))
  interval_cases i
%(uses)s

/-- STATUS: the judges of %(f)s are sound. -/
theorem sound (ne : %(R)s ≠ 0) : Sound %(C)s %(R)s %(X)s (field "%(f)s") %(f)s := sound_ifma rfl rfl (by decide +kernel) (by decide +kernel) rfl long (means ne)

end NistP.Small.X86.%(cap)sArith
''' % dict(locals(), k=len(names), all=means('i'), each=''.join('theorem means_%s %s : %s :=\n  %s\n' % (s, given, means(i), cases[s]) for i, s in enumerate(names) if s in cases),
           uses='\n'.join('  · exact ' + ('means_%s ne G h' % s if s in cases else 'nothing (by kernel_decide)') for s in names)))

more = lambda by: lambda m: m[0].replace(m[1], str(int(m[1]) + by), 1)
seeded = {      # for a value of PACE: unit, which instruction of this form after its label, the change
    1: [('set', 3, r'vpsrlq \$(\d+)', more(1)), ('get', 2, r'vpaddq', 'vpsubq'), ('sum4_block', 1, r'vpsubq', 'vpaddq'), ('sum4_block', 2, r'vpsrlq \$(\d+)', 'vpsrlq $46'),
        ('move4_block', 2, r'vmovdqu (\d+)\(', more(8)), ('move4_line', 1, r'%ymm1,', '%ymm2,'), ('scan4_group', 0, r'vpcmpuq \$1', 'vpcmpuq $2'), ('scan4_group', 1, r'vpsubq', 'vpaddq'),
        ('product4', 40, r'vpmadd52luq', 'vpmadd52huq'), ('product4', 2, r'vpsllq \$(\d)', 'vpsllq $3'), ('mul4_both', 0, r'\+(\d+)\(%rip\), %rax', more(32)),
        ('twice', 0, r'movl \$3,', 'movl $1,'), ('twice', 0, r'vpaddq', 'vpsubq'), ('twice_loop', 3, r'vpsubq', 'vpaddq'), ('twice_loop', 20, r'vpsubq', 'vpaddq'),
        ('step_narrow', 0, r'leaq -8', 'leaq 0'), ('step_loop', 0, r'vpsllvq', 'vpsrlvq'), ('step_loop', 2, r'vpermq \$(\d+)', 'vpermq $0'), ('step_loop', 12, r'vpsubq', 'vpaddq'), ('step_loop', 30, r'vpsubq', 'vpaddq'),
        ('step_loop', 9, r'vpermt2q', 'vpermi2q'), ('step_loop', 0, r'\+(\d+)\(%rip\), %rax', more(32)), ('step_loop', 60, r'vpaddq', 'vpsubq'), ('step_loop', 0, r'subq \$8, %r13', 'subq $16, %r13'),
        ('chord4_dx_both', 3, r'vpaddq', 'vpsubq'), ('chord4_dx_both', 9, r'vpsubq', 'vpaddq'), ('chord4_r13_both', 2, r'vmovdqu\w* (\d+)\(', more(8)), ('chord4_r13_both', 12, r'vpsubq', 'vpaddq')],
    2: [('product8', 40, r'vpmadd52luq', 'vpmadd52huq'), ('mul8_first', 1, r'\(%rdx\)', '(%rsi)'), ('sum8_block', 1, r'vpsubq', 'vpaddq'), ('move8_both', 1, r'(\d+)\(%rdi\)', more(8)), ('scan8_group', 1, r'vpsubq', 'vpaddq'),
        ('chord8_dx_both', 3, r'vpaddq', 'vpsubq'), ('chord8_r13_both', 12, r'vpsubq', 'vpaddq'), ('step8', 3, r'(\d+)\(%r9\)', more(8)), ('step8_loop', 150, r'vpmadd52luq', 'vpmadd52huq'), ('step8_loop', 7, r'vpsubq', 'vpaddq'),
        ('step8_loop', 20, r'vpsr[al]q \$(\d+)', more(1)), ('step8_loop', 5, r'vpunpcklqdq %zmm(\d+)', more(1)), ('twice8_loop', 60, r'vpmadd52huq', 'vpmadd52luq'), ('twice8_loop', 3, r'vpsubq', 'vpaddq'), ('twice8_loop', 9, r'vpsr[al]q \$(\d+)', more(-1))]}
narrow = [('set', 3, r'vpsrlq \$(\d+)', more(1)), ('get', 2, r'vpaddq', 'vpsubq'), ('product2', 40, r'vpmadd52luq', 'vpmadd52huq'), ('square2', 20, r'vpmadd52huq', 'vpmadd52luq'), ('mul_first', 1, r'\(%rdx\)', '(%rsi)'),
    ('sum_block', 1, r'vpsubq', 'vpaddq'), ('move_block', 2, r'vmovdqu\w* (\d+)\(', more(8)), ('scan_group', 1, r'vpsubq', 'vpaddq'), ('twice_loop', 3, r'vpsubq', 'vpaddq'), ('step_loop', 12, r'vpsubq', 'vpaddq'),
    ('step_loop', 30, r'vpaddq', 'vpsubq'), ('chord_dx_both', 3, r'vpaddq', 'vpsubq'), ('chord_r13_both', 12, r'vpsubq', 'vpaddq')]

def refused(job):
    """the changed code is refused by the run, or the functions cut out of it have no certificates"""
    f, pace, (unit, k, old, new) = job
    text = open(here + '/machine.S').read()
    at = text.index('Lu_%s%s:' % (f, unit))
    m = list(re.compile(old).finditer(text, at, at + 200000))[k]
    with tempfile.TemporaryDirectory() as t:
        open(t + '/m.S', 'w').write(text[:m.start()] + re.sub(old, new, m[0]) + text[m.end():])
        open('%s/%s.fn.links' % (t, f), 'w').write(''.join(re.findall(r'(?ms)^fn link\d+ .*?^end\n', re.sub(r'(?m)^fn \d+ ', 'fn ', open('%s/%s.fn' % (here, f)).read()))))
        run = subprocess.run(['smallx', t + '/m.S', f, '%s/../Dump/%s.txt' % (here, f), '%s/%s.fn' % (t, f), '1', '0', '2', '10', '101'], capture_output=True, text=True, env=dict(os.environ, PACE=str(pace))).stdout
        if re.search('fails|: step |judged false|refused', run): return 'run'
        absent = re.findall(r'(?m)^extern \d+ (\w+)', open('%s/%s.fn' % (t, f)).read()) + ['link']      # not met at this value, or not cut anew
        open(t + '/x.stages', 'w').write(re.sub(r'(?ms)^stage \w+ (%s)\d*\n.*?^end\n' % '|'.join(absent), '', open('%s/%sArith.stages' % (here, f)).read()))
        proved = subprocess.run([sys.executable, here + '/../../../tools-machine/stage.py', 'check', t + '/x.stages', '-o', t], capture_output=True, text=True)
        return 'certificate' if proved.returncode else None

if sys.argv[1:] == ['faults']:
    same = ('set', 0, 'ret', 'ret')
    jobs = [(f, v, x) for f in outer for v in seeded for x in [same] + seeded[v]] + [(f.replace('a', 'a128'), 0, x) for f in outer for x in [same] + narrow]
    done = list(zip(jobs, concurrent.futures.ThreadPoolExecutor(int(os.environ.get('J', 16))).map(refused, jobs)))
    for (f, v, x), r in done: print(f, v, x[0], x[1], x[2], r or ('unchanged, passes' if x == same else 'NOT REFUSED'))
    sys.exit(any(bool(r) == (x == same) for (f, v, x), r in done))
elif sys.argv[1:] == ['spans']: spans()
else:
    for f in head: write(f)
