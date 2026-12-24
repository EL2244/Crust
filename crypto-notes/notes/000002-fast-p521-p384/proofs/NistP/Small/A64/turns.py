#!/usr/bin/env python3
"""turns.py DIR: cuts the straight loops on signed limbs, which smallx64 has written to DIR (TURNS=DIR), at the results of their products and carries (X86/turns.py), and writes
Check/A64Turns.lean, and for each field lF.fn, linkF.stages and LinksF.lean (all to OUT, if set).  Not trusted."""
import collections, importlib.util, itertools, math, os, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('graphs', here + '/../X86/turns.py'); G = importlib.util.module_from_spec(spec); spec.loader.exec_module(G)
pairs = {'twice': 28, 'step384s': 0, 'step521s': 0}      # the register behind which elements lie in pairs, limb beside limb
xloc = lambda r: -1 if r is None else 39 + 8 * r      # A64.xLoc

class Signed(G.Field):
    def __init__(s, name):
        s.name, s.c, s.memo = name, name[:3], {}
        s.p, (s.L, s.bits) = G.P['ifma' + s.c], ((8, 48) if s.c == '384' else (9, 58))
        unit, s.fresh = (5 << 46 if s.c == '384' else 2**57 + 128), 9 if name == '384w' else 8
        at = [2**(s.bits * k) for k in range(s.L)]
        s.cls = {c: [at, [(-unit * k, unit * k)] * s.L, 0] for c, k in ((8, 1), (1, 1), (4, 2), (3, 3))}
        if s.c == '384': s.cls[8][1] = [(-1 << 44, 17 << 44)] * 8
        s.pow = {e: e.bit_length() - 1 for e in at}
    def number(s, w): return G.signed(w)
    def stage(s, name, x, cls):
        rng = lambda c: '(0-%#x)..%#x' % (-s.cls[c][1][0][0], s.cls[c][1][0][1])
        form = lambda l: '(0' + ''.join(' %s %d * v%d' % ('+-'[c < 0], abs(c), j) for j, c in enumerate(l) if c) + ')'
        (k, a, b), lin = x['mul'], x['lin']
        return ['stage %s %s' % (name, name)] + ['  whole', '  mod p' + s.c] + ['  in v%d r%d i%dx%d : %s' % (j, s.bits, s.L * j, s.L, rng(c)) for j, c in enumerate(x['ins'])] + \
            ['  out r r%d i0x%d : %s' % (s.bits, s.L, rng(cls)), '  r = ' + form(lin) + (' %s %d * %s * %s' % ('+-'[k < 0], abs(k), form(a), form(b)) if k else ''), 'end']
    def proved(s, x, cls):
        key = (x['text'], '\n'.join(s.stage('x', x, cls)))
        if key not in s.memo:
            with tempfile.TemporaryDirectory() as t:
                open(t + '/x.fn', 'w').write('fn 0 x ' + key[0]); open(t + '/x.stages', 'w').write('table %s/x.fn\n%s\n' % (t, key[1]))
                r = subprocess.run([sys.executable, here + '/../../../tools-machine/stage.py', 'check', t + '/x.stages', '-o', t], capture_output=True, text=True)
                s.memo[key] = ': PROVED' in r.stdout
                if not s.memo[key] and 'V' in os.environ: open('/tmp/bad.fn', 'w').write('fn 0 x ' + key[0])
                if not s.memo[key]: s.why = r.stdout[-500:] + r.stderr[-300:] + key[1]
        return s.memo[key]

class Piece(G.Piece):
    def part(s, nodes, first=()):
        """the known vectors under the nodes, and the statements between"""
        stop = {a for v in s.known for a in v.nodes}
        cone, args = s.f.cone(nodes, stop), list(first)
        for v in reversed(s.known):
            if v not in args and (cone & stop - {a for u in args for a in u.nodes}) & set(v.nodes): args.append(v)
        return args, [(i, s.f.st[i]) for i in sorted(cone - stop)]
    def made(s, nodes, factors=None):
        F = s.F
        if (v := next((v for v in s.known if set(v.nodes) == set(nodes)), None)): return v
        if 'V' in os.environ and factors: print('  cut', len(nodes), [list(l.values()) for l in factors], [(a, s.f.st[a], [(u, s.f.st[u]) for u in s.f.users[a]][:3]) for a in nodes if len(nodes) != F.L and s.f.st[a][0] != 'add'])
        if len(nodes) != F.L: return None
        args, body = s.part(nodes, dict.fromkeys(v for l in factors or () for v in l))
        a, b = ([l.get(v, 0) for v in args] for l in factors) if factors else (None, None)
        dot = lambda l, t: sum(c * u for c, u in zip(l, t))
        if not (r := F.solve(body, args, nodes, factors and (lambda t: dot(a, t) * dot(b, t)))) or r[3] or sorted(r[0]) != F.cls[8][0]: return None
        nodes = [u for _, u in sorted(zip(r[0], nodes))]
        x = dict(text=F.text(s.f, body, args, nodes), ins=[v.cls for v in args], mul=(r[1], a, b), lin=r[2], args=args)
        ok = list(G.pool.map(lambda c: F.proved(x, c), (8, 1, 4, 3)))
        if not any(ok) and 8 in x['ins']:      # the search does better on ranges around zero
            x['ins'] = [1 if c == 8 else c for c in x['ins']]
            if any(ok := list(G.pool.map(lambda c: F.proved(x, c), (8, 1, 4, 3)))): x['args'] = [s.loose(v) for v in args]
        if not any(ok): return None
        x['vec'] = v = G.Vec(nodes, (8, 1, 4, 3)[ok.index(True)]); s.links.append(x); s.known.append(v)
        return v
    def loose(s, v):
        if v.cls == 8 and v not in s.wide:
            s.wide[v] = G.Vec(v.nodes, 1); s.links.append(dict(text=s.F.text(s.f, [], [v], v.nodes), ins=[8], mul=(0, None, None), lin=[1], args=[v], vec=s.wide[v]))
        return s.wide.get(v, v)
    def form(s, nodes):
        """a factor as a sum of known vectors; one that is carried is made first"""
        args, body = s.part(nodes)
        if any(t[0] not in ('add', 'sub') for _, t in body) and (v := s.made(nodes)): return {v: 1}
        r = s.F.solve(body, args, nodes, None) or sys.exit('no factor')
        return {v: c for v, c in zip(args, r[2]) if c}
    def multiply(s, wanted):
        s.wide = {}
        f, ends, gave = s.f, {a for v in wanted for a in v[0]}, []
        for d, level in itertools.groupby(sorted(s.products, key=lambda g: s.depth[g[0]]), key=lambda g: s.depth[g[0]]):
            jobs = []
            for g in level:
                stop = {a for v in s.known for a in v.nodes}
                kinds = sorted({s.tag(f.st[i][k]) for i in g for k in (1, 2)}, key=sorted)
                sides = [{f.st[i][k] for i in g for k in (1, 2) if s.tag(f.st[i][k]) == t} for t in kinds] if len(kinds) == 2 else [{f.st[i][k] for i in g} for k in (1, 2)]
                both = lambda l: G.cut(f, stop, l, f.cone(l, stop), True)
                a, b, c = both(sides[0]), both(sides[1]), both(sides[0] | sides[1])
                if len(c) <= max(len(a), len(b)): a = b = c
                if 'V' in os.environ: print(d, len(g), len(a), len(b), kinds, flush=True)
                jobs.append((g, set(a + b), [s.form(a), s.form(b)], (a, b)))
            for g, own, factors, cuts in jobs:
                def results(strict, late):
                    pure, near = set(g), set(own)
                    for i in sorted(s.live):
                        if i in f.st and s.depth[i] < d and all(a in near for a in f.args(i)): near.add(i)
                        if i not in pure and s.depth[i] == d and not f.mul(i) and all(a in pure or s.depth[a] < d and (a in near or not strict) for a in f.args(i)): pure.add(i)
                    return G.cut(f, set(g), {i for i in pure if i in ends or any(u in s.live and u not in pure for u in f.users[i])}, pure, late)
                tried = lambda factors: any(s.made(results(*w), factors) for w in ((1, 1), (0, 1), (1, 0)))
                tried(factors) or all(l := list(map(s.made, cuts))) and tried([{v: 1} for v in l]) or sys.exit('no product: ' + getattr(s.F, 'why', ''))
        for nodes, locs in wanted:
            if (v := s.made(nodes)) and v.nodes == nodes: gave.append((v, locs))
            elif 'V' in os.environ: print('left out:', locs[0])
        return gave

def refold(f):
    """bits that a word is put together from are read from the word"""
    for i, t in list(f.st.items()):      # a word of which only pieces are made
        if t[0] == 'cat' and [x[1:] for x in t[1]] == [(24, 8), (0, 16)] and (w := ('cat', [(t[1][0][0], 0, 32), t[1][1]])) not in f.st.values(): f.st[10**6 + i] = w
    words = {i: t[1] for i, t in f.st.items() if t[0] == 'cat' and len(t[1]) > 1 and all(a >= 0 for a, _, _ in t[1]) and sum(x[2] for x in t[1]) < 64}
    within = lambda l, m: all(any(a == b and y <= x and x + n <= y + k for b, y, k in m) for a, x, n in l)
    by = collections.defaultdict(list)
    for i, l in words.items(): by[l[0][0]].append(i); by[l[-1][0]].append(i)
    words = {i: l for i, l in words.items() if not any(j != i and within(l, words[j]) and not (within(words[j], l) and i < j) for j in by[l[0][0]])}
    name = {i: max(a for a, _, _ in l) + (k + 1) / (len(words) + 1) for k, (i, l) in enumerate(sorted(words.items()))}
    inside = collections.defaultdict(list)
    for i, l in words.items():
        for (a, lo, n), at in zip(l, itertools.accumulate([0] + [x[2] for x in l])): inside[a].append((lo, n, i, at))
    def read(l):
        out = []
        for a, lo, n in l:
            w = next(((i, at + lo - b, n) for b, m, i, at in inside.get(a, ()) if b <= lo and lo + n <= b + m), (a, lo, n))
            if out and w[0] == out[-1][0] >= 0 and out[-1][1] + out[-1][2] == w[1]: w = (w[0], out[-1][1], out.pop()[2] + n)
            out.append(w)
        a, lo, n = out[-1]
        if a in words and lo + n == sum(x[2] for x in words[a]): out[-1] = (a, lo, min(64 - lo, n + 64 - sum(x[2] for x in out)))      # zeros above the word
        return out
    new = lambda a: name.get(a, a)
    f.st = {new(i): ('cat', [(new(a), lo, n) for a, lo, n in (t[1] if i in words else read(t[1]))]) if t[0] == 'cat' else (t[0], *map(new, t[1:])) for i, t in f.st.items()}
    for i, t in list(f.st.items()):      # the upper piece of a limb is signed, though not in such a word
        if t[0] == 'cat' and len(t[1]) == 1 and t[1][0][1:] == (24, 40) and t[1][0][0] % 1: f.st[i - 0.001], f.st[i] = ('cat', [(t[1][0][0], 24, 32)]), ('sext:32', i - 0.001, -1, -1)
    f.outs, f.users = {l: new(a) for l, a in f.outs.items()}, collections.defaultdict(list)
    for i in f.st:
        for a in f.args(i): f.users[a].append(i)
    return f

def elements(F, n, locs, plain=False):
    by = collections.defaultdict(list)
    for l in sorted(locs):
        if l[0] == 'mem': two = not plain and l[1] == xloc(pairs.get(n.split('_')[0], pairs.get(n[:5]))); by[l[1], l[2] % 16 * two, 8 << two].append(l)
    for (_, _, step), l in by.items():
        for _, run in itertools.groupby(enumerate(l), key=lambda e: e[1][2] - step * e[0]):
            run = [e[1] for e in run]
            yield from (run[k:k + F.L] for k in range(0, len(run) - F.L + 1, F.L))

def piece(F, d, n, classes):
    f = refold(G.Fn('%s/%s@%s' % (d, n, F.name)))
    wanted = [([f.outs[l] for l in v], v) for v in elements(F, n, [l for l, a in f.outs.items() if a >= 0], '_last' in n)]
    if '_last' not in n:      # what the next turn or the end reads
        live = set(f.at).union(*(G.Fn(d + '/' + x).at for x in os.listdir(d) if x.startswith(n + '_last') and x.endswith('@' + F.name)), ({('mem', xloc(0), 8 * k) for k in range(64)} if n == 'step384' else ()))
        wanted = [w for w in wanted if set(w[1]) & live]
    used = f.cone([a for v in wanted for a in v[0]])
    given = [v for v in elements(F, n, [l for l in f.at if l]) if any(f.at[l] in used for l in v)]
    while True:
        s = Piece(F, f, [G.Vec([f.at[l] for l in v], classes.get(v[0], 1 if v[0][1] == xloc(1) else 8)) for v in given], used)
        gave = s.multiply(wanted)
        new = {l[0]: v.cls for v, l in gave if '_last' not in n and [8, 1, 4, 3].index(v.cls) > [8, 1, 4, 3].index(classes.get(l[0], 8))}
        if not any(v[0] in new for v in given): classes.update(new); break
        classes.update(new)
    print(n, F.name, len(s.links), 'links; gives', [v.cls for v, _ in gave], flush=True)
    return s, given, gave

def expr(x):
    def form(l):
        e = '(.num 0)'
        for j, c in enumerate(l):
            for _ in range(abs(c)): e = '(.var %d)' % j if e == '(.num 0)' and c > 0 else '(.%s %s (.var %d))' % ('add' if c > 0 else 'sub', e, j)
        return e
    (k, a, b), e = x['mul'], form(x['lin'])
    def factor(l): g = math.gcd(*l); return g, form([c // g for c in l])      # a common factor stands outside
    if not k: g, e = factor(x['lin']); return e if g == 1 else '(.mul (.num %d) %s)' % (g, e)
    (g, a), (h, b) = factor(a), factor(b)
    t = '(.mul %s %s)' % (a, b) if abs(k) * g * h == 1 else '(.mul (.num %d) (.mul %s %s))' % (abs(k) * g * h, a, b)
    return t if e == '(.num 0)' and k > 0 else '(.%s %s %s)' % ('add' if k > 0 else 'sub', e, t)

def main(d, out):
    here = out or globals()['here']
    links, turns, files = {}, [], sorted(os.listdir(d))
    for name in ('384', '384s', '384w', '521s'):
        F, l, index, classes = Signed(name), [], {}, {}
        cls = lambda c: F.fresh if c == 8 else c
        for n in (x.split('@')[0] for x in files if x.endswith('@' + name)):
            if '_last' not in n: classes = {('mem', xloc(0), {'step384': 448, 'step384s': 1416}.get(n)): 1}      # b begins as an entry of a table
            s, given, gave = piece(F, d, n, classes)
            far = [l[2] for u in given for l in u if l[1] == xloc(1) and l[2] >= 8 * F.L]      # the columns n lie at a distance that the frame holds: it stands as 2^40
            given = [[(k, r, a + (2**40 - min(far, default=0)) * (r == xloc(1) and a in far)) for k, r, a in u] for u in given]
            num, parts = {v: list(range(F.L * k, F.L * k + F.L)) for k, v in enumerate(s.known[:len(given)])}, []
            for k, x in enumerate(s.links):
                key = (x['text'], tuple(x['ins']))
                if key not in index: index[key] = len(l); l.append(x)
                parts.append('(%d, %s, %d)' % (index[key], sum((num[v] for v in x['args']), []), F.L)); num[x['vec']] = list(range(2**20 + F.L * k, 2**20 + F.L * k + F.L))
            turns.append('  { name := "%s@%s"\n    ins := [%s]\n    parts := [%s]\n    outs := [%s] }' % (n, name, ',\n      '.join('(%d, [%s])' % (cls(v.cls), ', '.join(map(G.watch, u))) for v, u in zip(s.known, given)),
                ',\n      '.join(parts), ',\n      '.join('(%d, %s, [%s])' % (cls(v.cls), num[v], ', '.join(map(G.watch, u))) for v, u in gave)))
        links[name] = ',\n    '.join('⟨%s, (%d, %d), %s⟩' % ([(cls(c), F.L) for c in x['ins']], cls(x['vec'].cls), F.L, expr(x)) for x in l)
        open('%s/l%s.fn' % (here, name), 'w').write(''.join('fn %d link%d %s' % (k, k, x['text']) for k, x in enumerate(l)))
        open('%s/link%s.stages' % (here, name), 'w').write('\n'.join(['# Generated by turns.py. Do not edit.', 'kernel', 'table l%s.fn' % name, 'code NistP.Small.A64.CodeL%s NistP.Small.A64.l%s' % (name, name),
            'namespace NistP.Small.A64.Link' + name] + [y for k, x in enumerate(l) for y in F.stage('link%d' % k, x, x['vec'].cls)]) + '\n')
        X, c = {'384': 'neon', '384w': 'words'}.get(name, 'sve') + F.c, F.c
        def case(k, x):
            v = ['a%d' % j for j in range(len(x['ins']))]
            return ("  · exact means_of (h _ l%s.link%d rfl) fun _ => %sSigned.lane (S := signed%s) (k := %d) (cs := %s) (ds := [%d]) (es := [%s]) (sides' (link%d.refines F) (by decide +kernel)) (by decide +kernel)\n"
                "      fun | [%s], _, _ => by obtain ⟨_, e, h⟩ := link%d.steps %s; exact h.trans (by simp only [e, List.map, Expr.value, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, Nat.cast_ofNat]; ring_nf)\n") % (
                name, k, 'in_limbs (l := (List.range %d).map signed384.place) (pos := signed384.place 0) (e := %s) <| ' % (len(v), expr(x)) * (name == '384w'), c, F.L, x['ins'], x['vec'].cls, expr(x), k, ', '.join(v), k, ' '.join(a + '.1' for a in v))
        open('%s/Links%s.lean' % (here, name), 'w').write(f'''-- Generated by turns.py. Do not edit.
import NistP.Small.A64.Link{name}
import NistP.Small.A64.Chained
import NistP.Small.A64.Setup{'384w' if name == '384w' else c}
namespace NistP.Small.A64
open Isa NistP.Arith NistP.SmallBase.Trace Link{name}
set_option maxRecDepth 100000

/-- STATUS: the parts of the loops of fastp_run_{X} mean their lanes. -/
theorem links{name} {{F : Calls}} {{D}} (h : Gives F setup{name}.table) (k : ℕ) : Means {X} D (F.fn (baseOf "link0" + k)) (setup{name}.width (baseOf "link0" + k)) (setup{name}.base (baseOf "link0" + k)) := by
  by_cases lt : k < {len(l)}
  case neg => exact no_link (n := {len(l)}) (by omega) (by decide +kernel) (by decide +kernel)
  interval_cases k
''' + ''.join(case(k, x) for k, x in enumerate(l)) + '\nend NistP.Small.A64\n')
        open('%s/CodeL%s.lean' % (here, name), 'w').write('-- Generated by turns.py. Do not edit.\nimport Isa.Word.Text\nnamespace NistP.Small.A64\nfn_table l%s from "l%s.fn"\nend NistP.Small.A64\n' % (name, name))
    open(here + '/../Check' * (not out) + '/A64Turns.lean', 'w').write('-- Written by A64/turns.py. Do not edit.\nimport NistP.Small.Check.Turn\nnamespace NistP.Small.A64\nopen X86.Ifma\n\ndef links : String → List Link\n' +
        ''.join('  | "%s" => [%s]\n' % x for x in links.items()) + '  | _ => []\n\ndef turns : List Turn := [\n%s]\n\nend NistP.Small.A64\n' % ',\n'.join(turns))

if __name__ == '__main__': main(sys.argv[1], os.environ.get('OUT'))
