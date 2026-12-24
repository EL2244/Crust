#!/usr/bin/env python3
"""intree.py [--check] [MODULE..]: rewrites the modules below these (or below those of routines.txt), so that the kernel checks their certificates (NistP/Kernel/Cert.lean).
Run after the generators.  A module M with evaluations becomes MData (definitions), MPlan, Mx0.. (the parts; shares.txt) and M (theorems).
--check writes nothing, and fails if a file would change or compiled evaluation is left below these modules."""
import glob, hashlib, os, re, sys
os.chdir(os.path.join(os.path.dirname(os.path.realpath(__file__)), '..'))
path = lambda m: m.replace('.', '/') + '.lean'
rows = lambda f: [p for l in open('tools-kernel/' + f) for p in [l.split('#')[0].split()] if p]
MARK, CERT = '-- Split by tools-kernel/intree.py.\n', 'NistP.Kernel.Cert'
order, text = [], {}
def visit(m):
    if m in text or not os.path.exists(path(m)): return
    text[m] = open(path(m)).read()
    for i in re.findall(r'^import (NistP\S*)', text[m], re.M): visit(i)
    order.append(m)
check, changed = '--check' in sys.argv, []
for m in [a for a in sys.argv[1:] if a[0] != '-'] or [p[0] for p in rows('routines.txt')]: visit(m)
def write(x, t):
    if os.path.exists(path(x)) and open(path(x)).read() == t: return
    changed.append(x)
    if not check: open(path(x), 'w').write(t)
shares = {p[0]: int(p[1]) for p in rows('shares.txt')}
whole = {p[0]: 'set_option kernel.whole %s000000\n' % p[2] for p in rows('shares.txt') if p[2:]}
values = [re.compile(re.escape(p[0]).replace(r'\*', '.*') + '$') for p in rows('data.txt')]
HOIST = r'\benterCert \S+ \w+|\breadSites \(include_str "[^"]*"\)'      # closed calls of searches inside theorems
BOTH = r'(abi_extract64|sym_link|sym_reorder|flat_fn|narrow_fn|plain_fn) '      # commands that define and prove
SCOPE = r'(namespace|open(?!.* in$)|section|noncomputable section|end|variable|set_option(?!.* in$)|universe)\b'
def commands(body):
    out, open_ = [], False
    for l in body.splitlines(True):
        start = l[0] not in ' \n|' and not open_ and not l.startswith(('deriving', 'termination_by', 'decreasing_by', 'where'))
        if start and not (out and prefix(out[-1])): out.append('')
        if not out: out.append('')
        out[-1] += l
        if '/-' in l or open_: open_ = out[-1].count('/-') > out[-1].count('-/')
    return out
def bare(c): return re.sub(r'--.*', '', re.sub(r'/-.*?-/', '', c, flags=re.S)).strip()
def prefix(c):      # comments, attributes and '.. in' belong to the next command
    return not c.lstrip().startswith('/-!') and (not bare(c) or re.fullmatch(r'(@\[.*\]|.* in)', bare(c).split('\n')[-1]) is not None)
def part(m, a, b):      # the name of a part, if it is free
    return m + (b if os.path.exists(path(m + a)) and not open(path(m + a)).read().startswith(MARK) else a)
D, P = lambda m: part(m, 'Data', 'Early'), lambda m: part(m, 'Plan', 'Ahead')
def parts(m, head, imports, rest, below, n):      # Lake does not see that a plan reads the theorems: their digest stands in its text
    put = lambda x, i, body: write(x, MARK + head + ''.join('import %s\n' % y for y in i) + body)
    said[m] = rest
    digest = hashlib.sha256(''.join(said[x] for x in below + [m]).encode()).hexdigest()[:16]
    if n: put(P(m), [D(m)], '-- Theorems read: %s\n' % digest + whole.get(m, '') + 'ahead %s after %s\n' % (m, ' '.join(below)))
    for i in range(n): put('%sx%d' % (m, i), [P(m)], 'share_ahead %s %d %d\n' % (m, i, n))
    for f in glob.glob(path(m)[:-5] + 'x*.lean'):
        k = re.fullmatch(r'x(\d+)\.lean', f[len(path(m)) - 5:])
        if k and int(k[1]) >= n and open(f).read().startswith(MARK): changed.append(f); check or os.remove(f)
    put(m, imports + [D(m)] + ['%sx%d' % (m, i) for i in range(n)], rest)
    split[m] = below + [m]
said = {}
names, split = {}, {}      # by module, names of theorems and definitions that wait for evaluations; the modules that are split, with those below them
for m in order:
    t = text[m]
    if not re.match(r'NistP\.(Cores|Routines|Entries|Models|Cert|Vartime)\.', m): continue
    if re.match(r'NistP\.Models\.(?!Link)', m) and re.search(r'(\)|Job|\bj)\.accepts |Job\.accepts_sound', t):
        t = re.sub(r'(\)|[a-z]Job|\bj)\.accepts ', r'\1.passes ', t).replace('Job.accepts_sound', 'Job.passes_sound' + ' (sc := fun _ _ => [])' * m.endswith(('MulRules',))).replace('import ', 'import NistP.Models.Link.ReplaySound\nimport ', 1)
    t = t.replace('searchOk', 'foundOk').replace('by simp [smallTab, smallSets]', 'by decide +kernel')
    imports = re.findall(r'^import (\S+)', t, re.M)
    below = []
    for i in imports: below += [x for x in split.get(i, []) if x not in below]
    late, waiting = names[m] = [set().union(*(names[x][k] for x in below)) for k in (0, 1)]
    last = [0] + [x.end() for x in re.finditer(r'^import .*\n', t, re.M)]
    head = ''.join(l for l in t[:last[-1]].splitlines(True) if not l.startswith('import') and l != MARK)
    if MARK in t:      # split before: the plan and the shares are written again
        if D(m) in imports and not re.search(r'^ahead ', t, re.M):
            late |= set(re.findall(r'^theorem (?:\S*\.)?(\w+)', t, re.M)) | {'ok', 'okAs', 'valid', 'valid_use', 'joins', 'sysV', 'layer', 'meets', 'link', 'eq'}
            parts(m, head, [i for i in imports if i != D(m) and not re.fullmatch(re.escape(m) + r'x\d+', i)], t[last[-1]:], below, shares.get(m, 1) * (m + 'x0' in imports))
        continue
    evaluates = re.search(r'(by|<;>|;|^) *(native_decide|cert_decide)|^(abi_extract64|sym_link|sym_reorder|flat_fn|narrow_fn|plain_fn|provides|sym_extract|abi_extract|glue\w*|lanes) ', bare(t), re.M) and not re.search(r'^(elab|macro) .*: command', t, re.M)
    if not evaluates and not below:
        if re.search(r'^(x86|a64)_program ', t, re.M) and 'program_tables' not in t and 'x86_trie' not in t:
            t = re.sub(r'^(x86|a64)_program (\S+) .*\n(  .*\n)*', lambda x: x[0] + 'program_tables %s\n' % x[2], t.replace('import ', 'import Mathlib.Data.Nat.ModEq\nimport Isa.Kernel.Executor\nimport NistP.Kernel.Ours\nimport ', 1), flags=re.M)
        if 'native_decide' in bare(t): t = t.replace('native_decide', 'cert_decide').replace('import ', 'import Isa.Sym.Extract\nimport NistP.Machine.Compiled\nimport ', 1)      # in macros
        text[m] = t; write(m, t)
        continue
    last = last[-1]
    data, rest, space, hoisted = [], [], [], {}
    words = lambda x: x[0] if x[0][0] in '"-/' else '«%s»' % x[0]      # names that are keywords of NistP/Kernel
    body = re.sub(r'"[^"\n]*"|--.*|/-(.|\n)*?-/|(?<![\w«.`])(found|plan|share|written|ahead|valued|defining|proving)(?![\w»%\'])', words, t[last:])
    for c in commands(body.replace('native_decide', 'cert_decide')):
        b = bare(c)
        if re.match(SCOPE, b) or not b:
            data.append(re.sub(r'\(([^()]*)\)', lambda x: '(%s)' % ' '.join(w for w in x[1].split() if w not in late), c) if b.startswith('open') else c); rest.append(c)
            if b.startswith('namespace'): space.append(b.split()[1])
            elif b.startswith('end ') and space and space[-1] == b.split()[1]: space.pop()
        elif re.match(r'(sym_extract|abi_extract|glue\w*|lanes) ', b):
            data.append('set_option extract.phase 1 in\n' + c); rest.append('set_option extract.phase 2 in\n' + c)
            late |= {'ok', 'valid', 'valid_use', 'joins', 'sysV', 'layer', 'meets'}
        elif re.match(BOTH, b):
            k = '%s.k%d' % (m, len(rest)); data.append('defining %s in\n' % k + c); rest.append('proving %s\n\n' % k)
            late |= {'ok', 'okAs', 'valid', 'valid_use', 'joins', 'sysV', 'layer', 'link', 'eq'}
        elif b.startswith('provides ') and not waiting.add(b.split()[1]) or 'cert_decide' in b or (waiting if re.match(r'(@\[.*?\]\s*)?(noncomputable |private )*(def|abbrev|structure|inductive) ', b) else late) & set(re.findall(r'\w+', re.sub(r'^\S+ \S+', '', b))) or b.startswith('#'):
            for h in re.findall(HOIST, b):
                if h not in hoisted: hoisted[h] = 'found%d' % len(hoisted); data.append('valued! %s := %s\n' % (hoisted[h], h))
                c = c.replace(h, hoisted[h])
            rest.append(c)
            n = re.search(r'^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev|instance) (?:\S*\.)?(\w+)', b, re.M)
            if n: late.add(n[1])
            if n and re.match(r'(@\[.*?\]\s*)?(noncomputable |private )*(def|abbrev) ', b): waiting.add(n[1])
        else:
            d = re.match(r'def (\S+)( : [^\n]*?)? :=', b)
            if d:
                full = '.'.join(space + [d[1]])
                c = re.sub(r'^def ', 'valued! ' if any(v.match(full) for v in values) else 'valued ', c, flags=re.M)
            data.append(c)
            p = re.match(r'(x86|a64)_program (\S+)', b)
            if p: data.append('program_tables %s\n' % p[2])
    n = shares.get(m, 1) if evaluates else 0
    write(D(m), MARK + head + ''.join('import %s\n' % (D(i) if i in split else i) for i in imports + [CERT]) + ''.join(data))
    parts(m, head, imports, ''.join(rest), below, n)
    text[m] = ''
    print(m, len(data), len(rest), n)
left = [m for m in order if m != 'NistP.Machine.Compiled' and re.search(r'\b(native_decide|bv_decide)\b', bare(re.sub(r'"[^"\n]*"', '', text[m])))]
if left or check and changed: sys.exit('compiled evaluation in %s; not up to date: %s' % (left, changed * check))
