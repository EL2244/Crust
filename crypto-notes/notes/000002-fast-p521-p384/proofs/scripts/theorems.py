#!/usr/bin/env python3
"""Writes THEOREMS.md, with the counts, and the pages theorems/*.md: every theorem marked STATUS:, its statement in words, and the axioms it rests on.

Run after tools-machine/audit.py and the reports of NistP/Small/check.sh and NistP/GoSmall/check.sh (basis.py), which give the axioms. A module that does not build is listed as such.
statements.txt has a hash of each statement with its words and all definitions under it (64 bits: it shows changes, not forgeries); a difference is an error, and --new writes the file.
"""
import functools, glob, hashlib, os, re, subprocess, sys
from collections import defaultdict

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
lake = os.environ.get('LAKE', 'lake')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
NATIVE = re.compile(r'.+\._native\.(native_decide|bv_decide)\.ax_[0-9_]+✝?')
decl = re.compile(r'/--\s*STATUS:\s*(.*?)-/\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
                  r'(?:theorem|lemma|def|instance|abbrev)\s+([^\s:({\[]+)', re.S)

def strip_comments(t):
    t = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), t, flags=re.S)
    return re.sub(r'--.*', '', t)

def namespace_at(text, pos):
    stack = []
    for m in re.finditer(r'^(namespace|section|end|mutual)\b[ \t]*([^\s]*)', strip_keep(text[:pos]), re.M):
        kind, name = m.groups()
        if kind == 'namespace': stack.append(('n', name))
        elif kind in ('section', 'mutual'): stack.append(('s', name))
        elif stack: stack.pop()
    return '.'.join(n for k, n in stack if k == 'n')

def strip_keep(t):
    return re.sub(r'^(noncomputable|public) section', 'section', strip_comments(t), flags=re.M)

mods, items, sorries, lines = [], defaultdict(list), {}, {}
for d, _, fs in sorted(os.walk('NistP')):
    for f in sorted(fs):
        if not f.endswith('.lean') or '/test/' in d + '/': continue
        path = os.path.join(d, f); mod = path[:-5].replace('/', '.')
        text = open(path).read()
        mods.append(mod); lines[mod] = text.count('\n')
        sorries[mod] = len(re.findall(r'\bsorry\b|\badmit\s*(?:$|[;)|<,⟩\]])', strip_comments(text), re.M))      # admit as a tactic
        for m in decl.finditer(text):
            ns, name = namespace_at(text, m.start()), m.group(2)
            full = name[7:] if name.startswith('_root_.') else (ns + '.' if ns else '') + name
            items[mod].append((full, ' '.join(m.group(1).split())))

# a module counts as built if lake finds it up to date, and all that it imports as well
sys.path.insert(0, 'tools-machine'); import modules, stages; away = stages.away()
r = subprocess.run([lake, 'build', '--no-build'] + [m for m in mods if away and m not in away], capture_output=True, text=True)
stale = set(re.findall(r'^- (NistP\.\S+)$', r.stdout + r.stderr, re.M))
if r.returncode and not stale: sys.exit('lake failed:\n' + r.stdout + r.stderr)

# what the sources cannot show: Lean's own warnings, kept with the build; and declared axioms
for m in re.finditer(r'warning: (NistP/\S+?)\.lean:\d+:\d+: declaration uses .sorry', r.stdout + r.stderr):
    mod = m.group(1).replace('/', '.')
    if mod in sorries: sorries[mod] = max(sorries[mod], 1)
declared = [m for m in mods if re.search(r'^\s*(private\s+)?axiom\s', strip_comments(open(m.replace('.', '/') + '.lean').read()), re.M)]
if declared: sys.exit('axioms are declared in ' + ', '.join(declared))

sys.setrecursionlimit(100000)

@functools.cache
def built(mod):
    path = mod.replace('.', '/')
    if mod in away: return True
    if mod in stale or not os.path.exists(f'.lake/build/lib/lean/{path}.olean'): return False
    imports = re.findall(r'^(?:public\s+)?import\s+(NistP\.\S+)', open(path + '.lean').read(), re.M)
    return all(built(i) for i in imports)

ok = [m for m in mods if built(m)]
axioms, meaning = {}, {}
for n, h, l in re.findall(r'^STATUS (\S+) (\d+) \[(.*)\]$', open('.lake/audit.out').read(), re.M):      # as tools-machine/Audit.lean found them
    axioms[n], meaning[n] = set(filter(None, l.split(', '))), h
told = {n: s for l in items.values() for n, s in l}
for d in 'Small', 'GoSmall':      # as scripts/basis.py found them; the words enter the hash here
    for n, h, l in re.findall(r'^STATUS (\S+) (\d+) \[(.*)\]$', open(f'.lake/status.{d}.txt').read(), re.M):
        axioms[n], meaning[n] = set(filter(None, l.split(', '))), str(int(hashlib.sha256((h + told.get(n, '')).encode()).hexdigest()[:16], 16))

def word(n):
    if n not in axioms: return 'NOT CHECKED'
    extra = axioms[n] - STD
    w = []
    if 'sorryAx' in extra: w.append('**sorry**'); extra.discard('sorryAx')
    nat = {a for a in extra if NATIVE.fullmatch(a)}
    if nat: w.append('compiler')
    w += sorted(extra - nat)
    return ', '.join(w) or 'standard'

PAGE = 150000      # bytes: a directory with more is cut between modules, so that every page renders
cell = lambda s: s.replace('|', '\\|')
place = lambda n, f: f'`{n}` ({f})' if modules.packed(f) else f'[`{n}`](../{f})'      # no link to what lies in an archive
pages = defaultdict(list)      # for each directory its pages: lists of (heading, rows of a module, their axioms)
for m in mods:
    if not items[m]: continue
    part = ('.'.join(m.split('.')[1:-1]), ''.join(
        f'| {place(n.removeprefix("NistP."), m.replace(".", "/") + ".lean")} | {cell(s)} | {word(n)} |\n' for n, s in items[m]), [word(n) for n, _ in items[m]])
    ps = pages[m.split('.')[1]]
    if not ps or sum(len(x[1].encode()) for x in ps[-1] + [part]) > PAGE: ps.append([])
    ps[-1].append(part)
os.makedirs('theorems', exist_ok=True)
for f in glob.glob('theorems/*.md'): os.remove(f)
AXIOMS = ('Axioms: *standard* means at most `propext`, `Classical.choice` and `Quot.sound`; *compiler* means that '
          'compiled code was trusted to evaluate a check (`native_decide`, `bv_decide`).')
index = ''
for area, ps in pages.items():
    for k, page in enumerate(ps, 1):
        name = area + f'-{k}' * (len(ps) > 1)
        span = area if len(ps) == 1 else page[0][0] + f' to {page[-1][0]}' * (page[0][0] != page[-1][0])
        ws = [w for x in page for w in x[2]]
        index += f'| [{span}](theorems/{name}.md) | {len(ws)} | {ws.count("standard")} | {ws.count("compiler")} |\n'
        with open(f'theorems/{name}.md', 'w') as o:
            o.write(f'# Theorems: {span}\n\nGenerated by `scripts/theorems.py`; do not edit. [All pages](../THEOREMS.md).' + ' [Terms and names](../NistP/Small/README.md#terms-and-names).' * (area == 'Small') + f'\n\n{AXIOMS}\n')
            last = None
            for g, rows, _ in page:
                if g != last: o.write(f'\n## {g}\n\n| theorem | statement | axioms |\n|---|---|---|\n'); last = g
                o.write(rows)

total = sum(len(v) for v in items.values())
words = [word(n) for m in mods for n, _ in items[m]]
with open('THEOREMS.md', 'w') as o:
    o.write(f'# Theorems and their axioms\n\nGenerated by `scripts/theorems.py`; do not edit.\n\n{AXIOMS}\n\n')
    o.write(f'{len(mods)} modules ({len(mods) - len(ok)} not built), {sum(lines.values())} lines, '
            f'{sum(sorries.values())} uses of `sorry`. {total} headline theorems: '
            f'{words.count("standard")} on the standard axioms, '
            f'{sum("compiler" in w and "sorry" not in w for w in words)} trusting the compiler, '
            f'{sum("sorry" in w for w in words)} with `sorry`, {words.count("NOT CHECKED")} not checked.\n')
    o.write('\nThe theorems with their statements, by directory of `NistP` ([what is where](README.md)):\n\n'
            '| page | theorems | standard | compiler |\n|---|---|---|---|\n' + index)
    bad = [m for m in mods if sorries[m] or m not in ok]
    if bad:
        o.write('\n## Unfinished modules\n\n' + ''.join(
            f'- `{m}`: {sorries[m]} sorry' + ('' if m in ok else ', not built') + '\n' for m in bad))
print(open('THEOREMS.md').read().split('\n\n')[3])
now = ''.join(f'{meaning.get(n, "?")} {n}\n' for m in mods for n, _ in items[m])
if '--new' in sys.argv and '? ' not in now: open('statements.txt', 'w').write(now)
other = sorted({l.split()[1] for l in set(now.splitlines()) ^ set(open('statements.txt').read().splitlines())})
if set(words) - {'standard', 'compiler'}: sys.exit('other axioms, or theorems that were not checked')
if other: sys.exit(f'{len(other)} statements are not those of statements.txt: ' + ' '.join(other[:20]))
