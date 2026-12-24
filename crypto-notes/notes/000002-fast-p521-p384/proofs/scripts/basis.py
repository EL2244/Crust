#!/usr/bin/env python3
"""basis.py DIR [--new] (in the Lean package, after a build): what the theorems marked STATUS below NistP/DIR rest on.  Fails if
  a theorem rests on an axiom but propext, Classical.choice and Quot.sound, a module has sorry or an axiom of its own,
    or a module below NistP/DIR is imported that is not scanned (controls, tests);
  a statement reaches a constant of ours (NistP, Fastp.FunsExternal, notes 000014 and 000015) that is unsafe, implemented_by or extern, or an opaque (partial) constant that basis.txt does not explain;
  a statement or proof reaches a recursion or loop on a number that basis.txt does not explain, or a statement reaches fuel without a theorem on it;
  the statements, with all definitions under them, are not those of statements.txt, with statements-2.txt and so on if it is long (--new writes them).
.lake/writes.txt names the modules whose written values (Kernel/Written) have to be computed again, with Again.lean.txt.
scripts/basis.txt and NistP/DIR/basis.txt have lines KIND NAME.. -- WHY, of the kinds program, lemma, library, unknown (opaque, in Fastp.FunsExternal), count, fuel, shown (WHY begins with a theorem) and search;
copies (definitions that a command copies from others); whole (large modules with definitions under statements); made (commands whose values are read from texts, and count as programs);
apart and small (patterns) for a directory that is too large for one process: how statements are grouped, and the modules in which proofs are followed constant by constant;
beside (directories elsewhere whose modules are treated as the large ones of DIR).
In this mode axioms, sorry and recursions are read from every object; for the statements alone, large objects that hold steps of proofs only are replaced by empty ones, and a name that is then missing is refused.
On several disks: PART=i/n with --cone lists the modules that part i needs; PART=i/n writes .lake/basis.i.json from them; JOIN=n takes the n files and needs the small modules only (PART=0/n)."""
import collections, concurrent.futures, functools, glob, hashlib, json, os, re, subprocess, sys
top = 'NistP/' + sys.argv[1]; below = top.replace('/', '.') + '.'
sys.path.insert(0, 'tools-machine'); from fresh import home
other = lambda n: home(n) or n.startswith('Agree.')      # names in the modules of other notes
source = lambda m: home(m) + m.replace('.', '/') + '.lean'
rules = collections.defaultdict(dict)
for f in 'scripts', top:
    own = set()
    for l in open(f + '/basis.txt'):
        names, _, why = l.partition(' -- ')
        for k, *names in [names.split()] * (l[0] != '#'):
            for n in names: n = 'NistP.' * (k not in ('library', 'unknown', 'copies') and n[0] != '_' and not other(n)) + n; rules[k][n] = why.strip(); own.add(n)
controls = [below + 'Controls'] + [m for f in glob.glob(top + '/Controls.lean') for m in re.findall(r'^import (\S+)', open(f).read(), re.M)]      # evaluated by compiled code; nothing rests on them
modules = sorted({f[:-5].replace('/', '.') for f in glob.glob(top + '/**/*.lean', recursive=True) if '/test/' not in f} - set(controls))
for m in modules * bool(rules['made']):      # values that these commands read from texts count as programs
    space = []
    for k, n in re.findall(r'(?m)^(namespace|section|end|%s)\b *(\S*)' % '|'.join(n[6:] for n in rules['made']), open(source(m)).read()):
        if k == 'end': space = space[:-1]
        elif k in ('namespace', 'section'): space.append(n * (k == 'namespace'))
        else: rules['program']['.'.join(filter(None, space + [n]))] = k
text = open('scripts/Basis.lean.txt').read().replace('BELOW', '`' + below[:-1])
for word, names in ('PROGRAMS', rules['program']), ('LEMMAS', rules['lemma']), ('SHOWN', {w.split(':')[0] for w in rules['shown'].values()}):
    text = text.replace('[%s]' % word, '([%s] : List Name)' % ', '.join('`' + n for n in sorted(names)))
written = 'namespace Basis\nopen Lean\n' + re.search(r'(?ms)^def isSource .*?\n\n', text)[0] + 'end Basis\n'
said = collections.defaultdict(list)
def run(*args):
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stdout[-3000:] + r.stderr)
    return take(r.stdout)
def take(out):
    for k, rest in re.findall(r'^([A-Z]+) (.*(?:\n .*)*)', out, re.M): said[k].append(rest)
    return out
sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest() if os.path.exists(f) else None
def digests(m):      # of the source, and of the object if it is here
    f = source(m)[:-len(m) - 5] + '.lake/build/lib/lean/%s.olean' % m.replace('.', '/')
    return [sha(source(m)), open(f + '.hash').read() if os.path.exists(f + '.hash') and os.path.exists(f) else sha(f)]
def lighten(pool, l):      # for the statements, large generated objects that hold steps of proofs only are left out; a name that is then missing is refused
    subprocess.run('rm -rf .lake/light; cp -rs $PWD/.lake/build/lib/lean .lake/light', shell=True, check=True)
    l = [m for m in l if os.path.getsize('.lake/build/lib/lean/%s.olean' % m.replace('.', '/')) > int(os.environ.get('LIGHT', 10 ** 6)) and '/-- STATUS' not in (t := open(source(m)).read()) and t.startswith('-- Generated by') and set(re.findall(r'(?m)^([^-/ \n]\S*) ', t)) <= set('import namespace open set_option end attribute section variable theorem share plan found'.split())]
    l = [m for m, t in zip(l, pool.map(lambda m: uses(m, str), l)) if 'WRITES ' not in t and m not in rules['whole']]
    for m in l: os.remove('.lake/light/%s.olean' % m.replace('.', '/'))
    list(pool.map(lambda i: run('.lake/basis', 'empty', *l[i::100]), range(100)))
    os.environ['LEAN_PATH'] = os.environ['LEAN_PATH'].replace(os.getcwd() + '/.lake/build/lib/lean', os.getcwd() + '/.lake/light')
def uses(m, take=take):      # kept for the next run while the object is the same
    s = os.stat('.lake/build/lib/lean/%s.olean' % m.replace('.', '/')); f = '.lake/uses/%s.%d.%d' % (m, s.st_size, s.st_mtime_ns)
    if not os.path.exists(f): open(f + '.new', 'w').write(subprocess.run(['.lake/basis', 'uses', m], capture_output=True, text=True, check=True).stdout); os.rename(f + '.new', f)
    return take(open(f).read())
def types(i, group):      # for the eye, with the notations of the modules
    names = [l.split()[0] for l in said['HOME'] if l.split()[1] in group]
    open('.lake/types%d.lean' % i, 'w').write('import Lean\n' + ''.join('import %s\n' % m for m in sorted(group)) + written + 'set_option format.width 160\nset_option pp.maxSteps 20000\nopen Lean in\nrun_meta for n in ([%s] : List Name) do\n' % ', '.join('`' + n for n in names) +
        '  let env ← getEnv\n  IO.println s!"TYPE {n} {(toString (← Meta.ppExpr (((← getConstInfo n).type.replace fun | .const c _ => if Basis.isWritten env c then (env.find? (c ++ `source)).bind (·.value?) else none | _ => none).replace fun | .lit (.strVal s) => if s.length > 300 then some (mkStrLit "…") else none | _ => none))).replace "\\n" "\\n  "}"\n')
    return run('lean', '.lake/types%d.lean' % i) if names else ''
groups, small = collections.defaultdict(set), re.compile('|'.join(n[6:] for n in rules['small']))
for m in modules * bool(rules['apart']):
    if '/-- STATUS' in open(source(m)).read(): groups[tuple(re.findall('|'.join(n[6:] for n in rules['apart']), m))].add(m)
ahead = 'AHEAD' in os.environ      # a part before all is built: fills .lake/uses and .lake/says only
part, join, mine = os.environ.get('PART'), int(os.environ.get('JOIN', 0)), modules
if part:      # groups and modules that nothing imports go where most of what they import is
    i, n = map(int, part.split('/')); cones, index, every = {}, {}, set(modules); sys.setrecursionlimit(10 ** 6)
    def cone(m):
        if m not in cones:
            c = 1 << index.setdefault(m, len(index))
            for x in re.findall(r'(?m)^import (\S+)', open(source(m)).read()):
                every.discard(x)
                if os.path.exists(source(x)): c |= cone(x)
            cones[m] = c
        return cones[m]
    union = lambda l: functools.reduce(int.__or__, map(cone, l), 0)
    whole = {k: union(sorted(g)) for k, g in sorted(groups.items())}; union(modules); whole.update({m: cone(m) for m in sorted(every)})
    parts, where, hint = [0] * n, {}, json.load(open(os.environ['WHERE'])) if os.path.exists(os.environ.get('WHERE', '')) else {}      # WHERE keeps the places while the tree changes
    for k in sorted(whole, key=lambda k: (str(k) not in hint, -whole[k].bit_count(), str(k))):
        where[k] = j = hint.get(str(k)) if str(k) in hint else min(range(n), key=lambda j: parts[j].bit_count() + 3 * (whole[k] & ~parts[j]).bit_count()); parts[j] |= whole[k]
    if 'WHERE' in os.environ and not hint: json.dump({str(k): j for k, j in where.items()}, open(os.environ['WHERE'], 'w'))
    needs = [union([m for m in modules if small.fullmatch(m)]) | union([m for m in index if not m.startswith(below)])] + parts      # part 0 is the join's
    if '--cone' in sys.argv: print(*(m for m, x in index.items() if needs[i] >> x & 1), sep='\n'); sys.exit()
    groups = {k: g for k, g in groups.items() if where[k] == i - 1}; before = 0
    for c in parts[:i - 1]: before |= c
    mine = [m for m in modules if (parts[i - 1] & ~before) >> index[m] & 1]
os.environ.update(re.findall(r'^(\w+)=(.*)$', subprocess.run(['lake', 'env', 'env'], capture_output=True, text=True, check=True).stdout, re.M))
if not os.path.exists('.lake/uses/scan') or open('.lake/uses/scan').read() != open('scripts/Basis.lean.txt').read(): subprocess.run('rm -rf .lake/uses; mkdir .lake/uses; cp scripts/Basis.lean.txt .lake/uses/scan', shell=True)
open('.lake/basis.lean', 'w').write(text); run('sh', '-c', 'lean -c .lake/basis.c .lake/basis.lean && leanc -O2 -o .lake/basis .lake/basis.c')
if not rules['apart']: run('.lake/basis', *modules); types(0, set(modules))
else:      # too large for one process: statements by groups, and the axioms of all constants at once
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', max(1, os.cpu_count() // 2)))) as pool:
        if join:
            got = [json.load(open('.lake/basis.%d.json' % (i + 1))) for i in range(join)]
            if sorted(m for g in got for m in g['mine']) != modules or sorted(m for g in got for m in g['groups']) != sorted(m for g in groups.values() for m in g) or {(g['text'], g['read']) for g in got} != {(text, sha(top + '/lowered.txt'))}: sys.exit('the parts are not those of this tree')
            seen = {}
            for m, d in (x for g in got for x in g['digests'].items()):
                if None in d or seen.setdefault(m, d) != d or (e := digests(m))[0] != d[0] or e[1] not in (None, d[1]): sys.exit('the parts had another ' + m)
            for g in got:
                for k, l in g['uses'].items(): said[k] += l
        elif not ahead: list(pool.map(uses, mine))
        used_ = {k: list(l) for k, l in said.items()}
        if not part:
            beside = set()
            near = tuple(n + '.' for n in rules['beside'])
            while more := {m for m in said['MODULE'] if m.startswith(near)} - beside:
                todo = list(more)
                while todo:
                    for x in re.findall(r'(?m)^import (\S+)', open(source(todo.pop())).read()):
                        if x.startswith(near) and x not in beside | more: more.add(x); todo.append(x)
                beside |= more; list(pool.map(uses, more))
            light = {m for m in modules if small.fullmatch(m)} | {m for m in said['MODULE'] if not m.startswith(below)} - beside
            for k in 'USES', 'ASIDE': open('.lake/%s.txt' % k, 'w').write(''.join(n + '\n' for n in sorted(set(said[k]))))
            run('.lake/basis', 'rest', '.lake/USES.txt', '.lake/ASIDE.txt', *sorted(light))
            for k in 'HOME', 'THEOREM', 'STATEMENT', 'SOURCE', 'READS', 'READER', 'UNPLACED': said[k] = []
        else: said.clear()
        if join:
            for g in got:
                for k, l in g['says'].items(): said[k] += l
                for f, t in g['quoted'].items(): open(f, 'w').write(t)
        else:
            lighten(pool, [m for m in modules if (not part or needs[i] >> index[m] & 1) and (not ahead or os.path.exists('.lake/build/lib/lean/%s.olean' % m.replace('.', '/')))])
            lots = [sorted(g)[k:k + 30] for g in groups.values() for k in range(0, len(g), 30)]
            def lot(k, g):      # kept for the next run of a part while all that is imported stays the same
                if not part: return run('.lake/basis', 'says', *g) + types(k, set(g))
                c = union(g); d = [held(m) for m, x in index.items() if c >> x & 1]; f = '.lake/says/' + hashlib.sha256((text + str(g) + str(sorted(map(str, d)))).encode()).hexdigest()
                if os.path.exists(f): take(open(f).read())
                elif not ahead or all(x[1] for x in d): open(f + '.new', 'w').write(run('.lake/basis', 'says', *g) + types(k, set(g))); os.rename(f + '.new', f)
            os.makedirs('.lake/says', exist_ok=True); held = functools.cache(digests); list(pool.map(lot, range(len(lots)), lots))
            if ahead: sys.exit()
        if part: json.dump(dict(mine=mine, read=sha(top + '/lowered.txt'), digests={m: digests(m) for m, x in index.items() if needs[i] >> x & 1}, groups=[m for g in groups.values() for m in g], text=text, uses={k: sorted(set(l)) for k, l in used_.items()}, says=said, quoted={f: open(f).read() for f in glob.glob('.lake/*.quoted')}), open('.lake/basis.%d.json' % i, 'w')); sys.exit()
    under = sorted({l.split()[0] for l in said['RESTS']})
    said['THEOREM'] = sorted(' '.join(l.split() + under) for l in said['THEOREM']); said['TYPE'].sort(); said['MODULE'] = sorted(m for m in set(said['MODULE']) | set(modules) if m.startswith('NistP.') or home(m) or m == 'Fastp.FunsExternal')
    said['PROOF'] += ['counts %s %s' % (n, n) for n in said['COUNTS'] if not re.search(r'\.(krec_|kalt_|match_|_|casesOn|recOn)|\.k$|Small\.(Plot|Llvm)\.', n)]; said['AXIOM'] += ['not found: ' + n for n in set(said['ABSENT']) - set(said['DEFINES'])]
    said['STATEMENT'] = [re.sub(r' \d+ ', ' some ', l, count=1) for l in said['STATEMENT']]
writes = sorted(set(said['WRITES'])); open('.lake/writes.txt', 'w').write(''.join(m + '\n' for m in writes))
three, bad, used = {'propext@Init.Core', 'Classical.choice@Init.Prelude', 'Quot.sound@Init.Prelude'}, [], set()
for k in 'THEOREM', 'SHOWN', 'CSIMP':
    for n, *rest in map(str.split, said[k]):
        if more := set(rest[k == 'THEOREM':]) - three: bad.append('%s rests on %s' % (n, ' '.join(sorted(more)[:3])))
bad += [k.lower() + ' ' + n for k in ('SORRY', 'AXIOM') for n in said[k]]
found = collections.defaultdict(dict)
for place in 'STATEMENT', 'PROOF':
    for kind, n, *via in map(str.split, said[place]):
        if kind == 'axiom': continue      # said above
        n = re.sub(r'(\.wrapped)\._@.*', r'\1', n)
        allowed = {'counts': ['count', 'shown'] + ['fuel'] * (place == 'PROOF'), 'library-opaque': ['library'], 'own-opaque': ['unknown'] * (not n.startswith('NistP.') and not other(n)) + ['search'] * (place == 'PROOF'),
                   'library-extern': None, 'library-implemented_by': None, 'own-implemented_by': None if place == 'PROOF' else []}.get(kind, [])      # None: for the compiler alone
        rule = next((k for k in allowed or [] if n in rules[k]), None)
        if allowed is not None and not rule: bad.append('%s: %s %s %s' % (place.lower(), kind, n, ' '.join(via)))
        found[place, rule or kind][n + (':' + via[0]) * (rule == 'library')] = rules[rule][n] if rule else ''
        used.add(n)
for kind, n, via in map(str.split, said['READER']):      # compiled code that reads texts into the values that statements name
    if kind in ('own-implemented_by', 'own-extern', 'own-unsafe', 'axiom') and n.split('.')[0] not in ('propext', 'Classical', 'Quot'): bad.append('reader: %s %s %s' % (kind, n, via))
    if kind == 'own-opaque': found['READER', 'partial'][n] = ''
bad += ['a statement names a value that is in no source: ' + c for c in said['UNPLACED'] if not c.startswith(tuple(n + '.' for n in rules['copies']))]
bad += ['left out, but under a statement: ' + c for c in said['HOLE']]
bad += ['two statements have the name ' + n for n, k in collections.Counter(l.split()[0] for l in set(said['HOME'])).items() if k > 1]
bad += ['a module that nothing may import: ' + m for m in said['MODULE'] if m in controls or m.startswith(below) and m not in modules]
bad += ['no theorem ' + t for t in said['MISSING'] for n, w in rules['shown'].items() if n in used and w.startswith(t)]
bad += ['basis.txt: nothing reaches ' + n for k in ('library', 'unknown', 'count', 'fuel', 'shown', 'search') for n in rules[k] if n in own - used]

spans = collections.defaultdict(set)
for m, a, b in map(str.split, said['SOURCE']): spans[m].update(range(int(a), int(b) + 1))
reads = collections.defaultdict(set)
for m, a, b in map(str.split, said['READS']): reads[m].update(set(range(int(a), int(b) + 1)) - spans.get(m, set()))
hashes = dict(l.split()[:2] for l in said['THEOREM'])
out = ''.join('theorem %s  [%s]\n  %s\n\n' % (n, hashes[n], 'by hash only' if t.startswith('failed to pretty print') else t[:200] + ' …' * (len(t) > 200) if n in rules['program'] else t) for n, t in (l.split(' ', 1) for l in said['TYPE']))
for m in sorted(spans):
    lines = open(source(m)).read().split('\n')
    out += '-- %s\n%s\n\n' % (m, '\n'.join('\n' * (i - 1 not in spans[m]) + lines[i - 1] for i in sorted(spans[m])))
for m in sorted(m for m in reads if reads[m]):
    lines = open(source(m)).read().split('\n')
    out += '-- read by %s\n%s\n\n' % (m, '\n'.join('\n' * (i - 1 not in reads[m]) + lines[i - 1] for i in sorted(reads[m])))
kept = lambda: sorted(glob.glob(top + '/statements*.txt'), key=lambda f: int(re.sub(r'.*statements-?|\.txt', '', f) or 1))
if '--new' in sys.argv:      # in files of about 3 MB
    for f in kept(): os.remove(f)
    for k, x in enumerate(re.findall(r'(?s).{1,3000000}(?:\n|\Z)', out) or ['']): open(top + '/statements%s.txt' % ('-%d' % (k + 1) * bool(k)), 'w').write(x)
open('.lake/statements.txt', 'w').write(out); open('.lake/theorems.%s.txt' % sys.argv[1], 'w').write('\n'.join(said['HOME']) + '\n')
open('.lake/status.%s.txt' % sys.argv[1], 'w').write(''.join('STATUS %s %s [%s]\n' % (n, h, ', '.join(sorted({a.split('@')[0] if a in three else a for a in l}))) for n, h, *l in map(str.split, said['THEOREM'])))      # for theorems.py
if out != ''.join(open(f).read() for f in kept()): bad.append('the statements are not those of %s/statements*.txt; see .lake/statements.txt' % top)

print('%d theorems; axioms: %s' % (len(hashes), ', '.join(sorted({a.split('@')[0] for l in said['THEOREM'] for a in l.split()[2:] if a in three}))))
print('definitions of ours under the statements: %d lines in %d modules' % (sum(map(len, spans.values())), len(spans)))
if any(reads.values()): print('more that compute the values which statements name: %d lines in %d modules' % (sum(map(len, reads.values())), sum(map(bool, reads.values()))))
if writes: print('modules with written values: %d' % len(writes))
for (place, kind), names in sorted(found.items(), reverse=True):
    names = {n: why for n, why in names.items() if place == 'STATEMENT' or n not in found.get(('STATEMENT', kind), ())}
    if names: print('%s, %s: %s' % (place.lower(), kind, len(names) if kind == 'own-implemented_by' else ' '.join(sorted(names))))
runs = [m for m in sorted(said['MODULE']) if re.search(r'^\s*(@\[.*\] *)?((local|scoped|private|unsafe|meta) +)*(elab|elab_rules|macro|macro_rules|initialize|builtin_initialize|simproc|dsimproc)\b|\b(run_cmd|run_meta|run_elab|run_tac|by_elab|skipKernelTC|addDeclWithoutChecking)\b|#eval|@\[[^\]]*\b(init|\w+_elab|tactic)\b', open(source(m)).read(), re.M)]
print('modules with code that runs while Lean builds: ' + ' '.join(runs))
print('csimp lemmas, which the compiler alone reads: %d' % len(said['CSIMP']))
if bad: sys.exit('\n'.join(['REFUSED'] + sorted(set(bad))))
