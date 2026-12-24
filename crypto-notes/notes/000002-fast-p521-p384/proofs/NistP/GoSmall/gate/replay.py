#!/usr/bin/env python3
"""replay.py [library] MODULE.. (under lake env, in the Lean package, after a build from nothing): checks the modules, and all of ours that they import, again with
leanchecker, lean4lean and nanoda (tools-machine/second.py build makes the last two).  No module of ours may have an axiom of its own.  With library: the libraries'
modules under them as well; without, nanoda takes their constants as given.  Then con-leche, in the mode of its theorem of consistency, checks the theorems of
.lake/theorems.DIR.txt (basis.py) with all under them, libraries included.  It and the exporter's source come from Lean 4.36.0-rc1, whose prefix RELEASE names."""
import collections, concurrent.futures, gzip, json, os, re, shutil, subprocess, sys
sys.path.insert(0, 'tools-machine')
import second
from fresh import home
second.NATIVE = re.compile('$^.')      # matches nothing
library, todo, ours = sys.argv[1] == 'library', sys.argv[1 + (sys.argv[1] == 'library'):], set()
while todo:
    if (m := todo.pop()) not in ours:
        ours.add(m); todo += re.findall(r'^(?:public )?import ((?:NistP|Isa|Standards|Forms|Theorems)\S*)', open(home(m) + m.replace('.', '/') + '.lean').read(), re.M)
mods = sorted(ours) + [m for m in (second.library([m for m in ours if not home(m)]) if library else []) if m not in ours]
size = lambda m: -sum(map(os.path.getsize, second.files(m)))
os.environ.setdefault('NANODA_STACK_MB', '8192')

source = open(subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True).stdout.strip() + '/src/lean/LeanChecker.lean').read(); os.makedirs('.lake/second', exist_ok=True)
open('.lake/second/One.lean', 'w').write(source[:source.index('unsafe def replayFromFresh')].replace('import Lake.Load.Manifest\n', '') +      # leanchecker takes a name as a prefix
    'unsafe def main (a : List String) : IO Unit := do\n  initSearchPath (← findSysroot)\n  replayFromImports a.head!.toName\n  IO.println s!"replaying {a.head!}"\n')
subprocess.run('lean -c One.c One.lean && leanc -O2 -o one One.c', shell=True, check=True, cwd='.lake/second')
def leanchecker(m):
    codes, mem, secs, out, late = second.pipeline([['.lake/second/one', m]], second.log_of(m))
    return ('pass' if codes == [0] and m in re.findall(r'^replaying (\S+)$', out, re.M) else 'refused'), '-', secs, max(mem), out[-300:]

release, theorems = os.environ['RELEASE'], collections.defaultdict(list)
for l in open('.lake/theorems.%s.txt' % sys.argv[-1].split('.')[1]): n, m = l.split(); g = m.replace('.Ends.', '.Files.'); theorems[g if re.search(os.environ.get('APART', r'\.Files\.'), g) else 'the rest'].append((n, m))      # the runs are large and share little
shutil.rmtree('.lake/export', ignore_errors=True); shutil.copytree(release + '/src/lean/LeanExport', '.lake/export/LeanExport'); shutil.copy(release + '/src/lean/LeanExport.lean', '.lake/export')
decimal = '''partial def decimal (n : Nat) : String :=      -- by halves: toString takes minutes for long numbers
  if n < 10 ^ 200 then toString n else
    let h := n.log2 * 3 / 20
    let low := decimal (n % 10 ^ h)
    decimal (n / 10 ^ h) ++ "".pushn '0' (h - low.length) ++ low
'''
source = open('.lake/export/LeanExport/Basic.lean').read()
open('.lake/export/LeanExport/Basic.lean', 'w').write(source.replace('\nmutual\n', decimal + '\nmutual\n', 1).replace('("natVal", s!"{i}")', '("natVal", decimal i)'))
subprocess.run('for m in LeanExport/Basic LeanExport/Parse LeanExport; do LEAN_PATH=. lean -o $m.olean -c $m.c $m.lean; done; leanc -O2 -o leanexport LeanExport.c LeanExport/*.c', shell=True, check=True, cwd='.lake/export')

long = lambda g: g.endswith(('rest', 'WholeVerify', 'WholeVerifyOnce', 'PublicComb'))
def leche(group):
    f, (names, modules) = '.lake/export/%s.ndjson' % group.replace(' ', '_'), map(sorted, map(set, zip(*theorems[group])))
    codes, _, secs, _, _ = second.pipeline([['.lake/export/leanexport', *modules, '--', *names], ['dd', 'of=' + f, 'bs=1M', 'status=none']], second.log_of(group))
    codes2, mem, secs2, out, _ = second.pipeline([[release + '/bin/con-leche', '--verified', '--jobs=%d' % (16 if group == 'the rest' else 8 if long(group) else 2), f]], second.log_of(group))
    os.remove(f)
    return ('pass' if codes + codes2 == [0, 0, 0] and re.search(r'accepted [1-9]', out) else 'refused'), '-', secs + secs2, max(mem), out[-300:]

part, parts = map(int, os.environ.get('PART', '0/1').split('/'))      # for several machines; JOIN=1 then joins the copied .lake/second/feed
jobs = [(g, 'con-leche', leche) for g in sorted(theorems, key=lambda g: (not long(g), g))] + [(m, name, f) for m in sorted(mods, key=size) for name, f in (('leanchecker', leanchecker), ('lean4lean', second.l4l), ('nanoda', second.nanoda)) if m in ours or f != leanchecker]
os.environ.update(LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1')
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', max(1, os.cpu_count() // 3)))) as pool:
    done = list(pool.map(lambda j: (j[0], j[1], *j[2](j[0])), [j for j in jobs[part::parts] if 'JOIN' not in os.environ and j[1] in os.environ.get('ONLY', j[1])]))
open('.lake/replay.txt', 'w').write(''.join('%s %s %s %s %d %d %s\n' % (*d[:6], ' '.join(d[6].split())) for d in done))
bad = [d for d in done if d[2] != 'pass']
for d in bad: print(*d)
for name in 'leanchecker', 'lean4lean', 'nanoda', 'con-leche':
    mine = [d for d in done if d[1] == name]
    print('%s: %d of %d pass, %d s' % (name, sum(d[2] == 'pass' for d in mine), len(mine), sum(d[4] for d in mine)))
if not bad and not {'ONLY', 'PART'} & set(os.environ):
    read = lambda m: json.load(gzip.open(second.feed_of(m), 'rt')); recs = {m: dict(read(m), given=None) for m in mods}
    own = {n for r in recs.values() for n, *_ in r['own']}
    clash, missing, unmet = second.join(recs, lambda m: read(m)['given'])
    bad = clash + [u for u in unmet if library or u[1] in own] + [m for m in missing if library or m.startswith('NistP') or home(m)]
    print('nanoda, joined:', bad[:10] or 'each given constant%s was checked before' % ('' if library else ' of ours'))
sys.exit(bool(bad))
