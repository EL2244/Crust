#!/usr/bin/env python3
"""build.py MATHLIB OUT [-j N]: compiles Main.lean, with the Lean modules that it imports, into OUT/plays.

The modules come from lean/shared/recursive-ledger and the standards under it, unchanged except as said below.
MATHLIB is a Lake project in which Mathlib is built."""
import hashlib, os, re, subprocess as sp, sys
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
here = os.path.dirname(os.path.abspath(__file__))
lean = [here + '/../../../../lean/' + d for d in ('shared/recursive-ledger', 'shared/standards', '../../000014-standards/lean')]
ml, out = map(os.path.abspath, sys.argv[1:3]); jobs = int(sys.argv[4]) if len(sys.argv) > 4 else 8

# CACHES: after the definition so named, compiled code remembers its values by the key given.
CACHES = {   # name: (binders, arguments, key, value if it is not the definition itself)
 'ByteInstance.WordsBlake3': {'b3': ('(b : ByteArray)', 'b', 'b')}, 'ByteInstance.HistoryRows': {'p12C': ('(l : List UInt64)', 'l', 'l')},
 'ByteInstance.LanePrimitives': {'keygenT': ('(s p : Bytes)', 's p', '(s, p)'), 'shaT': ('(t : Nat) (l : List W)', 't l', '(t, l)'),
   'ver': ('(pk x m s : Bytes)', 'pk x m s', '(pk, x, m, s)')},
 'ByteInstance.LedgerBytes': {'archM': ('(d : Dial) (ch : List (Blk W)) : A d', 'd ch', 'ch.map fun b => b.flatten.map fun y => (y.1.cmF, y.1.x, y.2.1)',
   'match ch with | [] => archM d [] | b :: r => let a := archM.fast d r; a.push d.o (d.sel (d.hi a.st.n)).P d.hs (unm b).1 ((unm b).2.map (mintCm d.o))')},
 'WalletGames.RecursiveNet': {
   'state': ('(c : List Blk) : State S', 'S c', 'c.head?.map (·.1.rest)', 'match c with | [] => state S [] | b :: r => let s := state.fast r; ((next S s b).map (·.1)).getD s'),
   'bodies': ('(b : Blk)', 'S b', 'b.1.rest'), 'txsOf': ('(b : Blk)', 'S b', 'b.1.rest'),
   'notes': ('(k : Key) (n : Nat) (x : Tx)', 'S k n x', '(k.au, n, x.id, x.body.map (·.cmF))'),
   'made': ('(k : Key) (c : List Blk) (b : Blk) (x : Tx)', 'S k c b x', '(k.au, b.1.rest, x.id)'), 'hit': ('(k : Key) (c : List Blk) (b : Blk) (x : Tx) (i : Item W4)', 'S k c b x i', '(k.au, b.1.rest, x.id, i.id)'),
   'one': ('(s : W4) (i : Nat)', 'S s i', '(s, i)'), 'mine': ('(s : W4) (ls : List W4) (v : W4)', 'S s ls v', '(s, ls, v)'), 'secret': ('(s : W4) (ls : List W4)', 'S s ls', '(s, ls)'),
   'takes': ('(c : List Blk) (f : Form)', 'S c f', '(c.head?.map (·.1.rest), (f.tx S).id, f.fee S, f.co, f.y.map (·.2), f.tb.length, f.sec.map TransparentLane.secC.enc)')},
 'PaymentPages.PoolChainRead': {'chainC': ('(F : Fam S.o S.b0.par S.Hs) (c : List Blk)', 'S k F c', '(k.au, k.vr, c.head?.map (·.1.rest))')},
 'WalletProgram.KeyScanFacts': {'heldCs': ('(F : Fam S.o S.b0.par S.Hs) (k : Key) (c : List Blk)', 'S F k c', '(k.au, k.vr, c.head?.map (·.1.rest))')},
 'WalletProgram.PureBlocks': {'scan': ('(ks : Ks) (b : Bk)', 'cf ks b', '(ks.map (·.au), b.id, b.found.isSome)'),
   'thin': ('(ks : Ks) (xs : List Nt) (b : Bk)', 'cf ks xs b', '(ks.map (·.au), xs.map (·.id cf.d), b.id, b.found.isSome)')},
}
def edit(m, s):
    if m in CACHES: s = ['import CallCache'] + s
    for f, (bind, args, k, *v) in CACHES.get(m, {}).items():
        [i] = [i for i, l in enumerate(s) if l.startswith(f'def {f} ')]
        i = next(j for j in range(i + 1, len(s)) if not s[j].startswith(' '))
        s[i:i] = [f'open CallCache in @[noinline, nospecialize] unsafe def {f}.fast {bind} := cached (hash ("{f}", {k})) fun _ => {v[0] if v else f + " " + args}', f'attribute [implemented_by {f}.fast] {f}']
    return s
def source(m):
    for d in here, *lean:
        p = f"{d}/{m.replace('.', '/')}.lean"
        if os.path.exists(p):
            return '\n'.join(edit(m, open(p, encoding='utf8').read().split('\n')))
src, deps, key, ext = {}, {}, {}, set()
def visit(m):
    if m not in key:
        src[m] = source(m); im = re.findall(r'^import ([\w.]+)', src[m], re.M)
        deps[m] = [i for i in im if source(i)]; ext.update(set(im) - set(deps[m]))
        key[m] = hashlib.sha1((m + src[m] + ''.join(map(visit, deps[m]))).encode()).hexdigest()[:16]
    return key[m]
sys.setrecursionlimit(10000); visit('Main')
env = lambda c: sp.run('lake env ' + c, shell=True, cwd=ml, capture_output=True, text=True).stdout.strip()
path, LEAN, LEANC = env('printenv LEAN_PATH'), env('which lean'), env('which leanc')
def run(c, log):
    r = sp.run(f'ulimit -s 1000000; {c} > {log} 2>&1', shell=True, executable='/bin/bash', cwd=out + '/src', env=dict(os.environ, LEAN_PATH=f'{out}/lib:{path}'))
    if r.returncode: sys.exit(open(log).read())
def olean(m):
    f = m.replace('.', '/'); o = f'{out}/obj/{key[m]}'
    for d in 'src', 'lib': os.makedirs(os.path.dirname(f'{out}/{d}/{f}'), exist_ok=True)
    if not os.path.exists(o + '.olean'):
        open(f'{out}/src/{f}.lean', 'w', encoding='utf8').write(src[m])
        run(f'{LEAN} --tstack=400000 -DmaxHeartbeats=0 -Dlinter.all=false -R . -o {o}.tmp -c {o}.c {f}.lean', o + '.log'); os.rename(o + '.tmp', o + '.olean')
    l = f'{out}/lib/{f}.olean'; os.path.lexists(l) and os.remove(l); os.symlink(o + '.olean', l)
def cc(c):
    o = f'{out}/obj/{hashlib.sha1(c.encode()).hexdigest()[:16]}.o'
    if not os.path.exists(o): run(f'{LEANC} -c -O2 -DNDEBUG -o {o}.tmp {c}', o + '.log'); os.rename(o + '.tmp', o)
    return o
def library(m, seen):      # C files of the modules imported from Mathlib and its packages
    for k in os.listdir(ml + '/.lake/packages'):
        d = f'{ml}/.lake/packages/{k}'; f = m.replace('.', '/'); p = f'{d}/{f}.lean'
        if m not in seen and os.path.exists(p):
            seen[m] = f'{d}/.lake/build/ir/{f}.c'
            for i in re.findall(r'^(?:public |meta )*import (?:all )?([\w.]+)', open(p, encoding='utf8').read(), re.M): library(i, seen)
    return seen
for d in 'obj', 'src': os.makedirs(f'{out}/{d}', exist_ok=True)
with ThreadPoolExecutor(jobs) as ex:
    lib = {}; [library(m, lib) for m in ext]
    todo, done, busy, objs = set(key), set(), {}, []
    while todo or busy:
        for m in [m for m in todo if done.issuperset(deps[m])]: todo.remove(m); busy[ex.submit(olean, m)] = m
        for f in wait(busy, return_when=FIRST_COMPLETED)[0]: f.result(); done.add(busy.pop(f))
    objs = list(ex.map(cc, [f'{out}/obj/{k}.c' for k in key.values()] + list(lib.values())))
open(out + '/objs', 'w').write('\n'.join(objs))
run(f"{LEANC} -o {out}/plays @{out}/objs -rdynamic", out + '/link.log')
