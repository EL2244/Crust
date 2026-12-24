#!/usr/bin/env python3
"""stages_controls.py: seeded faults for stages.py.  Run it under lake env, on a build."""
import contextlib, io, json, os, subprocess, sys, tempfile
import stages as s

FORGE = '''import Lean
open Lean
unsafe def main (a : List String) : IO Unit := do
  let (d, _) ← readModuleData a[0]!
  let cs := d.constants.map fun | .thmInfo t => .thmInfo { t with value := mkConst ``True.intro } | c => c
  saveModuleData a[1]! a[2]!.toName { d with constants := cs }
'''
wrong = []


def case(name, complaint, want):
    """want: a part of the complaint, or None where there must be none"""
    ok = want in str(complaint) if want else not complaint
    print('ok   ' if ok else 'WRONG', name + ':', ' '.join(str(complaint or 'accepted').split())[:150])
    if not ok: wrong.append(name)


def verdict(files):
    with tempfile.TemporaryDirectory() as s.RECORD:
        s.RECORD += '/'
        for k, v in files.items(): open(s.RECORD + k, 'w').write(''.join(v))
        with contextlib.redirect_stdout(io.StringIO()) as o: bad = s.verdict()
    return bad and [l for l in o.getvalue().split('\n') if l and ': 0 left' not in l]


lists = s.parts(5, s.weights())[0]
case('parts', s.faults(lists), None)
case('parts: a module in two lists', s.faults([lists[0] + lists[1][:1]] + lists[1:]), lists[1][0])
case('parts: a module in no list', s.faults([lists[0][1:]] + lists[1:]), lists[0][0])

now, libs = s.lines(), s.libraries()
s.mods = sorted(m for m in now if s.under(m) <= set(now))      # what is built here
libs.sort(key=lambda l: ' Isa.' in l or not any(l.split()[1] in s.under(m) for m in s.mods))
every, lib = [now[m] for m in s.mods], libs[0].split()[1]
user = next(m for m in s.mods if lib in s.under(m) and m.startswith('NistP.'))
good = {'audit': every, 'build.1': every, 'replay.1': every, 'libs.audit': libs, 'libs.build.1': libs, 'files': s.beside()}
case('verdict', verdict(good), None)
case('verdict: the build misses a library', verdict({**good, 'libs.build.1': libs[1:]}), 'checkers')
case('verdict: the audit misses a library', verdict({**good, 'libs.audit': libs[1:]}), 'checkers')
case('verdict: another library', verdict({**good, 'libs.build.1': ['0' * 64 + ' ' + lib + '\n'] + libs[1:]}), 'checkers')
case('verdict: no record of libraries', verdict({**good, 'libs.build.1': []}), 'checkers')
case('verdict: other libraries of Isa', verdict({**good, 'libs.build.1': [l for l in libs if ' Isa.' not in l] + ['0' * 64 + ' Isa.Word\n']}), 'checkers')
rest = [l for l in every if l != now[user]]
case('verdict: two machines', verdict({**good, 'build.1': rest, 'build.2': [now[user]], 'libs.build.2': libs}), None)
case('verdict: the library is right on the other machine only', verdict({**good, 'build.1': rest, 'build.2': [now[user]], 'libs.build.2': libs[1:]}), user)
case('verdict: a module not replayed', verdict({**good, 'replay.1': rest}), 'replay')
parts = {**good, 'audit': rest, 'audit.1': [now[user]], 'libs.audit.1': libs}
case('verdict: an audit in parts', verdict(parts), None)
case('verdict: a part saw another object', verdict({**parts, 'audit': every, 'audit.1': ['0' + now[user]], 'build.2': ['0' + now[user]], 'libs.build.2': libs, 'replay.2': ['0' + now[user]]}), 'audit: 1')
case('verdict: parts without the audit', verdict({k: every if k == 'audit.1' else v for k, v in parts.items() if k != 'audit'}), 'unjudged')
setup = '.lake/build/ir/%s.setup.json' % user.replace('.', '/')
kept = open(setup).read() if os.path.exists(setup) else None
for name, more, want in (('libraries as Lake gave them', [], None), ('libraries: one more was loaded', ['/tmp/other.so'], user), ('libraries: one more under Isa', [s.ISA + '.lake/build/lib/other.so'], user)):
    json.dump({'dynlibs': [s.library(i) for i in s.under(user) & s.compiled] + more}, open(setup, 'w'))
    try: s.libraries(); case(name, None, want)
    except SystemExit as e: case(name, e, want)
if kept is None: os.remove(setup)
else: open(setup, 'w').write(kept)

own = {m: l.split()[1] for m, l in now.items()}
top, kid = 'NistP.Formulas.Standard', min((m for m in s.imports['NistP.Formulas.Standard']), key=lambda m: os.path.getsize(s.olean(m)))
with tempfile.TemporaryDirectory(dir='.lake') as d:
    open(d + '/Forge.lean', 'w').write(FORGE)
    subprocess.run(['lean', '--run', d + '/Forge.lean', s.olean(kid), d + '/forged.olean', kid], check=True)
    forged, mine = (lambda m: d + '/forged.olean' if m == kid else s.olean(m)), {**own, kid: s.digest(d + '/forged.olean')}
    case('replay: a module whose name is a prefix, alone', s.check([top], own), None)
    case('replay: with one below it', s.check([top, kid], own), None)
    case('replay: named twice', s.check([kid, kid], own), 'replayed were')
    case('replay: false proofs in the module named', s.check([kid], mine, forged), 'found a problem in ' + kid)
    case('replay: false proofs in a module below, which is not named', s.check([top], mine, forged), None)
    case('replay: another file than the record has', s.check([kid], mine), 'has changed')
    gone = s.imports[top].pop()
    s.under.cache_clear()
    case('replay: an import that the source does not have', s.check([top], own), gone.replace('.', '/'))
    os.makedirs(d + '/x/NistP')
    os.environ['LEAN_PATH'] += ':' + os.path.abspath(d + '/x')
    case('replay: another NistP on the path', s.check([kid], own), 'another NistP')

print(len(wrong), 'wrong')
sys.exit(bool(wrong))
