#!/usr/bin/env python3
"""native.py WORK OUT TOOL [MODULE OLD NEW]: compiles TOOL.lean of this folder, with all modules under it, to the program OUT; in MODULE (Step, Call or Run) the first OLD is replaced by NEW.
With DRY set, the modules are only checked. Compiled modules are kept in WORK/cache under a hash of their text and imports."""
import hashlib, os, re, shutil, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); LEAN = os.path.dirname(HERE)
OURS = ['-DautoImplicit=false', '-Dlinter.all=false']
ROOTS = {HERE: OURS, LEAN + '/tools': OURS, LEAN + '/shared': OURS, LEAN + '/common': OURS, LEAN + '/65': OURS, LEAN + '/../../000010-single-framework/lean': [x for x in OURS if 'mplicit' not in x], LEAN + '/../../000014-standards/lean': OURS,
         LEAN + '/../../000015-processor-model/lean': ['-Dlinter.all=false', '-DmaxHeartbeats=4000000']}
# Two aids to speed that leave the meaning alone: the lengths of the last long lists and the last value of Call.rights are kept.
KEEP = '''#include <lean/lean.h>
lean_object *l_List_lengthTR___redArg(lean_object *);
static lean_object *kept(lean_object *l) {
  static lean_object *k[2], *n[2]; if (l == k[0]) return n[0]; if (l == k[1]) return n[1];
  lean_object *r = l_List_lengthTR___redArg(l); int j = lean_unbox(r) > 20000;
  if (lean_unbox(r) > 30) { lean_inc(l); if (k[j]) lean_dec(k[j]); k[j] = l; n[j] = r; } return r;
}
#define l_List_lengthTR___redArg kept
'''
def aided(c):
    f = 'l_MlDsa_Processor_Call_rights'; owned = f + '___boxed' not in c
    return KEEP + re.sub(rf'LEAN_EXPORT lean_object\* {f}\((lean_object\* \w+)\){{', lambda m: f'static lean_object* rights(lean_object*);\nLEAN_EXPORT lean_object* {f}(lean_object* c) {{ static lean_object *k, *v; '
        f'if (c != k) {{ lean_inc(k = c); v = rights(c); }} else if ({owned:d}) lean_dec(c); lean_inc(v); return v; }}\nstatic lean_object* rights({m[1]}){{', c)
def ready(call):
    """The text of Call.Ready as a list of tests"""
    body = re.search(r'structure Call.Ready .*\n((?:  .*\n)+)', call)[1]
    tests = ',\n'.join(f'  ("{n}", decide ({p.strip()}))' for n, p in re.findall(r'(?m)^  (\w+) : (.*\n(?:    .*\n)*)', body)); assert tests.count('decide') == 10
    return ('import Processor.Call\nnamespace MlDsa.Processor\nopen Lang\ninstance (r q) : Decidable (apart r q) := by unfold apart; infer_instance\n'
            f'set_option synthInstance.maxSize 999 in\ndef Call.ready (c : Call) (s : State) (ins : List Bytes) : List (String × Bool) := [\n{tests}]\nend MlDsa.Processor\n')
def native(work, out, tool, module=None, old='', new=''):
    module = {'Step': 'Machine.Step', 'Call': 'Processor.Call', 'Run': 'Runs.Run'}.get(module)
    dry, cache, lib, done = bool(os.environ.get('DRY')), work + '/cache', out + '.lib', {}
    os.makedirs(cache, exist_ok=True); shutil.rmtree(lib, ignore_errors=True); os.makedirs(lib)
    def source(m):
        if m == 'Ready': return ready(source('Processor.Call')[0]), OURS
        f, flags = next((f, x) for r, x in ROOTS.items() if os.path.exists(f := f'{r}/{m.replace(".", "/")}.lean')); t = open(f).read()
        if m == 'Fast' and module: t = re.sub(r'(?m)^theorem .*\n(  .*\n)*', '', t)
        if m == module: assert old in t, old; t = t.replace(old, new, 1)
        return t, flags
    def run(*a): p = subprocess.run(a, cwd=lib, env=dict(os.environ, LEAN_PATH=lib), text=True, capture_output=True); assert not p.returncode, (a, p.stdout[:2500], p.stderr[-900:])
    def build(m):
        if m in done: return done[m]
        t, flags = source(m); below = [build(d) for d in re.findall(r'(?m)^import ([\w.]+)', t) if d.split('.')[0] not in ('Init', 'Std', 'Lean')]
        k = done[m] = cache + '/' + hashlib.sha256((m + t + KEEP + ''.join(below)).encode()).hexdigest()[:24]; p = m.replace('.', '/'); os.makedirs(os.path.dirname(f'{lib}/{p}'), exist_ok=True)
        if not os.path.exists(k + '.c'): open(f'{lib}/{p}.lean', 'w').write(t); run('lean', *flags, '-o', p + '.olean', '-c', p + '.c', p + '.lean'); os.replace(f'{lib}/{p}.olean', k + '.olean'); os.replace(f'{lib}/{p}.c', k + '.c')
        os.symlink(k + '.olean', f'{lib}/{p}.olean')
        if not dry and not os.path.exists(k + '.o'): open(f'{lib}/{p}.c', 'w').write(aided(open(k + '.c').read())); run('leanc', '-O1', '-c', '-o', p + '.o', p + '.c'); os.replace(f'{lib}/{p}.o', k + '.o')
        return k
    try:
        build(tool)
        if not dry: run('leanc', '-o', out, *(k + '.o' for k in done.values()))
    finally: shutil.rmtree(lib)
    return out
if __name__ == '__main__': native(*map(os.path.abspath, sys.argv[1:3]), *sys.argv[3:])
