#!/usr/bin/env python3
"""link.py OUT EXE JOBS: parts the C that recompile wrote in OUT into files, compiles them side by side and links EXE."""
import os, re, shutil, subprocess, sys, hashlib
from concurrent.futures import ThreadPoolExecutor
out, exe, jobs = sys.argv[1], sys.argv[2], int(sys.argv[3])
here = os.path.dirname(os.path.abspath(__file__)); leanc = os.environ.get('LEANC', 'leanc')
ID = re.compile(r'[A-Za-z_]\w*')
header = open(here + '/replay.h').read()
own = set(re.findall(r'\b(wr_\w+)\(', header))
lines = open(out + '/decls.c').read().split('\n'); fns = [f for f in open(out + '/fns.c').read().split('//@fn\n') if f.strip()]
decl = {}; shared = []   # name -> (order, text in each file); shared: definitions that stand once
for i, l in enumerate(lines):
    if not l.strip(): continue
    m = re.match(r'static lean_once_cell_t (\w+) =', l)
    if m: shared.append(l[7:]); decl[m.group(1)] = (i, 'extern lean_once_cell_t %s;' % m.group(1)); continue
    m = re.match(r'static (\w+\*?) (\w+);$', l)
    if m:
        shared.append(l[7:]); decl[m.group(2)] = (i, 'extern %s %s;' % m.groups()); decl['_init_' + m.group(2)] = (i, '%s _init_%s(void);' % m.groups()); continue
    m = re.match(r'(?:static|LEAN_EXPORT) const (\w+\*?) (\w+) = ', l)
    if m: decl[m.group(2)] = (i, l.replace('LEAN_EXPORT', 'static', 1)); continue
    m = re.match(r'(?:LEAN_EXPORT |extern )?\w+\*? (\w+)(\(.*\))?;$', l)
    if not m: sys.exit('cannot read: ' + l[:200])
    if m.group(1) in own: continue
    if l.startswith('LEAN_EXPORT') and not m.group(2): shared.append(l); l = l.replace('LEAN_EXPORT', 'extern'); decl['_init_' + m.group(1)] = (i, l.split()[1] + ' _init_' + m.group(1) + '(void);')
    decl[m.group(1)] = (i, l)
fns = [re.sub(r'^static ', '', f) for f in fns]
def unit(text):
    seen = {}; todo = list(set(ID.findall(text)))
    while todo:
        x = todo.pop()
        if x in decl and x not in seen: seen[x] = decl[x]; todo += ID.findall(decl[x][1])
    return '#include "replay.h"\n' + '\n'.join(t for _, t in sorted(set(seen.values()))) + '\n' + text
total = sum(map(len, fns)); n = max(jobs * 4, 1); parts = []; cur = []; size = 0
for f in fns:
    cur.append(f); size += len(f)
    if size > total / n and int(hashlib.md5(f[:80].encode()).hexdigest()[:2], 16) < 64: parts.append(''.join(cur)); cur = []; size = 0
parts.append(''.join(cur))
units = [unit(p) for p in parts] + ['#include "replay.h"\n' + '\n'.join(shared) + '\n' + unit(open(out + '/main.c').read()).split('\n', 1)[1], open(here + '/replay.c').read()]
flags = ['-O2', '-DNDEBUG', '-w', '-g1', '-march=native', '-std=c11', '-D_GNU_SOURCE', '-fno-plt', '-I', here, '-idirafter', '/usr/include', '-idirafter', '/usr/include/%s-linux-gnu' % os.uname().machine] + os.environ.get('CFLAGS', '').split()
os.makedirs(out + '/o', exist_ok=True)
def cc(t):
    h = hashlib.sha256((t + header + ' '.join([os.path.realpath(shutil.which(leanc) or leanc)] + flags)).encode()).hexdigest()[:20]; o = '%s/o/%s.o' % (out, h)
    if not os.path.exists(o):
        open(o[:-1] + 'c', 'w').write(t)
        r = subprocess.run([leanc] + flags + ['-c', '-o', o + '.t', o[:-1] + 'c'], capture_output=True, text=True)
        if r.returncode: sys.exit(o + '\n' + r.stderr[:2000])
        os.replace(o + '.t', o)
    return o
with ThreadPoolExecutor(jobs) as ex: obs = list(ex.map(cc, sorted(units, key=len, reverse=True)))
for f in os.listdir(out + '/o'):
    if out + '/o/' + f[:-1] + 'o' not in obs: os.remove(out + '/o/' + f)
r = subprocess.run([leanc, '-o', exe] + obs, capture_output=True, text=True)
if r.returncode: sys.exit(r.stderr[:3000])
print('linked', exe, 'from', len(fns), 'functions,', total, 'bytes of C in', len(units), 'files')
