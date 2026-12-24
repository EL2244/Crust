#!/usr/bin/env python3
"""build.py MATHLIB_PROJECT : compiles Agree.lean, with what it imports from the ledger model, into ../build/agree."""
import os,re,sys,subprocess as sp
from shlex import quote as q
from concurrent.futures import ThreadPoolExecutor
if len(sys.argv)!=2: sys.exit(__doc__)
P=os.path.abspath(sys.argv[1]); here=os.path.dirname(os.path.abspath(__file__)); B=here+'/../build/lean'; roots=[here]+[here+'/../../../../lean/'+d for d in('shared/recursive-ledger','shared/standards','../../000014-standards/lean')]
env=lambda c:sp.check_output('lake env '+c,shell=True,cwd=P,text=True).strip(); LP,LEAN,LEANC=env('printenv LEAN_PATH'),env('which lean'),env('which leanc')
order=[]; cs=[]
def visit(m):
  f=m.replace('.','/'); top=m.split('.')[0]
  if m in order or top in('Init','Std','Lean','Batteries'): return
  r=next(r for r in roots if os.path.exists(f'{r}/{f}.lean'))
  imports=re.findall(r'^import ([\w.]+)',open(f'{r}/{f}.lean',encoding='utf8').read(),re.M)
  for i in imports: visit(i)
  read=[f'{r}/{f}.lean']+[f"{B}/{i.replace('.','/')}.c" for i in imports if i in order]   # a module is compiled again after one that it imports
  order.append(m); os.makedirs(os.path.dirname(f'{B}/{f}'),exist_ok=True); cs.append(f'{B}/{f}')
  if not os.path.exists(f'{B}/{f}.c') or os.path.getmtime(f'{B}/{f}.c')<max(map(os.path.getmtime,read)):
    sp.check_call(f'ulimit -s 1000000; {q(LEAN)} -DmaxHeartbeats=800000 -Dlinter.all=false -R . -o {q(B)}/{f}.olean -c {q(B)}/{f}.c {f}.lean >/dev/null',shell=True,executable='/bin/bash',cwd=r,env=dict(os.environ,LEAN_PATH=B+':'+LP))
visit('Agree')
def cc(f):
  if not os.path.exists(f+'.o') or os.path.getmtime(f+'.o')<os.path.getmtime(f+'.c'): sp.check_call([LEANC,'-c','-O2','-DNDEBUG','-o',f+'.o',f+'.c'],cwd=P)
list(ThreadPoolExecutor(4).map(cc,cs))
sp.check_call(['gcc','-c','-O2','-w','-I'+os.path.dirname(os.path.realpath(env('lean --print-prefix')+'/include/x')),'-o',B+'/glue.o',here+'/glue.c'],cwd=P)
sp.check_call([LEANC,'-o',B+'/../agree',B+'/glue.o']+[f+'.o' for f in cs],cwd=P)
