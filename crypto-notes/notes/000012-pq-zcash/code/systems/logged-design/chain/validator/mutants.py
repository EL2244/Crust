# mutants.py CHAIN.. (output: *.ch in build/fz, after compare.sh) : run-time mutants of the ledger rules in ledger.h (each clause off, each comparison moved by one, listed rule constants raised, length caps moved by one), to measure the power of the chain files; a read out of range counts as noticed
import re,shutil,subprocess,sys,glob,os
H=os.path.dirname(os.path.abspath(__file__))
s=open(H+'/ledger.h').read();M=[]
def r(m): M.append((m.group(),'+1',s[m.start()-12:m.end()+8])); return '(%s+(MU==%d)*%d)'%(m.group(),len(M),100 if 'R[N' in m.group() else 1)
s=re.sub(r'\bR\[(U\w+|D\w|NC|NZ|BURN|RIPE|PRC|MD|SUB|RS|XN)\]',r,s);assert M,'R[';out='';i=0
def vs(c):
  v=['0']
  for m in re.finditer(r'(?<![<>=!-])(>=|<=|>|<)(?![<>=])',c):
    if re.search(r'(min|max|set|pair|vector)$',c[:m.start()]) or re.search(r'(min|max)<\w+$',c[:m.start()]): continue
    v.append(c[:m.start()]+{'>':'>=','>=':'>','<':'<=','<=':'<'}[m.group()]+c[m.end():])
  for m in re.finditer(r'>>(\d+)',c): v+= [c[:m.start()]+'>>%d'%(int(m.group(1))+k)+c[m.end():] for k in(1,-1)]
  return v
while True:
  j=s.find('if(',i)
  if j<0: out+=s[i:];break
  k=j+3;d=1
  while d: d+=(s[k]=='(')-(s[k]==')');k+=1
  if not s.startswith('NO(',k): out+=s[i:j+3];i=j+3;continue
  c=s[j+3:k-1];P=[];d=0;a=0
  for n,ch in enumerate(c):
    d+=(ch=='(')-(ch==')')
    if not d and c.startswith('||',n): P.append(c[a:n]);a=n+2
  P.append(c[a:]);q=[]
  if '?' in c and '||' in c: P=[c]
  for p in P:
    e='bool(%s)'%p
    for v in vs(p): M.append((p,v,s[k:k+16])); e='(MU==%d?%s:%s)'%(len(M),'(bool(%s),false)'%p if v=='0' else 'bool(%s)'%v,e)
    q.append(e)
  out+=s[i:j]+'if('+'||'.join(q)+')';i=k
def l(m): M.append((m.group(),'cap+1','')); M.append((m.group(),'cap-1','')); return '.leb((%s)+(MU==%d)-(MU==%d))'%(m.group(1),len(M)-1,len(M))
out,n=re.subn(r'\.leb\(([^()]+)\)',l,out);assert n and 'false)' in out,'leb, NO('
shutil.copytree(H,'mu',dirs_exist_ok=True);open('mu/ledger.h','w').write('#include <stdlib.h>\nstatic int MU=atoi(getenv("MU"));\n'+out)
assert not os.system('g++ -O1 -D_GLIBCXX_ASSERTIONS -march=x86-64-v3 -mpclmul -w -fno-strict-aliasing -std=c++17 mu/validate.cpp -o mu/validate')
from concurrent.futures import ThreadPoolExecutor as T
def run(n):
  for f in sys.argv[1:]:
    o=subprocess.run(['timeout','20','mu/validate',f],env=dict(os.environ,MU=str(n),QUIET='1'),capture_output=True)
    if o.returncode or b'differ 0 ' not in o.stdout: return 1
  return 0
assert not run(0);R=list(T(int(os.environ.get('J',2))).map(run,range(1,len(M)+1)));print('killed',sum(R),'of',len(M))
for x,m in zip(R,M):
  if not x: print('LIVE',m)
