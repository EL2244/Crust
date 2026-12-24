# hashed_words.py rows.py JSON g : every free word by tag: hashed in a call or not; for appendix words, round sent = round hashed
import sys,collections,io,contextlib
g,j,n=sys.argv[1:];s=open(g).read()
for a,b in (("L.append(s);","L.append(s);BORN[len(L)-1]=globals().get('an',0);"),("ph='apphash';v=fl(v);","ph='apphash';v=fl(v);[HASH.setdefault(y,an) for y in v];")):assert a in s,a;s=s.replace(a,b)
BORN={};HASH={};sys.argv=[0,j,n,'/dev/null']
with contextlib.redirect_stdout(io.StringIO()):exec(s)
inn=set()
def mark(a):
  if a not in inn:
    inn.add(a);w=L[a].split()
    if w[0] in('xor','sc'):[mark(int(y)) for y in w[1+(w[0]=='sc'):]]
for y in L:
  w=y.split()
  if w[0]=='call':[mark(int(a)) for a in w[4:]]
  if w[0]=='node':[mark(int(a)) for a in w[2:]]
u=collections.Counter();late=collections.Counter()
for i,y in enumerate(L):
  w=y.split()
  if w[0] in('hv','hb'):
    t=(w+[w[0]])[2]
    if i not in inn:u[t]+=1
    if t[0]=='a' and t!='anonce' or t=='hint':late[HASH.get(i,-99)-BORN[i]]+=1
print(sys.argv[1],sys.argv[2],'rounds',an,'never in a call',dict(u),'delay',dict(late))
