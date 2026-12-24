# One forgery for each check of the two verifiers. Each must be refused by that check, and accepted once the check is deleted. Fixed seeds.
import inspect,random,prove,relation,rowfile
def without(V,check):   # the verifier with one check deleted
  s=inspect.getsource(V); assert s.count("raise Rej('%s')"%check)==1; m={'__name__':'cut'}; exec(s.replace("raise Rej('%s')"%check,'pass'),m); return m['verify']
for fmt,prog,sh in ((prove.Keccak,'chain',rowfile.SHAPE),(prove.Blake3,'blind',[6,28,5,41,5,8,4])):
  R=random.Random(1); K=fmt is prove.Keccak; a,al,msg,v,psi=R.randbytes(64),*(R.randbytes(32) for _ in range(4)); v,psi=v*K,psi*K
  cid=rowfile.cid(rowfile.row_file(prog,sh)) if K else relation.cid(prog,sh,prove.VB.HH); pin=v+prove.blind(al,prove.keymap(a),v); x=prove.inputs(a,al)
  def proof(x=x,bits=lambda i,g:g,alter=None):   # bits: the grinding of message i; alter: the message whose first byte changes before it is hashed
    sent=[]
    class Cheat(fmt):
      def send(s,m,g): i=len(sent); sent.append(bytes([m[0]^(i==alter)])+m[1:]); return fmt.send(s,sent[i],bits(i,g))
    p=prove.prove(Cheat,prog,sh,cid,pin,msg,psi,x,lambda i:random.Random(i).randbytes(168)); at=32
    for m in sent: p=p[:at]+m+p[at+len(m):]; at+=len(m)+4
    return p
  good=proof(); last=[('column','another g',proof(alter=0)),('column','another low coefficient of R',proof(alter=35))]
  if not K: last=[('cap',)+c[1:] for c in last]   # this verifier computes two symbols of each column, and hashes them
  cases=[('inner','a false secret',proof([x[0]^1]+x[1:])),('grind','no grinding for the first challenge',proof(bits=lambda i,g:g*(i>0))),('grind','no grinding for the columns',proof(bits=lambda i,g:g*(i<35))),
    ('cap','another sibling',good[:-1]+bytes([good[-1]^1])),('long','one more byte',good+b'\0')]+last
  arg=lambda p:(prog,sh,pin,msg,p,*[psi]*K,cid); print(fmt.__name__,'honest proof accepted:',fmt.V.verify(*arg(good)),'; one byte less:',fmt.V.verify(*arg(good[:-1])))
  for check,what,p in cases: print('  %-36s refused by %s; accepted without %s: %s'%(what,fmt.V.verify(*arg(p)),check,without(fmt.V,check)(*arg(p))))
