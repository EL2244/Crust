# slh.py: FIPS 205 reference on hashlib (test keys only), with call trace; exact law of chain steps
# usage: slh.py law | slh.py vec FAMILY SET COUNT (writes FAMILY-SET.json)
import hashlib,hmac,json,sys,math
P={'128s':(16,63,7,9,12,14,30),'128f':(16,66,22,3,6,33,34),'192s':(24,63,7,9,14,17,39),'192f':(24,66,22,3,8,33,42),'256s':(32,64,8,8,14,22,47),'256f':(32,68,17,4,9,35,49)}
class S:
  def __init__(s,fam,name):
    s.fam=fam; s.n,s.h,s.d,s.hp,s.a,s.k,s.m=P[name]; s.l1=2*s.n; s.len=s.l1+3; s.tr=None
  def ad(s,lay,tree,ty,a,b,c):
    if s.fam=='SHAKE': return lay.to_bytes(4,'big')+tree.to_bytes(12,'big')+b''.join(x.to_bytes(4,'big') for x in (ty,a,b,c))
    return bytes([lay])+tree.to_bytes(8,'big')+bytes([ty])+b''.join(x.to_bytes(4,'big') for x in (a,b,c))
  def th(s,kind,seed,A,m):
    A=s.ad(*A)
    if s.fam=='SHAKE': o=hashlib.shake_256(seed+A+m).digest(s.n)
    elif s.n==16 or kind in('F','P'): o=hashlib.sha256(seed+bytes(64-s.n)+A+m).digest()[:s.n]
    else: o=hashlib.sha512(seed+bytes(128-s.n)+A+m).digest()[:s.n]
    if s.tr is not None: s.tr.append((kind,A.hex(),m.hex(),o.hex()))
    return o
  def hm(s,R,seed,root,M):
    if s.fam=='SHAKE': return hashlib.shake_256(R+seed+root+M).digest(s.m)
    H=hashlib.sha256 if s.n==16 else hashlib.sha512; x=R+seed+H(R+seed+root+M).digest()
    return b''.join(H(x+i.to_bytes(4,'big')).digest() for i in range(2))[:s.m]
  def pm(s,prf,opt,M):
    if s.fam=='SHAKE': return hashlib.shake_256(prf+opt+M).digest(s.n)
    return hmac.new(prf,opt+M,'sha256' if s.n==16 else 'sha512').digest()[:s.n]
  def digits(s,m):
    g=[b>>j&15 for b in m for j in(4,0)]; c=sum(15-x for x in g); return g+[c>>8&15,c>>4&15,c&15]
  def chain(s,seed,lay,t,kp,j,x,lo,hi):
    for e in range(lo,hi): x=s.th('F',seed,(lay,t,0,kp,j,e),x)
    return x
  def xnode(s,sk,seed,lay,t,i,z):
    if z==0: return s.th('T',seed,(lay,t,1,i,0,0),b''.join(s.chain(seed,lay,t,i,j,s.th('P',seed,(lay,t,5,i,j,0),sk),0,15) for j in range(s.len)))
    return s.th('H',seed,(lay,t,2,0,z,i),s.xnode(sk,seed,lay,t,2*i,z-1)+s.xnode(sk,seed,lay,t,2*i+1,z-1))
  def fnode(s,sk,seed,t,kp,i,z):
    if z==0: return s.th('F',seed,(0,t,3,kp,0,i),s.th('P',seed,(0,t,6,kp,0,i),sk))
    return s.th('H',seed,(0,t,3,kp,z,i),s.fnode(sk,seed,t,kp,2*i,z-1)+s.fnode(sk,seed,t,kp,2*i+1,z-1))
  def keygen(s,sk,prf,seed): return seed+s.xnode(sk,seed,s.d-1,0,0,s.hp)
  def split(s,dg):
    a=(s.k*s.a+7)//8; b=(s.h-s.hp+7)//8; c=(s.hp+7)//8; md=int.from_bytes(dg[:a],'big')>>(8*a-s.k*s.a)
    return [md>>s.a*(s.k-1-i)&(1<<s.a)-1 for i in range(s.k)], int.from_bytes(dg[a:a+b],'big')%(1<<s.h-s.hp), int.from_bytes(dg[a+b:a+b+c],'big')%(1<<s.hp)
  def froot(s,seed,t,kp,ix,sg):
    n=s.n; r=b''
    for i in range(s.k):
      o=i*(s.a+1)*n; p=(i<<s.a)+ix[i]; v=s.th('F',seed,(0,t,3,kp,0,p),sg[o:o+n])
      for z in range(s.a):
        u=sg[o+(z+1)*n:o+(z+2)*n]; v=s.th('H',seed,(0,t,3,kp,z+1,p>>z+1),u+v if p>>z&1 else v+u)
      r+=v
    return s.th('T',seed,(0,t,4,kp,0,0),r)
  def xroot(s,seed,lay,t,kp,m,sg):
    n=s.n; g=s.digits(m); v=s.th('T',seed,(lay,t,1,kp,0,0),b''.join(s.chain(seed,lay,t,kp,j,sg[j*n:j*n+n],g[j],15) for j in range(s.len)))
    for z in range(s.hp):
      u=sg[(s.len+z)*n:(s.len+z+1)*n]; v=s.th('H',seed,(lay,t,2,0,z+1,kp>>z+1),u+v if kp>>z&1 else v+u)
    return v
  def sign(s,sk,prf,pk,M,opt):
    n=s.n; seed=pk[:n]; R=s.pm(prf,opt,M); ix,t,kp=s.split(s.hm(R,seed,pk[n:],M)); f=b''
    for i in range(s.k):
      p=(i<<s.a)+ix[i]; f+=s.th('P',seed,(0,t,6,kp,0,p),sk)+b''.join(s.fnode(sk,seed,t,kp,p>>z^1,z) for z in range(s.a))
    v=s.froot(seed,t,kp,ix,f); o=R+f
    for lay in range(s.d):
      g=s.digits(v); x=b''.join(s.chain(seed,lay,t,kp,j,s.th('P',seed,(lay,t,5,kp,j,0),sk),0,g[j]) for j in range(s.len))+b''.join(s.xnode(sk,seed,lay,t,kp>>z^1,z) for z in range(s.hp))
      o+=x; v=s.xroot(seed,lay,t,kp,v,x); kp=t&(1<<s.hp)-1; t>>=s.hp
    return o
  def verify(s,pk,M,sg):
    n=s.n
    if len(sg)!=n*(1+s.k*(s.a+1)+s.h+s.d*s.len): return False
    seed=pk[:n]; ix,t,kp=s.split(s.hm(sg[:n],seed,pk[n:],M)); o=n*(1+s.k*(s.a+1)); v=s.froot(seed,t,kp,ix,sg[n:o]); w=(s.len+s.hp)*n
    for lay in range(s.d): v=s.xroot(seed,lay,t,kp,v,sg[o:o+w]); o+=w; kp=t&(1<<s.hp)-1; t>>=s.hp
    return v==pk[n:]
def law(n,d): # exact law (integers) of chain steps in one layer and in d layers, digits uniform
  c=[1]
  for _ in range(2*n):
    e=[0]*(len(c)+15)
    for i,x in enumerate(c):
      for j in range(16): e[i+j]+=x
    c=e
  one={}
  for cs,x in enumerate(c): t=cs+45-(cs>>8&15)-(cs>>4&15)-(cs&15); one[t]=one.get(t,0)+x
  tot={0:1}
  for _ in range(d):
    e={}
    for a,x in tot.items():
      for b,y in one.items(): e[a+b]=e.get(a+b,0)+x*y
    tot=e
  return one,tot
def tail(l,bits):
  Z=sum(l.values()); acc=0
  for t in sorted(l,reverse=True):
    if (acc+l[t])<<bits>Z: return t
    acc+=l[t]
def fixed(fam,name,ml): # calls other than chain steps, by hash function; ml = len(M')
  s=S(fam,name); n=s.n
  if fam=='SHAKE':
    b=lambda x:x//136+1; return dict(kec=b(3*n+ml)+s.k*(1+s.a)+b(n+32+s.k*n)+s.d*(b(n+32+s.len*n)+s.hp))
  if n==16:
    b=lambda x:(x+8)//64+1; return dict(s256=1+b(3*n+ml)+(2 if s.m>32 else 1)+1+s.k*(1+s.a)+b(22+s.k*n)+s.d*(b(22+s.len*n)+s.hp))
  b=lambda x:(x+16)//128+1; return dict(s256=1+s.k, s512=1+b(3*n+ml)+b(2*n+68)+s.k*s.a+b(22+s.k*n)+s.d*(b(22+s.len*n)+s.hp))
if __name__=='__main__':
  c=sys.argv[1]
  if c=='law':
    for nm in P:
      s=S('SHA2',nm); one,tot=law(s.n,s.d); Z=sum(tot.values()); mu=sum(a*x for a,x in tot.items())/Z; sd=math.sqrt(sum((a-mu)**2*(x/Z) for a,x in tot.items()))
      print(nm,'sig',s.n*(1+s.k*(s.a+1)+s.h+s.d*s.len),'steps mean %.1f sd %.1f min %d max %d'%(mu,sd,min(tot),max(tot)),'tail',{b:tail(tot,b) for b in(1,3,10,20,30,40,64,128)},'layer',min(one),max(one),{b:tail(one,b) for b in(10,20,40,64)},'fixed',fixed('SHA2',nm,40),fixed('SHAKE',nm,40),'sign calls',s.k*(3*2**s.a-1)+s.d*(2**s.hp*(16*s.len+2)-1))
  if c=='vec': # vec FAM SET count : M' = 00 06 'pq-slh' msg(32)
    f,nm,cnt=sys.argv[2],sys.argv[3],int(sys.argv[4]); s=S(f,nm); n=s.n; out=[]
    for i in range(cnt):
      x=hashlib.shake_256(b'test %s %s %d'%(f.encode(),nm.encode(),i)).digest(4*n+32); sk,prf,seed,opt,msg=x[:n],x[n:2*n],x[2*n:3*n],x[3*n:4*n],x[4*n:]
      pk=s.keygen(sk,prf,seed); M=b'\0\6pq-slh'+msg; sg=s.sign(sk,prf,pk,M,opt); s.tr=[]; assert s.verify(pk,M,sg); tr=s.tr; s.tr=None
      out.append(dict(sk=(sk+prf+pk).hex(),opt=opt.hex(),pk=pk.hex(),ctx='pq-slh',msg=msg.hex(),sig=sg.hex(),digest=s.hm(sg[:n],seed,pk[n:],M).hex(),steps=sum(k=='F' for k,*_ in tr)-s.k,trace=tr if i==0 else None))
    json.dump(out,open('%s-%s.json'%(f,nm),'w')); print(f,nm,[o['steps'] for o in out])
