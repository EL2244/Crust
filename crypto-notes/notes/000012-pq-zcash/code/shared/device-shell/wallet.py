# The host's side: keys, addresses, plans and the bytes of the ten requests. It follows the specification, but draws its random words freely.
import os,struct,hashlib,random,ctypes,subprocess as sp
from blake3 import blake3
HERE=os.path.dirname(os.path.abspath(__file__)); NET=BRANCH=ALG=1; VER,G,TX,KL=2,8,2,49; Z=bytes(32); M64=2**64-1
n=lambda x,k=32:(x%256**k).to_bytes(k,'little'); I=lambda b:int.from_bytes(b,'little'); limbs=lambda *l:b''.join(n(x,8) for x in l).ljust(32,b'\0')
W=lambda x:x if isinstance(x,bytes) else n(x)
block=lambda mode,t,chain:b'pq-hash\0'+struct.pack('<3Q',mode,t,NET)+chain
CHAINID=blake3(block(2,0,Z)+limbs(0,12,25,32)+limbs(2100000000000000)).digest()
H=lambda t,*x:blake3(block(0,t,CHAINID)+b''.join(map(W,x))).digest()
T=lambda t,*x:hashlib.sha256(n(t)+n(NET)+b''.join(map(W,x))).digest()      # the transparent pool's hash
L=lambda t,*x:T(216+t,*x)
xor=lambda a,b:bytes(x^y for x,y in zip(a,b))
def root(t,d,l,h=H): return Z if not l else l[0] if d==0 else h(t,root(t,d-1,l[:1<<d-1]),root(t,d-1,l[1<<d-1:]))
tree=lambda t,l:root(t,max(len(l)-1,0).bit_length(),l)
cut=lambda b:[b[i:i+32] for i in range(0,len(b),32)]
_k=None
def kem(op,a,b,k):
  global _k
  if not _k:
    so=os.path.abspath('build/mlkem.%d.so'%os.getpid()); os.makedirs('build',exist_ok=True); sp.check_call(['gcc','-O2','-w','-shared','-fPIC',HERE+'/../../delivery/trial-decapsulation/mlkem_plain.c','-o',so]); _k=ctypes.CDLL(so); os.remove(so)
  o=ctypes.create_string_buffer(k); _k.kem(op,a,ctypes.c_long(len(a)),b,ctypes.c_long(len(b)),o); return o.raw
kem_ek=lambda d,z:kem(0,d+z,b'',1568)
def encaps(ek,m): o=kem(1,ek,m,1600); return o[:1568],o[1568:]
par=lambda v=VER:limbs(v,G,TX,KL); mkey=lambda k,role,*x,v=VER:H(240,k,par(v),role,*x); pad=lambda role,i,*k:H(247,*k,role+8*i)
idx=lambda x,inner=0,v=VER:I(x)%2**120+(v+128*inner<<120)
class Address:
  def __init__(s,j,pk,tau,ek): s.j,s.pk,s.tau,s.ek=j,pk,tau,ek; s.he=H(241,ek); s.hr=H(242,s.he,pk,tau); s.fp=H(243,par(),j,pk,s.hr)
  def string(s): return n(s.j,16)+s.fp[:16]+s.pk+s.tau+s.ek
class Account:
  def __init__(s,card,avk,vr): s.card,s.avk,s.vr=card,avk,vr; s.ik,s.ovk,s.chg=(mkey(vr,a,0) for a in range(3))
  def beta(s,j): return H(31,s.vr,1,j)
  def pk(s,j): return H(3,H(1,s.avk,s.beta(j)),H(2,H(31,s.vr,2,j)))
  def address(s,j): i=I(mkey(s.ik,5,j))%G; pk=s.pk(j); return Address(j,pk,mkey(s.ik,11,j,pk),kem_ek(mkey(s.ik,3,i),mkey(s.ik,4,i)))
  def own_address(s,y): c=[H(249,s.chg,y,b) for b in range(4)]; j=idx(c[0],1); return Address(j,s.pk(j),c[3],kem_ek(c[1],c[2]))
  def kappa(s,d): c=mkey(s.vr,2,0,v=1); return H(4,mkey(c,8,d,v=1),s.pk(idx(mkey(c,7,d,v=1),1,1)))
class Note:
  def __init__(s,pk,psi,rcm,v): s.pk,s.psi,s.rcm,s.v=pk,psi,rcm,v
  cm=property(lambda s:H(5,H(4,s.rcm,s.pk),s.psi,s.v))
class Payee:
  def __init__(s,a,v,text,r,own=0): s.a,s.v,s.text,s.r,s.own=a,v,text.ljust(32*TX,b'\0'),r,own
  def note(s,psi): return Note(s.a.pk,psi,H(36,H(244,s.r,s.a.fp,s.v,H(248,s.text),s.a.hr),psi),s.v)
  def wire(s): return n(s.own)+s.r+s.text+s.a.string()
  def entry(s,ovk,cm,p):
    a=s.a; ct,K=encaps(a.ek,H(245,ovk,a.fp,cm,p)); h=H(246,ct); k=H(247,K,a.he,h,5); box=[n(s.v+(a.j<<64)+(p<<192))]+cut(s.text)
    return xor(n(a.j+(p<<128)),pad(0,0,k))+xor(s.r,pad(6,0,k,cm))+xor(k,pad(1,0,ovk,h))+xor(a.pk,pad(7,0,k,cm))+xor(a.hr,pad(2,0,ovk,h,cm))+b''.join(xor(x,pad(3,i,s.r,h)) for i,x in enumerate(box))+ct
class Group:
  def __init__(s,acts,betas,zeta,rho,sigma,last,owed,fee): s.acts,s.betas,s.zeta,s.rho,s.sigma,s.last,s.owed,s.fee=acts,betas,zeta,rho,sigma,last,owed,fee   # acts: [kind, note, theta]
  def cell(s,au,lo,hi):
    al=[H(10 if k else 11,th,x.cm) for k,x,th in s.acts]; al+=[Z]*(4-len(al))+[H(12,H(4,s.fee[1],s.fee[0]),limbs(*s.fee[2:])) if s.fee else Z]
    return H(16,H(13,H(30,s.zeta,limbs(lo,hi)),*[H(1,au,b) for b in s.betas]),H(15,H(14,*al),s.rho,limbs(s.sigma,s.owed,s.last)))
  def wire(s): return s.zeta+s.rho+n(s.sigma,8)+n(s.last,8)+bytes([s.owed,bool(s.fee)])+(s.fee[0]+s.fee[1]+n(s.fee[2],8)+n(s.fee[3],8) if s.fee else b'')+bytes([len(s.betas)])+b''.join(s.betas)+\
    bytes([len(s.acts)])+b''.join(bytes([k])+x.pk+x.psi+x.rcm+n(x.v,8)+th for k,x,th in s.acts)
class Terms:
  def __init__(s,ver,th,th2,ab,keys): s.ver,s.th,s.th2,s.ab,s.keys=ver,th,th2,ab,keys
  less=property(lambda s:[s.ver,s.th,s.th2,s.ab,len(s.keys)]); lz=property(lambda s:L(19,*s.less,*s.keys))
  def wire(s): return struct.pack('<4QB',*s.less)+b''.join(s.keys)
  def address(s,vr,d):
    r=H(31,vr,7,0); ws=[L(4,1,k) for k in s.keys]+([] if len(s.keys)==1 else [L(4,255,L(89,r))])
    tr=lambda l:l[0] if len(l)==1 else L(5,tr(l[:len(l)+1>>1]),tr(l[len(l)+1>>1:])); kr=tr(ws); s.leaves=[L(2,s.th,kr,0)]+([L(2,s.th2,kr,s.ab)] if s.th2 else [])
    rho=L(3,*s.leaves) if s.th2 else s.leaves[0]; return L(1,rho,L(85,L(90,r,s.ver),d,rho))
opt=lambda x:b'\1'+x.wire() if x else b'\0'
class Section:
  def __init__(s,vin,exp,ids,outs,memo=b'',terms=None,ks=(),rnd=bytes(16)): s.vin,s.exp,s.ids,s.outs,s.memo,s.terms,s.ks,s.rnd=vin,exp,ids,outs,memo,terms,list(ks),rnd; s.mw=None   # outs: [kind, v, d, w]
  memo_word=property(lambda s:s.mw or (T(256,len(s.memo),*[x.ljust(32,b'\0') for x in cut(s.memo)]) if s.memo else Z))
  x=property(lambda s:L(8,s.vin,L(7,*s.ids),L(7,*[L(6,*o) for o in s.outs]))); dig=property(lambda s:L(15,L(9,0,0,s.exp,s.memo_word,s.x)))
  def message(s,m,vbal,leaf): return L(11,L(9,max(vbal,0),max(-vbal,0),s.exp,L(16,BRANCH,s.memo_word,m),s.x),leaf)
  def wire(s): return n(s.vin,8)+n(s.exp,4)+s.memo_word+n(len(s.ids),2)+b''.join(s.ids)+n(len(s.outs),2)+b''.join(n(k,1)+n(v,8)+n(d,12)+w for k,v,d,w in s.outs)+\
    n(len(s.memo),2)+s.memo+opt(s.terms)+bytes([len(s.ks)]+s.ks)+s.rnd
class Plan:
  """ins: [(index, note)]; payees; the change; fee note w with its cap. close() makes descriptors and memo; the fields may be altered before or after."""
  def __init__(s,acct,R,ins,payees,change,w,cap,vbal=0,till=0,last=M64,section=None,groups=0,temp=None,aux=b'',proof=None):
    r=lambda:R.randbytes(32); s.R,s.acct,s.payees,s.vbal,s.till,s.section,s.temp,s.aux,s.proof,s.change,s.lo,s.branch=R,acct,payees,vbal,till,section,temp,aux,proof,change,0,BRANCH
    s.j=idx(r(),1); c=max(len(payees),-(-(len(ins)+len(payees)+1)//4),groups); psi=r(); pk=acct.pk(s.j); s.paid={}
    acts=[([1,x,r()],acct.beta(j)) for j,x in ins]+[([0,Note(pk,psi,H(36,mkey(acct.chg,6,s.j+(change<<128)),psi),change),r()],r())]
    for y in payees: x=y.note(r()); s.paid[id(x)]=y; acts.append(([0,x,r()],r()))
    acts+=[([0,Note(Z,r(),r(),0),r()],r()) for _ in range(4*c-len(acts))]; R.shuffle(acts); rho=r()
    s.groups=[Group([a for a,_ in acts[4*i:4*i+4]],[b for _,b in acts[4*i:4*i+4]],r(),rho,R.getrandbits(64),last,0,[pk,r(),w,cap] if i==c-1 else None) for i in range(c)]
    s.n=4*c; s.id=section.ids[0] if section and section.ids else Z; s.lane=section.dig if section else Z
  def close(s,memo=True):
    c=len(s.groups); s.cells=[g.cell(s.temp or s.acct.avk,s.lo,s.lo+c) for g in s.groups]; a=s.acct; A=s.cells[-1]; f=s.groups[-1].fee or [Z,Z,0,0]
    es=[s.paid[id(x)].entry(a.ovk,x.cm,4*(s.lo+i)+k) for i,g in enumerate(s.groups) for k,(_,x,_) in enumerate(g.acts) if id(x) in s.paid]
    es+=[s.R.randbytes(32*(6+TX))+encaps(kem_ek(s.R.randbytes(32),Z),s.R.randbytes(32))[0] for _ in range(c-len(es))]; es.sort(key=lambda e:I(H(246,e[32*(6+TX):])))
    s.memo=[par(),xor(f[1],pad(4,0,a.chg,A)),xor(n(f[2]+(s.j<<64)+(s.change<<192)),pad(4,1,a.chg,A))]+cut(b''.join(es)); return s
  def txid(s): return H(21,limbs(s.n,s.vbal,s.branch,s.till),limbs(len(s.cells),len(s.memo)),s.id,s.lane,tree(38,[H(22,*s.memo[i:i+8]) for i in range(0,len(s.memo),8)]),tree(37,s.cells))
  def msg(s): return H(26,s.cells[0],s.txid(),0,s.cells[-1]) if s.proof else H(20,s.txid(),limbs(s.lo,s.lo+len(s.groups)))
  def request(s):
    hd=n(s.n,2)+bytes([(s.till!=0)+2*(s.id!=Z)+4*(s.lane!=Z)])+n(s.vbal,8)+n(s.branch,4)+n(s.till,4)*(s.till!=0)+s.id*(s.id!=Z)+s.lane*(s.lane!=Z)+b''.join(s.cells)+n(len(s.memo),2)+b''.join(s.memo)
    return ask(0,s.acct.card,hd+n(s.lo,2)+n(len(s.groups),2)+(b'\1'+s.temp if s.temp else b'\0')+bytes([len(s.payees)])+b''.join(y.wire() for y in s.payees)+
      b''.join(g.wire() for g in s.groups)+opt(s.section)+(s.proof or b'')+n(len(s.aux),2)+s.aux)
ask=lambda kind,*x:bytes([kind])+n(BRANCH,4)+b''.join(x)
ask_single=lambda i:ask(8,n(i,2))
def stranger(R): return Account(b'',R.randbytes(32),R.randbytes(32))
def coin(acct,R,v): j=idx(R.randbytes(32)); return j,Note(acct.pk(j),R.randbytes(32),R.randbytes(32),v)
def default_payment(acct,k=0,aux=b'',proof=None):
  """One full group: two inputs, one payee, the change; an expiry. proof: cid, a', nu for a proving device."""
  R=random.Random(k); y=Payee(stranger(R).address(idx(R.randbytes(32))),70000,b'invoice 17',R.randbytes(32))
  return Plan(acct,R,[coin(acct,R,60000),coin(acct,R,50000)],[y],39000,1000,1000,till=1056,aux=aux,proof=proof).close()
