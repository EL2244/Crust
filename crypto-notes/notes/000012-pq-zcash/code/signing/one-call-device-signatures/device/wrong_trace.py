# What a reply shows if the trace is spoiled and the device does not check (V1) or the trace. Prints wrong_trace.out.
from rig import *; from reply import *; from faults import *; import random
t,std=23,0
def top(i,n):
  j=2*(i&3)+(0 if i&4 else 8)+n
  for _ in range((i//4-1)//2): j=P[j]
  return 0x8B35>>j&1
def amount(r,ak):
  """The amount by which (V1) fails, divided by the factors of Proposition 5, with eq(rho), the product of the s_b and theta."""
  M=[E(m[0]) if n else 0 for n,m in enumerate(r['msg'])]; c=[m[3] for m in r['msg']]; ta=[power(c[0],2**b) for b in range(6)]; rho,s,th,rr,sg,u,la=c[1:7],c[7:14],c[14],c[15:22],c[22:28],c[28:32],c[32]
  G=0; e=[0]*80; bw=[0]*10
  def plain(G,m,x,w,n): w[:]=[emul(a,x) for a in w]; w[n]^=1; w[n+1]^=x^emul(x,x); return m[0]^emul(x,G^m[1]^emul(x,m[1]))
  for b in range(6): e[2*b],e[2*b+1]=ta[b]^rho[b],ta[b]^emul(rho[b],rho[b]); G^=emul(M[1+b][0],e[2*b])^emul(M[1+b][1],e[2*b+1])
  for b in range(7): G=plain(G,M[7+b],s[b],e,12+2*b)
  a,b=M[14]; tp=[power(th,n) for n in range(7)]; er=eq(rho); e[52:55]=b^th,a^tp[2],1; k=int.from_bytes(ak,'little')
  G^=emul(a,b^th)^emul(tp[2],b)^emul(tp[3],0xA54FF53A3C6EF372BB67AE856A09E667)^emul(tp[4],64<<64|27<<96)^emul(tp[5],k&2**128-1)^emul(tp[6],k>>128)
  for i in range(4,60): G^=emul(emul(prod(s),er[i]),top(i,0)<<30|top(i,1)<<94)
  for b in range(7): G=plain(G,M[15+b],rr[b],e,26+2*b)
  for b in range(6): G^=M[22+b][0]^emul(sg[b],power(M[22+b][0],2**2**b)); e[40+b],e[46+b]=1,sg[b]
  for b in range(4): G=plain(G,M[28+b],u[b],bw,2*b)
  G=M[32][0]^emul(la,G^emul(la,M[32][1])); Y,A,eu=M[33][t+1:t+19],M[33][t+19:],eq(u)
  for c_ in range(10): A.append(emul(reduce(int.__xor__,[emul(eu[l],e[5*l+c_//2]) for l in range(11)]),1<<64*(c_&1)))
  for c_ in range(18): G^=emul(emul(la,A[c_])^(bw[c_-8] if c_>7 else 0),Y[c_])
  return emul(G,power(prod([la]+u+rr),2**128-2)),er,prod(s),tp
# A, B and C as linear forms in the 8,192 trace bits (constants left out)
X=lambda *w:[reduce(int.__xor__,b) for b in zip(*w)]; rot=lambda w,n:w[-n:]+w[:-n]; x=[[[1<<128*i+32*w+l for l in range(32)] for w in range(4)] for i in range(64)]
own=lambda i,k:x[(i&~3)-4+((i+(-k if i&4 else k))&3)]; FORM={}
for i in range(4,60):
  a,b,c,d=X(own(i,0)[0],rot(own(i,0)[2],8)),own(i,1)[3],X(own(i,2)[1],rot(own(i,2)[3],7)),own(i,3)[2]; d1,b1,d2,b2=x[i]; a1,c1,a2,c2=X(d,rot(d1,16)),X(b,rot(b1,12)),X(d1,rot(d2,8)),X(b1,rot(b2,7))
  for n,(z,p,y) in enumerate(((a1,a,b),(c1,c,d1),(a2,a1,b1),(c2,c1,d2))):
    k=X(z,p,y)
    for l in range(32): FORM[i,32*n+l]=(z[l]^y[l],z[l]^p[l],k[l]^k[l+1]) if l<31 else (0,0,k[0])
par=lambda v:bin(v).count('1')&1
def shown(r,ak,flip,trace):
  """Solves for the bits of A and B that the flipped bits multiply. Returns their number, their rank as forms in the trace, and whether the values are right."""
  v,er,s,_=amount(r,ak); U=[]
  for (i,j),(A,B,C) in FORM.items():
    a,b,c=par(A&flip),par(B&flip),par(C&flip)
    if a|b|c: w=emul(emul(er[i],s),1<<j); v^=w*(c^a&b); U+=[(w,B*a^A*b)]*(a|b)
  f,rank=kernels.solver([u[0] for u in U]); sol=f(v)
  if rank<len(U) or sol is None: return len(U),0,None
  return len(U),kernels.solver([u[1] for u in U])[1],all(par(u[1]&trace)==sol>>n&1 for n,u in enumerate(U))
R=random.Random(3); q=[R.randbytes(32) for _ in range(4)]; T=Bench(t,std,q,'-DCHECKS=0','u'); (at,_),=T.at('A.s.x'); pc=T.sym['trace_hash']; ak=kernels.keys(std,q[0],q[1])[2]
print('clean reply: (V1) fails by',amount(read(t,std,ak,q[2],T.clean['out']),ak)[0])
def trace(key):
  s=list(struct.unpack('<8I',key))+[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0,0,64,27]; v=0; M=2**32; ror=lambda w,n:rol(w,32-n)
  for i in range(60):
    p=[4*k+(i+k*(1-i//4%2))%4 for k in range(4)]; a,b,c,d=[s[j] for j in p]; d1,b1=a^rol(d,8),c^rol(b,7)
    if i>3: a=(a+b)%M^top(i,0)<<31; d1=ror(d^a,16); c=(c+d1)%M; b1=ror(b^c,12); a=(a+b1)%M^top(i,1)<<31; d=ror(d1^a,8); c=(c+d)%M; b=ror(b1^c,7); s[p[0]],s[p[1]],s[p[2]],s[p[3]]=a,b,c,d
    v|=(d1|b1<<32|d<<64|b<<96)<<128*i
  return v
true=trace(kernels.keys(std,q[0],q[1])[0])
for name,draw in (('one bit',lambda:1<<R.randrange(32)),('one byte',lambda:R.randrange(1,256)<<8*R.randrange(4)),('two bytes',lambda:R.randrange(1,65536)<<16*R.randrange(2)),('one word',lambda:R.randrange(1,2**32))):
  F=[(R.randrange(16,224),draw()) for _ in range(20)]
  res=T.run([job(*[mem(phase(1,0),pc,0,at+4*w+i,m>>8*i&255) for i in range(4) if m>>8*i&255]) for w,m in F]); S=[shown(read(t,std,ak,q[2],r['out']),ak,m<<32*w,true) for (w,m),r in zip(F,res)]
  print(name,'of the trace changed in all copies: of 20 replies, solved and right',sum(s[2] is True for s in S),'wrong',sum(s[2] is False for s in S),'| independent trace bits shown',sorted(s[1] for s in S if s[2]))
T.close()
