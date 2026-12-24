# equations.py: the equations (E1) to (E5) of Appendix B on words, against the verifier of signer.py.
# Every bit but those of vk, m and the signature is defined by one equation, so the model computes them in order and collects the tests that remain.
import sys,os,hashlib,random; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); from signer import *
X=lambda *a:bytes(__import__('functools').reduce(lambda u,v:u^v,t) for t in zip(*a)); mul=lambda b,x:x if b else bytes(len(x)); W=2**64-1
def add(x,y,f,n,sh=0):   # one adder: fields of f bits, n bits of x and of y from offset sh in each field, unused bits tied to 0, sum modulo 2^64
    m=sum((2**n-1)<<j for j in range(0,64,f)); return (x&m)+(y>>sh&m)&W
def checksum(s,y):   # (E4), plain layouts
    w=[~(y>>64*j)&W for j in range(2)]; a=[add(u,u,4,2,2) for u in w]; t=add(*a,4,4); t=add(t,t,8,4,4)
    if s.f==3: u=~(y>>128)&4**(s.v-68)-1; u=add(u,u,4,2,2); t=add(t,add(u,u,8,4,4),8,8)
    for f in(16,32,64): t=add(t,t,f,f//2,f//2)
    return t&255
def fixed_sum(y):   # (E4), layout 2: a queue of fields, the oldest first
    q=[(y>>4*j&3)+(y>>4*j+2&3) for j in range(35)]; ok=True
    for r,c in zip(range(2,8),(16,9,5,2,1,1)):
        for _ in range(c): t=q.pop(0)+q.pop(0); ok&=t<2**(r+2); q.append(t)
    assert ok and len(q)==1; return q[0]==105 and y>>140==0
def pooled(s,A,l,k,y,w):   # (E5)
    rng=lambda i:sum(1<<j for j in range(max(9*i//8-8,0),9*i//8+9)); B=[1]; Y=[]; U=V=0; Z=[]
    for i in range(64):
        h,o=y>>2*i+1&1,y>>2*i&1; u=h*B[i]; v=o*u; t=(1-o)*(B[i]^u); Y.append(t); Z.append((1-h)*(1-o)); U^=u; V^=v; B.append((t^(B[i]^u^t)<<1^(u^v)<<2^v<<3)&rng(i+1))
    chi=U<<1^V<<2; O=[]
    for j in range(72):
        tau=0
        for i in range(1,64): tau^=(i^i-1)*(1 if j>=9*i//8+8 else bin(B[i]&2**(j+1)-1).count('1')&1)
        x=X(mul(chi>>j&1 and j,O[-1] if j else bytes(16)),*[mul((B[i]^Y[i])>>j&1,w[i]) for i in range(max(7*(j//8)-7,0),min(7*(j//8)+15,64))])
        O.append(s.F(A,s.W(0,l,k,0,4*tau+2*(V>>j&1)+((U^V^V<<1)>>j&1)),x))
    return B[64]==1<<72,[X(mul(Z[i],w[i]),*[mul((B[i+1]^Y[i])>>j+1&1,O[j]) for j in range(max(9*(i//8)-8,0),min(9*(i//8)+17,72))]) for i in range(64)]
def met(s,vk,m,g):
    ok=not any(g[32+3*s.L*s.q:s.o]); J,I=s.D(g[:32],vk,m); M=2**s.h-1; k=I&M; A=vk[:32]+le(I>>s.h); p=[s.o]; cn=lambda l:fr(g[32+3*l:35+3*l]) if s.q and l<s.L else 0; hint=g[:32]; f=[]; r=b''
    def nx(n): p[0]+=n; return g[p[0]-n:p[0]]
    def up(x,i,h,w,last=None):   # (E2): Ia + MX = x, Ib + MX = b, MX = s1 (Ia + Ib) = s1 (x + b)
        for j in range(h): b=nx(s.n); mx=mul(i>>j&1,X(x,b)); x=s.F(A,w|j+1<<24|(last if j==h-1 and last is not None else i>>j+1),X(x,mx),X(b,mx))
        return x
    for t,j in enumerate(J): f.append(nx(s.s)); r+=up(s.F(A,s.W(3,0,k,0,t<<s.a|j),f[-1]),t<<s.a|j,s.a,s.W(3,0,k))
    x=s.fk(A,k,r); hint+=z(X(*f),32)
    if s.q: x=s.F(A,s.W(9,0,k,0,cn(0)),x)
    for l in range(s.L):
        k=I>>s.h*l&M; A=vk[:32]+le(I>>s.h*l+s.h); y=fr(s.y(A,l,k,x)); w=[nx(s.s) for _ in range(s.v)]; hint+=x+z(X(*w),32)
        if s.f==1: t,e=pooled(s,A,l,k,y,w); ok&=t
        else:
            if s.f==2: ok&=fixed_sum(y)
            else: y=y&4**(s.v-4)-1|checksum(s,y)<<2*(s.v-4)
            e=[]
            for i in range(s.v):   # (E3)
                h,o=y>>2*i+1&1,y>>2*i&1; q=h&o; c=[w[i]]
                for j in range(3): c.append(s.F(A,s.W(0,l,k,0,i//10<<6|i%10<<2|(2*h+o+j)%4),c[j],n=s.s))
                e.append(X(*[mul(b,u)[:s.n] for b,u in zip((q,h^q,o^q,1^h^o^q),c)]))
        x=up(s.leaf(A,l,k,e),k,s.h,s.W(2,l,0),cn(l+1))
    return ok and x==vk[32:],hint
rg=random.Random(1)
for nm in SETS:
    s=S(nm); r=hashlib.shake_128(b'equations '+nm.encode()).digest(128); vk=s.pub(r[:96]); m=r[96:]; g=s.sign(r[:96],vk,m)[0]; a,h=met(s,vk,m,g); b=s.verify(vk,m,g); same=h==s.hints; n=t=0
    for _ in range(60): u=bytearray(g); j=rg.randrange(8*len(g)); u[j//8]^=1<<j%8; x=met(s,vk,m,bytes(u))[0]; n+=x!=s.verify(vk,m,bytes(u)); t+=x
    ys=[0,256**s.n-1]+[rg.getrandbits(8*s.n)|rg.getrandbits(8*s.n)*rg.randrange(2) for _ in range(20000)]; d=lambda y:s.dg(le(y,s.n))
    e=sum(fixed_sum(y)!=bool(d(y)) if s.f==2 else checksum(s,y)!=sum(x<<2*i for i,x in enumerate(d(y)[-4:])) for y in ys) if s.f!=1 else 0
    print(nm,'met',a,'accepted',b,*(('hints equal',same,len(h)) if s.f==4 else ()),'| 60 flips: met',t,'differ from the verifier',n,'| sums that differ',e,flush=True)
