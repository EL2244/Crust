# signer.py: the byte format of format.txt on a library's TurboSHAKE256; test keys only. K = K1 | K2 | P
from Crypto.Hash import TurboSHAKE256 as TS
le=lambda v,n=8:v.to_bytes(n,'little'); fr=lambda b:int.from_bytes(b,'little'); z=lambda b,n:b.ljust(n,b'\0')
# n, s, v, k, a, ht, L, layout, sh, b1, b4
SETS={'S0':(16,16,68,22,8,5,13,0,40,9,9),'P0':(16,21,68,28,8,5,13,0,40,9,9),'R13':(16,16,64,22,8,5,13,1,40,9,3),'A18':(18,18,70,25,8,5,13,2,40,10,4),'S18':(18,18,76,25,8,5,13,3,40,11,4),
 'S18x11':(18,18,76,23,8,6,11,3,40,11,4),'F21':(16,16,68,34,7,3,21,0,39,9,9),'All20':(20,20,84,28,8,5,13,3,40,13,5),'SE':(32,32,68,28,8,5,13,4,40,17,7)}
xor=lambda l:le(__import__('functools').reduce(lambda a,b:a^fr(b),l,0),32)
class S:
    def __init__(s,nm): s.n,s.s,s.v,s.k,s.a,s.h,s.L,s.f,s.ls,s.b1,s.b4=SETS[nm]; s.c=0; s.q=s.f in(1,2); b=s.k*(s.s+s.a*s.n)+s.L*(s.v*s.s+s.h*s.n); s.o=80 if s.q else 32+-b%16; s.size=s.o+b
    def H(s,d,w,n): s.c+=(len(d)+8)//136; return TS.new(data=d+le(w,7),domain=0x1f).read(n)
    def W(s,ty,l,k,h=0,i=0): return ty<<44|l<<s.ls|k<<32|h<<24|i
    def F(s,A,w,x,y=b'',n=0): return s.H(z(x,32)+A[:32]+z(y,32)+z(A[32:],32) if s.f==4 else A+z(x,24)+A+z(y,24) if s.f else z(x,24)+A+z(y,24)+A,w,n or s.n)
    def ch(s,A,l,k,c,x,a,b):   # signer's steps a..b-1
        for j in range(a,b): x=s.F(A,s.W(0,l,k,0,c<<2|2-j if s.f==1 else c//10<<6|c%10<<2|j),x,n=s.s if j<2 else s.n)
        return x
    def leaf(s,A,l,k,e):
        h=A+le(s.W(1,l,k)); return s.H(z(h,136)+bytes(8).join(b''.join(e[i:i+8]) for i in range(0,64,8)) if s.f==1 else z(h+b''.join(e),136*s.b1-8),1<<44,s.n)
    def fk(s,A,k,r): return s.H(z(A+le(s.W(4,0,k))+r,136*s.b4-8),4<<44,s.n)
    def dg(s,y):   # signer's steps, or None
        v=fr(y); d=[v>>2*i&3 for i in range(s.v if s.q else s.v-4)]
        if not s.q: c=sum(3-x for x in d); return d+[c>>2*i&3 for i in range(4)]
        if s.f==2: return d if sum(d)==105 and v>>140==0 else None
        return [3-x for x in d] if sum(d)==72 and all(abs(sum(d[:i])-9*i//8)<=8 for i in range(64)) else None
    def y(s,A,l,k,x): return s.F(A,s.W(9,l,k),x,n=16) if s.f==4 else x   # layout 4 signs a short digest of the root below
    def sk(s,K,A,w,m,o=0): c=-(-s.s//8)*8; g=128//c; x={j:s.H(z(K[:32]+A[32:],128),w|j,128) for j in range(o//g,(o+m-1)//g+1)}; return [x[i//g][c*(i%g):][:s.s] for i in range(o,o+m)]
    def tree(s,A,L,w,o,i,stop=1):
        p=b''; h=0
        while len(L)>1:
            p+=L[i^1]
            if len(L)==stop: break
            h+=1; o>>=1; i>>=1; L=[s.F(A,w|h<<24|o+j,L[2*j],L[2*j+1]) for j in range(len(L)//2)]
        return L,p
    def lay(s,K,l,t,k):
        A=K[64:]+le(t); L,p=s.tree(A,[s.leaf(A,l,j,[s.ch(A,l,j,c,x,0,3) for c,x in enumerate(s.sk(K,A,s.W(5,l,j),s.v))]) for j in range(1<<s.h)],s.W(2,l,0),0,k,2); return A,lambda c:s.F(A,s.W(2,l,0,s.h,c),*L),p
    def pub(s,K): return K[64:]+s.lay(K,s.L-1,0,0)[1](0)
    def D(s,R,vk,m): d=s.H(z(z(vk,64*(s.f>1))+R+m if s.f else R+vk+m,128),7<<44,64); return [fr(d[:32])>>s.a*t&(1<<s.a)-1 for t in range(s.k)],fr(d[32:])%2**(s.h*s.L)
    def sign(s,K,vk,m):   # padded sigma, reply as the image sends it, tries
        R=s.H(z(K[32:64]+vk[32:]+m,128),8<<44,32); J,I=s.D(R,vk,m); M=(1<<s.h)-1; k=I&M; A=K[64:]+le(I>>s.h); r=g=C=b''; tr=0
        for t,j in enumerate(J): x=s.sk(K,A,s.W(6,0,k),1<<s.a,t<<s.a); L,p=s.tree(A,[s.F(A,s.W(3,0,k,0,t<<s.a|i),u) for i,u in enumerate(x)],s.W(3,0,k),t<<s.a,j); g+=x[j]+p; r+=L[0]
        x=s.fk(A,k,r); y=(lambda c:s.F(A,s.W(9,0,k,0,c),x)) if s.q else lambda c:x; q=g
        for l in range(s.L):
            c=next(c for c in range(1<<24) if s.dg(y(c))); x=y(c); C+=le(c,3); tr+=c+1; k=I>>s.h*l&M; A,y,p=s.lay(K,l,I>>s.h*l+s.h,k); d=s.dg(s.y(A,l,k,x))
            u=[s.ch(A,l,k,i,x,0,d[i]) for i,x in enumerate(s.sk(K,A,s.W(5,l,k),s.v))]; g+=b''.join(z(x,s.s) for x in u)+p; q+=b''.join(u)+p
        C=z(C,48) if s.q else b''; return z(R+C,s.o)+g,R+q+C,tr
    def verify(s,vk,m,g):   # in layout 4 it leaves the hints in s.hints
        if len(g)!=s.size or any(g[32+3*s.L*s.q:s.o]): return False
        J,I=s.D(g[:32],vk,m); M=(1<<s.h)-1; k=I&M; A=vk[:32]+le(I>>s.h); p=[s.o]; cn=lambda l:fr(g[32+3*l:35+3*l]) if s.q and l<s.L else 0
        def nx(n): p[0]+=n; return g[p[0]-n:p[0]]
        def up(x,i,h,w,last=None):
            for j in range(h): b=nx(s.n); x=s.F(A,w|j+1<<24|(last if j==h-1 and last is not None else i>>j+1),*((b,x) if i>>j&1 else (x,b)))
            return x
        f=[g[s.o+t*(s.s+s.a*s.n):][:s.s] for t in range(s.k)]; s.hints=g[:32]+xor(f)
        x=s.fk(A,k,b''.join(up(s.F(A,s.W(3,0,k,0,t<<s.a|j),nx(s.s)),t<<s.a|j,s.a,s.W(3,0,k)) for t,j in enumerate(J)))
        if s.q: x=s.F(A,s.W(9,0,k,0,cn(0)),x)
        for l in range(s.L):
            k=I>>s.h*l&M; A=vk[:32]+le(I>>s.h*l+s.h); d=s.dg(s.y(A,l,k,x))
            if not d: return False
            u=[nx(s.s) for _ in d]; s.hints+=x+xor(u); s.c+=0 if s.f==1 else sum(d)
            x=up(s.leaf(A,l,k,[s.ch(A,l,k,i,u[i],d[i],3)[:s.n] for i in range(s.v)]),k,s.h,s.W(2,l,0),cn(l+1))
        return x==vk[32:]
