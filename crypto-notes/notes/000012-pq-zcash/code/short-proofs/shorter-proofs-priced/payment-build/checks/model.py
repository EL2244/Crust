# model.py: a separate model of the signers S0, R13 and of the nullifier files; shares no code with the rows
import struct
from Crypto.Hash import TurboSHAKE256 as TS
LE=lambda v,n:v.to_bytes(n,'little'); N=lambda b:int.from_bytes(b,'little'); z=lambda x,j:x+bytes(j-len(x))
class Sg:
    def __init__(s,form,tag=0): s.f=form; s.v=68-4*form; s.b4=(9,3)[form]; s.g=tag<<51
    def h(s,d,w,j): return TS.new(data=d+LE(w|s.g,7),domain=0x1f).read(j)
    def W(s,t,l=0,k=0,h=0,i=0): return t<<44|l<<40|k<<32|h<<24|i
    def C(s,A,w,x,y=b''): return s.h(z(x,24)+A+z(y,24)+A if s.f==0 else A+z(x,24)+A+z(y,24),w,16)
    def T(s,A,w,d,b): return s.h(z(A+LE(w,8)+d,136*b-8),w>>44<<44,16)
    def sec(s,c,A,w,i): return s.h(z(c[:32]+A[32:],128),w|i//8,128)[16*(i%8):][:16]
    def walk(s,A,l,k,i,x,a,b):
        for j in range(a,b): x=s.C(A,s.W(0,l,k,0,64*(i//10)+4*(i%10)+j if s.f==0 else 4*i+2-j),x)
        return x
    def leaf(s,A,l,k,e):
        if s.f==0: return s.T(A,s.W(1,l,k),b''.join(e),9)
        return s.h(z(A+LE(s.W(1,l,k),8),136)+bytes(8).join(b''.join(e[g:g+8]) for g in range(0,64,8)),1<<44,16)
    def dig(s,y):
        d=[N(y)>>2*i&3 for i in range(64)]
        if s.f==0: c=sum(3-x for x in d); return d+[c>>2*j&3 for j in range(4)],True
        return [3-x for x in d],sum(d)==72 and all(abs(sum(d[:i])-9*i//8)<=8 for i in range(64))
    def tree(s,c,l,t):
        A=c[64:]+LE(t,8); L=[[s.leaf(A,l,k,[s.walk(A,l,k,i,s.sec(c,A,s.W(5,l,k),i),0,3) for i in range(s.v)]) for k in range(32)]]
        for j in range(1,5): L.append([s.C(A,s.W(2,l,0,j,q),L[-1][2*q],L[-1][2*q+1]) for q in range(32>>j)])
        return A,L,lambda n:s.C(A,s.W(2,l,0,5,n),*L[4])
    def pub(s,c): return c[64:]+s.tree(c,12,0)[2](0)
    def D(s,R,vk,m): D=s.h(z(R+vk+m if s.f==0 else vk+R+m,128),7<<44,64); return D,N(D[32:])%2**65
    def sign(s,c,vk,m,pick=None,dg=None):      # pick(l, y): counter rule; dg(l, d): digits the signer really walks (cheats)
        R=s.h(z(c[32:64]+vk[32:]+m,128),8<<44,32); D,I=s.D(R,vk,m); k=I&31; A=c[64:]+LE(I>>5,8); o=b''; r=b''
        for t in range(22):
            sk=[s.sec(c,A,s.W(6,0,k),t<<8|j) for j in range(256)]; L=[s.C(A,s.W(3,0,k,0,t<<8|j),sk[j]) for j in range(256)]; J=D[t]; o+=sk[J]
            for j in range(1,9): o+=L[J>>j-1^1]; L=[s.C(A,s.W(3,0,k,j,(t<<8>>j)+q),L[2*q],L[2*q+1]) for q in range(256>>j)]
            r+=L[0]
        key=s.T(A,s.W(4,0,k),r,s.b4); y=(lambda n:key) if s.f==0 else (lambda n,A=A,k=k:s.C(A,s.W(9,0,k,0,n),key)); cs=b''
        for l in range(13):
            n=0
            if s.f:
                while not (pick(l,y(n),n) if pick else s.dig(y(n))[1]): n+=1
                cs+=LE(n,3)
            d=s.dig(y(n))[0]; d=dg(l,d) if dg else d; k=I>>5*l&31
            if (l,I>>5*l+5) not in TC: TC[l,I>>5*l+5]=s.tree(c,l,I>>5*l+5)
            A,L,y=TC[l,I>>5*l+5]; o+=b''.join(s.walk(A,l,k,i,s.sec(c,A,s.W(5,l,k),i),0,d[i]) for i in range(s.v))+b''.join(L[j][k>>j^1] for j in range(5))
        return R+(cs+bytes(9))*s.f+o
    def ver(s,vk,m,w):
        if len(w)!=(18384,17600)[s.f]: return False
        R=w[:32]; p=32; cs=[0]*14
        if s.f:
            cs=[N(w[32+3*l:35+3*l]) for l in range(13)]+[0]; p=80
            if any(w[71:80]): return False
        D,I=s.D(R,vk,m); k=I&31; A=vk[:32]+LE(I>>5,8); r=b''
        for t in range(22):
            q=t<<8|D[t]; x=s.C(A,s.W(3,0,k,0,q),w[p:p+16]); p+=16
            for j in range(1,9): b=w[p:p+16]; p+=16; x=s.C(A,s.W(3,0,k,j,q>>j),*((b,x) if q>>j-1&1 else (x,b)))
            r+=x
        y=s.T(A,s.W(4,0,k),r,s.b4)
        if s.f: y=s.C(A,s.W(9,0,k,0,cs[0]),y)
        for l in range(13):
            d,ok=s.dig(y)
            if not ok: return False
            k=I>>5*l&31; A=vk[:32]+LE(I>>5*l+5,8); y=s.leaf(A,l,k,[s.walk(A,l,k,i,w[p+16*i:p+16*i+16],d[i],3) for i in range(s.v)]); p+=16*s.v
            for j in range(1,6): b=w[p:p+16]; p+=16; y=s.C(A,s.W(2,l,0,j,k>>j if j<5 else cs[l+1]),*((b,y) if k>>j-1&1 else (y,b)))
        return y==vk[32:]
TC={}
M=2**64-1; rol=lambda x,r:(x<<r|x>>64-r)&M if r else x
RC=[0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008]
RO={(0,0):0}; x,y=1,0
for t in range(24): RO[x,y]=(t+1)*(t+2)//2%64; x,y=y,(2*x+3*y)%5
def p12(b):
    a=list(struct.unpack('<25Q',b))
    for rc in RC:
        c=[a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20] for x in range(5)]; B=[0]*25
        for x in range(5):
            d=c[x-1]^rol(c[(x+1)%5],1)
            for y in range(5): B[y+5*((2*x+3*y)%5)]=rol(a[x+5*y]^d,RO[x,y])
        a=[B[i]^(~B[i-i%5+(i+1)%5]&B[i-i%5+(i+2)%5]&M) for i in range(25)]; a[0]^=rc
    return struct.pack('<25Q',*a)
PAD=lambda t,w:w|t<<51|0x9f<<56
def dig3(j,n): return sum(j//3**i%3<<2*i for i in range(n))
def call(T,data,t,w): return N(p12(data+LE(N(T[:8])^PAD(t,w),8)+T[8:]))%2**341      # first 341 bits
def pack(c): return b''.join(LE(v%2**320,40) for v in c)+LE(sum((v>>320)<<21*i for i,v in enumerate(c)),8)
def unpack(d,i): return N(d[40*i:40*i+40])|(N(d[120:])>>21*i&2**21-1)<<320
def read3(rec,star,lv,name,gap,idx,x,leaf,nodes,X=337,L=12):      # verifier of one read at arity 3; nodes = the 128 B blocks as hashed, child put in
    r=rec if lv else star; k=[N(leaf[32*i:32*i+32]) for i in range(4)]
    if gap>2 or not k[gap]<name<k[gap+1] or x>=min(X,N(r[72:80])): return False
    I=idx|dig3(x,6)<<2*L; v=call(r[:72],leaf,24,I)
    for l in range(1,L+1):
        g=I>>2*l-2&3
        if g>2: return False
        c=[unpack(nodes[l-1],i) for i in range(3)]; c[g]=v; d=pack(c); d=d[:127]+bytes([d[127]|nodes[l-1][127]&128]); v=call(r[:72],d,25,I>>2*l|l<<40)
    return v==N(r[80+48*x:128+48*x])
hh=lambda t,a,w=0:TS.new(data=z(a,128)+LE(w|t<<51,7),domain=0x1f).read(64)
def read2(rec,star,lv,name,gap,idx,x,leaf,nodes,X=342,L=19):      # no key
    r=rec if lv else star; x=x if lv else 0; k=[N(leaf[32*i:32*i+32]) for i in range(4)]
    if gap>2 or not k[gap]<name<k[gap+1] or x>=min(X,N(r[72:80])): return False
    v=hh(24,leaf)
    for l in range(L): v=hh(25,nodes[l]+v if idx>>l&1 else v+nodes[l],l+1)
    return v==r[80+64*x:144+64*x]
def file3(names,key,x0=0,X=337,L=12):      # whole tree under tops x0.. (lower tops: filler)
    T=p12(z(key,128)+LE(PAD(31,0),8)+bytes(64))[128:]; k=[0]+sorted(names)+[2**256-1]*3; o=x0*3**L; lf=lambda j:b''.join(LE(v,32) for v in k[3*j:3*j+4]); pl=lambda l,j:dig3(j,L+6-l)
    V={o+j:call(T,lf(j),24,pl(0,o+j)) for j in range(-(-(len(names)+1)//3))}; D=[]
    for l in range(1,L+1):
        d={p:pack([V[3*p+i] if 3*p+i in V else call(T,bytes(128),25 if l>1 else 24,pl(l-1,3*p+i)|l-1<<40|1<<48) for i in range(3)]) for p in {j//3 for j in V}}; D.append(d); V={p:call(T,v,25,pl(l,p)|l<<40) for p,v in d.items()}
    n=max(V)+1; R=z(T+LE(n,8)+b''.join(LE(V.get(x,x+1),48) for x in range(n)),80+48*X)+z(key[:64],64)
    def rd(y,lv): g=max(i for i in range(len(k)) if k[i]<y); j=o+g//3; return struct.pack('<4I',lv,g%3,pl(0,j)%4**L,j//3**L)+lf(g//3)+b''.join(D[l][j//3**(l+1)] for l in range(L))
    return R,rd
