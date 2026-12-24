# reference for scheme.txt: big integers, Keccak in Python, tables by decimal arithmetic. Arguments: id (id.h), dither (dither.h), v (test vectors)
import sys, struct, bisect, os
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING
getcontext().prec=220
RHO=[0]*25;x,y=1,0   # FIPS 202, Algorithms 2 and 5
for t in range(24):RHO[x+5*y]=(t+1)*(t+2)//2%64;x,y=y,(2*x+3*y)%5
BIT=[];R=1
for t in range(168):BIT+=[R&1];R=(R<<1^(R>>7)*0x71)&255
RC=[sum(BIT[7*r+j]<<2**j-1 for j in range(7)) for r in range(24)]
rol=lambda v,n:(v<<n|v>>64-n)&2**64-1
def f1600(a):
    for rc in RC:
        c=[a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20] for x in range(5)]
        a=[rol(a[i]^c[(i+4)%5]^rol(c[(i+1)%5],1),RHO[i]) for i in range(25)]
        a=[a[(i+3*(i//5))%5+5*(i%5)] for i in range(25)]
        a=[a[i]^(~a[i-i%5+(i+1)%5]&a[i-i%5+(i+2)%5]) for i in range(25)];a[0]^=rc
    return a
def sponge(m,ds,n):
    m=bytearray(m+bytes([ds]));m+=bytes(-len(m)%136);m[-1]|=128;a=[0]*25
    for i in range(0,len(m),136):
        for j,w in enumerate(struct.unpack('<17Q',m[i:i+136])):a[j]^=w
        a=f1600(a)
    o=struct.pack('<17Q',*a[:17])
    while len(o)<n:a=f1600(a);o+=struct.pack('<17Q',*a[:17])
    return o[:n]
def le(x):
    b=x.to_bytes(max(1,(x.bit_length()+7)//8),'big');return bytes([len(b)])+b
def cshake(x,S,n):
    p=le(136)+le(0)+le(8*len(S))+S;return sponge(p+bytes(-len(p)%136)+x,4,n)
def tables(V,n1,n2):
    rho=[(-D(i*i)/(2*V)).exp()*(2 if i else 1) for i in range(32*int(V**.5))];Z=sum(rho);p=[x/Z for x in rho]
    a=[int((p[i]*2**31).to_integral_value(ROUND_FLOOR)) if i<n1 else 0 for i in range(n2)]
    C1=[sum(a[:i+1]) for i in range(n1)];pe=1-D(C1[-1])/2**31;s=D(0);C2=[]
    for i in range(n2):s+=p[i]-D(a[i])/2**31;C2.append(int((s/pe*2**189).to_integral_value(ROUND_CEILING)))
    return C1,C2
NET=b'dk test';TB={16:tables(16,32,68),2048:tables(2048,256,769)}
tb=b''.join(struct.pack('<%dI'%len(C1),*C1)+b''.join(struct.pack('<3Q',x>>126,x>>63&(2**63-1),x&(2**63-1)) for x in C2) for C1,C2 in(TB[16],TB[2048]))
TAB=cshake(tb,NET+b'/H/dk.tab',32);ID=cshake(TAB+open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'scheme.txt'),'rb').read(),NET+b'/H/dk.id',32)
O=lambda t,x,n:cshake(x,NET+b'/K/'+t+b'/'+ID,n)
def O8(t,x,n):
    s=[O(t,x+bytes([i]),n//8) for i in range(8)];return b''.join(s[i][8*w:8*w+8] for w in range(n//64) for i in range(8))
u32=lambda b:list(struct.unpack('<%dI'%(len(b)//4),b));q=2**32
T=u32(O(b'T',b'',5120));Tu=[x%2**21 for x in T[:1024]];Tv=[x%2**27 for x in T[1024:]]
def chi(V,l,w):
    C1,C2=TB[V];assert len(w)==4*l+384;x=u32(w[:4*l]);y=struct.unpack('<48Q',w[4*l:])
    f=[bisect.bisect_right(C2,(y[j]>>1)<<126|(y[16+j]>>1)<<63|y[32+j]>>1) for j in range(16)]
    m=[bisect.bisect_right(C1,z>>1) for z in x]
    for j,i in enumerate(sorted((i for i in range(l) if m[i]==len(C1)),key=lambda i:(i%16,i))):m[i]=f[j] if j<16 else 0
    return [-m[i] if x[i]&1 else m[i] for i in range(l)]
def wide(l,w):
    z=chi(2048,4*l,w);return [z[i]+16*z[l+i]+256*z[2*l+i]+4096*z[3*l+i] for i in range(l)]
def mul(a,b):
    P=sum((x%q)<<80*i for i,x in enumerate(a))*sum((x%q)<<80*i for i,x in enumerate(b));c=[P>>80*i&(2**80-1) for i in range(512)]
    return [(c[i]-c[i+256])%q for i in range(256)]
dotp=lambda a,b:[sum(t)%q for t in zip(*(mul(x,y) for x,y in zip(a,b)))]
ent=lambda l:[l[j::4] for j in range(4)];lst=lambda e:[e[i%4][i//4] for i in range(1024)]
Rd=lambda B,y,t:[(a+b)%q>>32-B for a,b in zip(y,t)];Lf=lambda B,b,t:[((x<<32-B)+2**(31-B)-y)%q for x,y in zip(b,t)]
pack=lambda B,a:sum(x<<B*i for i,x in enumerate(a)).to_bytes(B*len(a)//8,'little')
def unpack(B,b):
    z=int.from_bytes(b,'little');return [z>>B*i&(2**B-1) for i in range(8*len(b)//B)]
add=lambda a,b:[x+y for x,y in zip(a,b)];xor=lambda a,b:bytes(x^y for x,y in zip(a,b))
key=lambda dk:chi(16,1024,O8(b'S',dk,4480))
def X(a):
    w=u32(O8(b'X',a,20480));return [[w[4*j+k:4096:16] for k in range(4)] for j in range(4)],[x%2**20 for x in w[4096:]]
def addr(dk,d):
    a=d+O(b'sg',dk+d,32);A,t=X(a);s=ent(key(dk));return a+pack(12,Rd(12,add(lst([dotp(A[j],s) for j in range(4)]),wide(1024,O8(b'E',dk+a,16768))),t))
def code(mu):
    b=unpack(1,mu);w=[b[0]]*4;p=1
    for n in(4,8,16,32,64,128):g=b[p:p+n-1];g.append(sum(g)%2);w=[x^y for x,y in zip(w,g)]+g;p+=n-1
    return w
def enc(adr,mu,ad):
    if int.from_bytes(mu,'little')>>247:return None
    A,t=X(adr[:48]);P=mu+ad+adr[:48]+O(b'Hb',adr[48:],32);G=O8(b'Gc',P,25344);r=ent(chi(16,1024,G[:4480]));e=wide(1280,G[4480:])
    u=Rd(11,add(lst([dotp(r,[A[j][k] for j in range(4)]) for k in range(4)]),e[:1024]),Tu)
    v=Rd(5,add(dotp(r,ent(Lf(12,unpack(12,adr[48:]),t))),e[1024:]),Tv);v=[(x+16*y)%32 for x,y in zip(v,code(mu))]
    return pack(11,u)+pack(5,v)+xor(adr[:16],O(b'M',mu+ad,16)),P
def decode(L0):
    L={256:L0}
    for n in(128,64,32,16,8,4):L[n]=[min(abs(a),abs(b))*(-1 if(a<0)!=(b<0) else 1) for a,b in zip(L[2*n][:n],L[2*n][n:])]
    b=[int(sum(L[4])<0)];w=b*4
    for n in(4,8,16,32,64,128):
        y=[L[2*n][n+i]+(-1)**w[i]*L[2*n][i] for i in range(n)];g=[int(x<0) for x in y]
        if sum(g)%2:g[min(range(n),key=lambda i:(abs(y[i]),i))]^=1
        b+=g[:-1];w=[x^z for x,z in zip(w,g)]+g
    return pack(1,b+[0]*9)
def dec(dk,c,ad): # returns the verdict and the inner P before masking
    z=[(a-b+2**31)%q-2**31 for a,b in zip(Lf(5,unpack(5,c[1408:1568]),Tv),dotp(ent(Lf(11,unpack(11,c[:1408]),Tu)),ent(key(dk))))]
    mu=decode([(2**30-abs(x))>>10 for x in z]);c2,P=enc(addr(dk,xor(c[1568:],O(b'M',mu+ad,16))),mu,ad);return int(c2==c),P
def vectors():
    H=lambda b:O(b'Hb',b,32).hex();S=lambda l:H(struct.pack('<%di'%len(l),*l))
    print('id',ID.hex());print('T',Tu[0],Tu[1023],Tv[0],Tv[255])
    for n in range(4):
        z=O(b'K',bytes([n]),144);dk,d,mu,ad,cx=z[:32],z[32:48],z[48:78]+bytes([z[78]&127,0]),z[80:112],z[112:112+32*(n%2)]
        a=addr(dk,d);c,P=enc(a,mu,ad);print('dk',dk.hex());print('mu',mu.hex());print('ad',ad.hex());print('cx',cx.hex());print('addr',a.hex());print('c',c.hex());print('K',O(b'K',P+cx,32).hex())
        for nm,y in(('dec',c),('dec.zero',bytes(1584)),('dec.ones',b'\xff'*1584),('dec.addr',a)):
            ok,Q=dec(dk,y,ad);print(nm,ok,Q.hex())
    for V,l in((16,1024),(2048,4096),(2048,5120)):
        C1,C2=TB[V];w=O8(b'E',bytes([l//1024]),4*l+384)
        for ne in(0,5,16,17,40):
            x=u32(w[:4*l])
            for j in range(ne):x[(j*j*37+j*11)%l]|=2**32-2
            print('chi.esc',V,l,ne,S(chi(V,l,struct.pack('<%dI'%l,*x)+w[4*l:])))
        x=[(C1[i//2%len(C1)]-i%2)*2+i//512%2 for i in range(l)];print('chi.edge1',V,l,S(chi(V,l,struct.pack('<%dI'%l,*x)+w[4*l:])))
        for o in range(3):
            Y=[C2[(len(C2)-1-(j//2)*(len(C2)//8)-o)]-j%2 for j in range(16)];y=[Y[j]>>126 for j in range(16)]+[Y[j]>>63&(2**63-1) for j in range(16)]+[Y[j]&(2**63-1) for j in range(16)]
            print('chi.edge2',V,l,o,*chi(V,l,b'\xfe\xff\xff\xff'*16+bytes(4*l-64)+struct.pack('<48Q',*(2*t+1 for t in y)))[:16])
    for m in(2,3,5,17,1001,2**21):print('decode',m,decode([(i**3//11+i//3)*(9973 if m>2000 else 1)%m-m//2 for i in range(256)]).hex())
if __name__=='__main__':
    import hashlib;assert sponge(b'abc'*99,31,300)==hashlib.shake_256(b'abc'*99).digest(300)
    assert cshake(bytes(range(4)),b'Email Signature',8).hex()=='d008828e2b80ac9d' # SP 800-185 sample 3
    if len(sys.argv)<2:sys.exit('usage: reference.py id | dither | v')
    if sys.argv[1]=='id':print('#define NET "dk test"\nstatic const unsigned char ID[32]={%s};'%','.join(map(str,ID)))
    elif sys.argv[1]=='dither':print('static const u32 TT[1280]={%s};'%','.join(map(str,Tu+Tv)))
    else:vectors()
