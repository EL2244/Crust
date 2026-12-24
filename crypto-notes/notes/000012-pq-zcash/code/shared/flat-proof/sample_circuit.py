#!/usr/bin/env python3
# sample_circuit.py depth id rank count circuit.bin witnesses.bin [seed [same]] : a small circuit file and count witnesses (same: all of one statement).
# Statement: four Merkle paths of the given depth; their roots hash to the public words x_1..x_4. Each leaf holds a
# 64-bit sum without overflow, and a running product over GF(2^64)[Y]/(Y^3+Y+1) along each path keys a closing call.
# With WIDE=1 in the environment, each step of a path has seven more words, which enter the running product: two free words of its key, and five products.
# File: 8 header words (id, 0, blocks, words a block, lg copies, single blocks, 1, blocks), then 32 sections of rows that
# repeat over the copies and 32 of single rows. Sections 0-2: a b = c; 3: linear; 8, 16-23, 24-31: c = sum a_i b_i; the others are empty.
# An entry is (block << 8 | word, three coefficients). A witness lists the words of every block, from the counter on.
import os,sys,random,array
T,LF,M,K,CUR,OUT,X,Y,C,CO,AND,BIT,ACC=166,167,168,176,180,184,188,189,190,191,192,193,194
WIDE=bool(os.environ.get('WIDE')); FREE,PROD,PART=K,197,X
NW,CP,TB,m32,m64=32+2*WIDE,4,4,2**32-1,2**64-1
IV=[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19]; IK=[IV[i]|IV[i+1]<<32 for i in(0,2,4,6)]
FL=64|1<<56; LO,HI=3<<59,3<<61   # block length and IV bit; selectors: the current digest is the low or the high half of the message
def compress(k,m,lf):
    sp=lambda z:[x>>s&m32 for x in z for s in(0,32)]; m=sp(m); v=sp(k)+[x*(lf>>56&1) for x in IV[:4]]+[0,0,lf&255,lf>>32&255]; ro=lambda x,n:(x>>n|x<<32-n)&m32
    for r in range(7):
        for i,(a,b,c,d) in enumerate([(0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14)]):
            for w,p,q in(m[2*i],16,12),(m[2*i+1],8,7): v[a]=v[a]+v[b]+w&m32; v[d]=ro(v[d]^v[a],p); v[c]=v[c]+v[d]&m32; v[b]=ro(v[b]^v[c],q)
        m=[m[i] for i in(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
    return [v[i]^v[i+8]|(v[i+1]^v[i+9])<<32 for i in(0,2,4,6)]
def mul(a,b):
    r=0
    while b: t=b&-b; r^=a*t; b^=t
    while r>>64: h=r>>64; r=r&m64^h^h<<1^h<<3^h<<4
    return r
def mul3(a,b):
    r=[0]*3
    for i in range(3):
        for j in range(3):
            for t in((0,),(1,),(2,),(0,1),(1,2))[i+j]: r[t]^=mul(a[i],b[j])
    return r
def circuit(d,id):
    S=[[] for _ in range(64)]; E=[[],[]]; w=lambda b,x:b<<8|x; vec=lambda b,x:[(w(b,x+j),*[int(i==j) for i in range(3)]) for j in range(3)]
    def fix(t,b,lf,key=4):
        E[t].append([(w(b,T),1)]); E[t]+=[[(w(b,K+i),1),(M,IK[i])] for i in range(4-key,4)]
        if lf: E[t].append([(w(b,LF),1),(M,lf)])
    B=lambda i:TB+CP*i; fix(0,B(0),FL); E[0]+=[[(w(B(0),x),1) for x in(M,X,Y,C)],[(w(B(0),CO),1)]]
    for i in range(1,d+1):
        b=B(i); fix(0,b,0,4-2*WIDE); E[0].append([(w(b,LF),1),(M,FL|LO|4<<32),(w(b,BIT),LO^HI)]); E[0]+=[[(w(b,CUR+j),1),(w(B(i-1),OUT+j),1)] for j in range(4)]
        for s in range(3): S[s].append([(w(b,BIT),1,0,0)])
        R={8:vec(b,ACC),16:vec(B(i-1),ACC if i>1 else M+1),24:vec(b,M),17:vec(b,M+1),25:vec(b,M+4)}
        if WIDE:
            R.update({18:vec(b,FREE)[:2],26:vec(b,PROD),19:vec(b,PART)[:2],27:vec(b,M+5)})
            for s in range(3): S[s]+=[(vec(b,M),vec(b,M+4),vec(b,PROD))[s],([(w(b,BIT),1,0,0)],vec(b,M)[:2],vec(b,PART)[:2])[s]]
        for s in[8,*range(16,32)]: S[s].append(R.get(s,[]))
    b=B(d+1); fix(0,b,FL|16<<32,0); E[0]+=[[(w(b,K+j),1),(w(B(d),ACC+j),1)] for j in range(3)]+[[(w(b,K+3),1)]]+[[(w(b,M+j),1),(w(B(d),OUT+j),1)] for j in range(4)]+[[(w(b,M+j),1)] for j in range(4,8)]
    for u in 1,2,3: fix(1,u,FL|4<<32); E[1]+=[[(w(u,M+j),1),(w(b+2*u-2+j//4 if u<3 else 1+j//4,OUT+j%4),1)] for j in range(8)]
    E[1]+=[[(w(3,OUT+j),1),(M+1+j,1)] for j in range(4)]
    for t in 0,1: S[32*t+3]=[[(x,*[c*(i==j) for i in range(3)]) for j,q in enumerate(E[t][r:r+3]) for x,c in q] for r in range(0,len(E[t]),3)]
    o=array.array('Q',[id,0,B(d+2),NW,2,TB,1,B(d+2)])
    for R in S:
        o.extend([len(R),sum(map(len,R))]); c=0
        for r in R: c+=len(r); o.append(c)
        for r in R:
            for e in r: o.extend(e)
    return o
def witness(d,id,rank,g,k=0):
    W=[[0]*NW for _ in range(TB+CP*(d+2))]; r=lambda n:[g.getrandbits(64) for _ in range(n)]
    def call(b,lf,m,k=IK): z=W[b]; z[LF-T]=lf; z[M-T:K-T]=m; z[K-T:CUR-T]=k; z[OUT-T:X-T]=o=compress(k,m,lf); return o
    top=[]
    for y in range(CP):
        p,q=g.getrandbits(63),g.getrandbits(63); p,q=p-(p>>1)*k//9,q+(p>>1)*k//9; W[TB+y][X-T:BIT-T]=[p,q,p+q^p^q,0,p&q]; m=[p+q]+r(7); h=call(TB+y,FL,m); a=m[1:4]
        for i in range(1,d+1):
            b=TB+CP*i+y; t=g.getrandbits(1); m=r(4)+h if t else h+r(4); a=[u^v for u,v in zip(mul3(a,m[:3]),mul3(m[1:4],m[4:7]))]
            if WIDE: u,p,q=r(2)+[0],mul3(m[:3],m[4:7]),[t*m[0],t*m[1],0]; s=q[0]+q[1]; W[b][PROD-T:]=p; W[b][X-T:BIT-T]=q[:2]+[(s^q[0]^q[1])&m64,s>>64,q[0]&q[1]]; a=[x^y^z for x,y,z in zip(a,mul3(u,p),mul3(q,m[5:8]))]
            W[b][CUR-T:OUT-T]=h; W[b][BIT-T:ACC-T+3]=[t]+a; h=call(b,FL|4<<32|(HI if t else LO),m,u[:2]+IK[2:] if WIDE else IK)
        top+=call(TB+CP*(d+1)+y,FL|16<<32,h+[0]*4,a+[0])
    W[0][M-T:K-T]=[1,*call(3,FL|4<<32,call(1,FL|4<<32,top[:8])+call(2,FL|4<<32,top[8:])),id,rank,0]
    if WIDE: W[0][OUT-T:X-T]=compress([0]*4,W[0][M-T:K-T],0)   # for provers that also run the call of block 0
    return array.array('Q',[x for z in W for x in z])
if __name__=='__main__':
    a=sys.argv; d,id,rank,n=map(int,a[1:5]); g=random.Random(int(a[7]) if a[7:] else 1)
    open(a[5],'wb').write(circuit(d,id).tobytes()); open(a[6],'wb').write(b''.join((witness(d,id,rank,random.Random(int(a[7])),i%9) if a[8:] else witness(d,id,rank,g)).tobytes() for i in range(n)))
