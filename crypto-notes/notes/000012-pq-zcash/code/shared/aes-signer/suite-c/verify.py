#!/usr/bin/env python3
# Pure-Python verifier for relation S; slow and literal. usage: verify.py vec.json [relation.json]
import sys,json,struct
M=2**64-1
def km(a,b):
    r=0
    while b:
        t=b&-b; r^=a*t; b^=t
    h=r>>64; h^=h>>63^h>>61^h>>60
    return (r^h^h<<1^h<<3^h<<4)&M
def lm(x,y):
    p=km(x[0],y[0]);q=km(x[1],y[1]);return (p^km(q,1<<61),km(x[0]^x[1],y[0]^y[1])^p)
def la(*v):
    a=b=0
    for x in v:a^=x[0];b^=x[1]
    return (a,b)
def ls(x,s):return (km(x[0],s),km(x[1],s))
def fr(x,j):
    for _ in range(j):x=lm(x,x)
    return x
RT=[]
def rt(x,s):                                  # phi^(-2^s), by images of the 128 basis bits
    v=x[0]|x[1]<<64;r=0;i=0
    while v:
        if v&1:r^=RT[s][i]
        v>>=1;i+=1
    return (r&M,r>>64)
rX,rz=fr((2,0),127),fr((0,1),127)
for s in range(6):
    p=[(1,0)]
    for i in range(63):p.append(lm(p[-1],rX))
    RT.append([a|b<<64 for a,b in p+[lm(q,rz) for q in p]]);rX,rz=rt(rX,s),rt(rz,s)
def linv(x):
    r=(1,0)
    for _ in range(127):x=lm(x,x);r=lm(r,x)
    return r
def em(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a=(a<<1^(0x11b if a>>7 else 0))
    return r
def efr(a,j):
    for _ in range(j):a=em(a,a)
    return a
CB=[1,0x19c9369f278adc02,0xa181e7d66f5ff794,0x5db84357ce785d08,0xb973d466f5c9d0ca,0x521ac889831a075e,0x033ce8beddc8a656,0xb5846c4e07b91010,0x4087b8cbb37a32ec,0x00d0d3888c0ae17c,0xafd5ac70237f2222,0xe3f5af99cc3aaaf8]
DUAL=[0xffd05360cda3868e,0x556a8188d5f5cef4,0xaa99cb8255591ff6,0x00072d9870d045d4,0x55564122d34aaa09,0x001a15654e160b88,0x00003600e7a8d415,0x5552e0580d53e13a]
assert all(km(CB[i],CB[i])^CB[i]==CB[i-1] for i in range(1,12))
def span(B,p):
    x=0
    for i,b in enumerate(B):
        if p>>i&1:x^=b
    return x
pt=lambda p:span(CB,p)
gp=[1]
for i in range(7):gp.append(km(gp[-1],CB[6]))
IO=[span(gp,a) for a in range(256)];W=CB[8];LC=[0x05,0xfe,0x7f,0x5a,0x78,0x59,0xdb,0x6e]
D1=[km(W,IO[c]) for c in LC];D2=[IO[efr(LC[(j+1)%8],7)]^km(W,IO[efr(LC[j-1],1)]) for j in range(8)]
FMT=[0]
def h(tag,e,i,f,key,blk):                     # 8 output words
    a=14<<54|tag<<48|e<<40|i<<32|FMT[0]<<24|f;k=struct.unpack('<8I',struct.pack('<4Q',*key));m=struct.unpack('<16I',struct.pack('<8Q',*blk))
    v=list(k)+[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,a&0xffffffff,a>>32,64,27]
    for r in range(7):
        for n,(A,B,C,D) in enumerate(((0,4,8,12),(1,5,9,13),(2,6,10,14),(3,7,11,15),(0,5,10,15),(1,6,11,12),(2,7,8,13),(3,4,9,14))):
            for x,s,t in((m[2*n],16,12),(m[2*n+1],8,7)):
                v[A]=v[A]+v[B]+x&0xffffffff;y=v[D]^v[A];v[D]=(y>>s|y<<32-s)&0xffffffff;v[C]=v[C]+v[D]&0xffffffff;y=v[B]^v[C];v[B]=(y>>t|y<<32-t)&0xffffffff
        m=[m[j] for j in(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
    return list(struct.unpack('<8Q',struct.pack('<16I',*[v[j]^v[j+8] for j in range(8)],*[v[j+8]^k[j] for j in range(8)])))
GID,KEY,SID,KC,RND,LEAF,NODE,ROOT,ABS,COIN=range(10)
def ch(tag,e,f,st,w):
    for i in range(0,len(w),8):st=h(tag,e,i//8,f,st,(w[i:i+8]+[0]*8)[:8])[:4]
    return st
# relation S: forms are dicts var -> byte; vars 0..495 wires, 496..527 bytes of F(z), 528 the constant 1
def ad(*t):
    o={}
    for f,c in t:
        for v,x in f.items():o[v]=o.get(v,0)^em(c,x)
    return {v:x for v,x in o.items() if x}
def relS():
    sr=lambda i:(i+4*(i%4))%16;out=lambda u:{u:1,528:0x63};rk=[None]*15;x=[{} for _ in range(480)]
    rk[14]=[ad(({496+i:1},1),(out(208+sr(i)),1)) for i in range(16)];rk[1]=[{480+i:1} for i in range(16)]
    kb=lambda r,j:416+4*(r-2)+j               # box j that feeds round key r
    for r in range(14,0,-2):rk[r-2]=[ad((rk[r][i],1),(rk[r][i-4],1)) if i>3 else ad((rk[r][i],1),(out(kb(r,i)),1),({528:1<<r//2-1} if i==0 else {},1)) for i in range(16)]
    for r in range(3,14,2):
        rk[r]=[]
        for i in range(16):rk[r].append(ad((rk[r-2][i],1),(rk[r][i-4] if i>3 else out(kb(r,i)),1)))
    for r in range(2,15):
        for j in range(4):x[kb(r,j)]=rk[r-1][12+(j if r%2 else (j+1)%4)]
    def box(b,r,i):
        if b==0 or(r==1 and i>0)or(r==2 and i>3):return 16*(r-1)+i
        return 472 if r==1 else 468+i if r==2 else 224+16*(r-3)+i
    for b in(0,1):
        for r in range(1,15):
            for i in range(16):
                c=i&12
                x[box(b,r,i)]=ad((rk[0][i],1),({528:b} if i==0 else {},1)) if r==1 else ad((rk[r-1][i],1),*[(out(box(b,r-1,sr(c+(i+j)%4))),(2,3,1,1)[j]) for j in range(4)])
    return x,[{208+sr(i):1,400+sr(i):1,496+i:1,512+i:1} for i in range(16)]
X,LIN=relS()
def eqt(c,e=((1,0),)):
    e=list(e)
    for y in c:
        t=[lm(a,y) for a in e];e=[la(a,b) for a,b in zip(e,t)]+t
    return e
words=lambda b:list(struct.unpack('<%dQ'%(len(b)//8),b));prs=lambda w:list(zip(w[::2],w[1::2]))
class Rej(Exception):pass
def verify(P,net,pk,m,sig,log=None):
    N,ht,k,l,eta,g1,g,cap,nz=(P[n] for n in'N ht k l eta g1 g cap nz'.split());d=k+l-1;rows,T=16,4;hb=(N-1).bit_length();log={} if log is None else log
    if len(sig)!=32+8*eta*(d+1)+16*(30+d)+(3 if g1 else 0)+15+8*rows*l+32*cap:return False
    FMT[0]=P['fmt'];gid=h(GID,0,0,0,words(net),[1,1,N|k<<16|l<<32|eta<<48,g1|g<<16|cap<<32|nz<<48,ht,0,0,0])[:4];pub=words(pk);sid=ch(SID,0,0,gid,pub+words(m))
    S={'p':0,'e':0}
    def rd(n):S['p']+=n;return sig[S['p']-n:S['p']]
    def rnd(n,nb,gb,nc,msg=None):
        w=msg or words(rd(8*n));t=w+[int.from_bytes(rd(nb),'little')]+[0]*7;q=len(w)//8*8;s=ch(ABS,S['e'],0,S['st'],t[:q]);o=h(COIN,S['e'],0,0,s,t[q:q+8]);c=o[:2]+o[4:];i=1
        if o[3]&(1<<gb)-1:raise Rej
        while len(c)<nc:c+=h(COIN,S['e'],0,i,s,t[q:q+8]);i+=1
        S['st']=o[:4];S['e']+=1;return w,c[:nc]
    def rl(n,nb,gb,nc=1):w,c=rnd(2*n,nb,gb,2*nc);return prs(w),prs(c)
    try:
        root=S['st']=words(rd(32));_,G=rnd(0,3 if g1 else 0,g1,rows+1+eta,gid+pub+words(m));R,tau=rnd(eta*(d+1),2,3,14);tau=prs(tau)
        ms,(r,)=rl(3,2,3);pw=[la(fr(r,2),r)];pw+=[lm(pw[0],r),lm(pw[0],lm(r,r))];cc=[]
        for i in range(nz):q,(c,)=rl(2,1,1);ms+=q;cc.append(c);pw+=[la(tau[i],c),la(tau[i],lm(c,c))]
        (cp,),(chi,)=rl(1,0,0);y=la(cp,lm(chi,la(*map(lm,pw,ms))));ce=eqt(tau[nz:],[chi])
        lam=eqt(cc,[la(lm(r,lm(r,r)),ls(lm(r,r),pt(i)),ls(r,km(pt(i),pt(i))),(int(i==0),0)) for i in range(4)])
        q,co=rl(T+1,0,0);eps=q[:T];o=q[T];de=[]
        nt=[[la(ls(eps[t],D2[j]),ls(ce[t],D1[j])) for j in range(8)] for t in range(T)]
        n=[[lm(lam[u%128],a) for a in nt[u//128]] for u in range(480)];m0=[lm(lam[u%128],ce[u//128]) for u in range(480)];mx=m0
        for s in range(3):                    # descent on bytes, coefficient by coefficient
            if s:(o,),co=rl(1,0,0,1 if s<2 else 6)
            b=1<<s;de.append(co[0]);y=la(y,fr(o,b),lm(co[0],o));mx=[lm(co[0],rt(a,s)) for a in mx]
            n=[[la(a,lm(co[0],rt(e,s))) for a,e in prs(v)] for v in n]
        gw=[v[0] for v in n]+[(0,0)]*56;th=co[1:];y=la(y,*map(lm,th,eps))
        for f,w in[(X[u],la(mx[u],lm(th[u//128],m0[u]))) for u in range(480)]+[(LIN[i],lm(th[T],(0,1<<i-8) if i>7 else(1<<i,0))) for i in range(16)]:
            for v,c in f.items():gw[v]=la(gw[v],ls(w,IO[c]))
        log['y_bytes']=y
        for s in range(3,6):(o,),(e,)=rl(1,0,0);de.append(e);y=la(y,fr(o,1<<s),lm(e,o));gw=[la(a,lm(e,rt(a,s))) for a in gw]
        aw=[la(*[ls(gw[8*i+j],DUAL[j]) for j in range(8)]) for i in range(67)];pad=th[:T]+de+[lm(chi,a) for a in pw];Z=(0,0);zz=lambda v:[lm(a,(0,1)) for a in v]
        a=[]
        for v in([Z]+pad[:7],[Z]+pad[7:14],pad[14:22],[(pt(j),0) for j in range(8)]):a+=v+zz(v)
        a+=aw[:62]+[pad[22]]+zz(pad[22:])+aw[62:]+[Z]*3;rho=[];log['y_cells']=y
        for s in range(3):
            (g0,g2),(x,)=rl(2,1,1);rho.append(x);y=la(g0,lm(x,la(y,g2,lm(x,g2))))
            if x==Z:raise Rej
        E=eqt(rho);at=[la(*map(lm,a[8*i:8*i+8],E)) for i in range(17)];y=la(y,lm(at[16],la(*map(ls,E,pub+[1]))));log['y_final']=y
        V,c=rnd(2*d,3,g,6);V=prs(V);V.append(lm(la(y,*map(lm,E,V[l:])),linv(E[7])));f=64//hb;J=[c[i//f]>>hb*(i%f)&(1<<hb)-1 for i in range(l)];log['V_top']=V[d]
        if max(J)>=N or len(set(J))<l:raise Rej
        cur={}
        for p in J:
            w=words(rd(8*rows));x=[1]
            for b in range(5):x+=[km(t,pt(p>>b)) for t in x]
            w+=la(*map(ls,V,x),*map(ls,at,w));nc=len(w)
            for e in range(eta):
                t=0
                for u,v in list(zip(R[e*(d+1):(e+1)*(d+1)],x))+list(zip(G[e:e+nc],w)):t^=km(u,v)
                w.append(t)
            cur[p]=ch(LEAF,0,p,sid,w)
        def sib():
            if S['p']+32>len(sig):raise Rej       # more than cap nodes
            return words(rd(32))
        for s in range(ht):
            for p in sorted(cur):
                if p^1 not in cur:cur[p^1]=sib()
            cur={p//2:h(NODE,s+1,0,p//2,sid,cur[p]+cur[p+1])[:4] for p in cur if p%2==0}
        top=sum((cur[p] if p in cur else sib() for p in range(N>>ht)),[])
        return not any(sig[S['p']:]) and ch(ROOT,0,0,sid,top)==root
    except Rej:return False
if __name__=='__main__':
    for v in json.load(open(sys.argv[1])):
        b=lambda n:bytes.fromhex(v[n]);lg={};ok=verify(v,b('net'),b('pk'),b('m'),b('sig'),lg);s=bytearray(b('sig'));s[2600]^=1
        print(v['set'],v['index'],'accept',ok,'intermediates',all(tuple(words(b(n)))==x for n,x in lg.items()),len(lg),'flip rejected',not verify(v,b('net'),b('pk'),b('m'),bytes(s)))
    if len(sys.argv)>2:
        r=json.load(open(sys.argv[2]));print('relation equals relation.json',[dict(map(tuple,f)) for f in r['x']]==X and [dict(map(tuple,f)) for f in r['lin']]==LIN)
