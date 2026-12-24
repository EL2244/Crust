# Hiding simulator on the bytes of the BLAKE3 row: the verifier's text with reads turned into draws and leaf digests planted. No key, random statements.
# Also a census of the verifier's calls by (kind, n).
import os,struct,collections
src=open('verify_blake3.py').read(); V={}; exec(src,V); H0=V['HH']; TAB={}; PLANT=[1]; LOG=[]
def HH(k,n,i,cv,m):
    x=(k,n,i,cv,m.ljust(64,b'\0')); LOG.append(x)
    return TAB[x] if PLANT[0] and x in TAB else H0(k,n,i,cv,m)
V['HH']=HH; s=src
def rp(a,b):
    global s
    assert s.count(a)==1,a; s=s.replace(a,b)
rp("cap=T.st=T.rd(32); T.n+=(t+1)//2;","lv=tree(d,t,D); T.buf=b''.join(lv[-1]); T.close(0); cap=T.put(T.st);")
rp("Y=T.el(K0); b2=sq(be)","b2=sq(be); Y=[fb(os.urandom(16)) for _ in range(K0)]; cf_=[mul(be,x)^y for x,y in zip(a,ee)]; Y[-1]=0; Y[-1]=mul(inv(cf_[-1]),dot(cf_,Y[H0:])^n0^mul(be,n1)^mul(b2,S)^mul(mul(b2,be),n3)); T.ab(T.put(b''.join(ti(y).to_bytes(16,'little') for y in Y)))")
rp("h=hh(0,x,b''.join(sy))","plant(msg,b''.join(sy),x,lv[0][x]); h=hh(0,x,b''.join(sy))")
rp("sb=T.rd(32);","sb=T.put(lv[l-1][x>>l-1^1]);")
rp("if T.pos!=len(proof): raise Rej('long')","PF.append(T.out)")
S={}; exec(s,S); S['HH']=HH; S['os']=os; PF=S['PF']=[]
def tree(d,t,D):
    lv=[[os.urandom(32) for _ in range(t<<d)]]
    for l in range(1,d+1): p=lv[-1]; lv.append([HH(3,l,i,D,p[2*i]+p[2*i+1])[:32] for i in range(len(p)//2)])
    return lv
def plant(lb,c,x,dg): TAB[(2,1,x,HH(2,0,x,lb,c[:64])[:32],c[64:])]=dg+os.urandom(32)
S['tree']=tree; S['plant']=plant
class G(S['TB']):
    out=b''
    def put(s,b): s.out+=b; return b
    def rd(s,n): return s.put(os.urandom(n))
    def coin(s,g,fix=0):
        g+=(s.x-2)*(1-fix); st,n=s.st,s.n; b=[s.buf[i:i+64] for i in range(0,len(s.buf),64)]
        for m in b[:-1]: n+=1; st=HH(1,n,0,st,m)[:32]
        c=0
        while struct.unpack('<I',HH(1,n+1,c,st,b[-1])[60:])[0]%2**g: c+=1
        s.put(struct.pack('<I',c)); s.close(c); return S['fb'](s.O[32:48])
S['TB']=G
P='blind'
for sh in([6,28,5,41,5,8,4],[7,24,4,49,6,10,4]):
    R={}
    def t(k,*a): R.setdefault(k,[]).append(V['verify'](P,sh,*a))
    for it in range(4):
        pin,msg=os.urandom(32),os.urandom(32); n=len(TAB); assert S['verify'](P,sh,pin,msg,b'') is True; pf=PF.pop(); assert len(TAB)-n==sh[1]
        LOG.clear(); t('planted',pin,msg,pf); c=collections.Counter(x[0] for x in set(LOG)); cl=collections.Counter(x[:3] if x[0]!=1 else x[:2] for x in set(LOG)); mx=max(x[1] for x in LOG)
        t('other label',pin,os.urandom(32),pf); t('other u',os.urandom(32),msg,pf); PLANT[0]=0; t('real hash',pin,msg,pf); PLANT[0]=1
    print(P,sh,'bytes',len(pf),'verifier calls by kind',dict(sorted(c.items())),'class repeats',sum(x>1 for x in cl.values()),'max n',mx)
    print({k:dict(collections.Counter(v)) for k,v in R.items()})
