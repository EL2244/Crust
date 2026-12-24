# Hiding simulator on the bytes of the Keccak row: the verifier's text with reads turned into draws and leaf digests planted. No key, random statements.
import os,struct,hashlib
src=open('verify_keccak.py').read()
TAB={}; PLANT=[1]
def K0(cv,m,k,n,i=0):
    x=cv+m.ljust(160-len(cv),b'\0')+(i|k<<32|n<<40).to_bytes(7,'little')
    if PLANT[0] and x in TAB: return TAB[x]
    return hashlib.shake_128(x).digest(168)
V={}; exec(src,V); V['K_']=K0
s=src
def rp(a,b):
    global s
    assert s.count(a)==1,a; s=s.replace(a,b)
rp("cap=T.st=T.rd(32);","lv=tree(d,t,cf); cap=D\n    for i in range(0,len(lv[-1]),4): cap=K_(cap,b''.join(lv[-1][i:i+4]),1,1+i//4)[:32]\n    T.st=cap; T.out+=cap;")
rp("Y=T.el(K0); b2=sq(be)","b2=sq(be); Y=[fb(os.urandom(16)) for _ in range(K0)]; cf_=[mul(be,x)^y for x,y in zip(a,ee)]; Y[-1]=0; Y[-1]=mul(inv(cf_[-1]),dot(cf_,Y[H0:])^n0^mul(be,n1)^mul(b2,S)^mul(mul(b2,be),n3)); yb=b''.join(ti(y).to_bytes(16,'little') for y in Y); T.out+=yb; T.ab(yb)")
rp("lf=T.rd(128);","lf=os.urandom(128);")
rp("if lf!=bytes(sy[4*G+k][p] for G in range(2) for p in range(16) for k in range(4)): raise Rej('column')","lf=bytes(sy[4*G+k][p] for G in range(2) for p in range(16) for k in range(4)); T.out+=lf; plant(msg,lf,x,lv[0][x])")
rp("T.rd(32) if i else h)","T.put(lv[l//2][x>>l^i]) if i else h)")
rp("if T.pos!=len(proof): raise Rej('long')","PF.append(T.out)")
S={}; exec(s,S); S['K_']=K0; S['os']=os; PF=S['PF']=[]
def tree(d,t,cf):
    lv=[[os.urandom(32) for _ in range(t<<d)]]
    for l in range(0,d-cf,2): p=lv[-1]; lv.append([K0(b'',b''.join(p[4*i:4*i+4]),3,l//2+1,i)[:32] for i in range(len(p)//4)])
    return lv
def plant(msg,lf,x,dg): TAB[msg+lf+(x|2<<32).to_bytes(7,'little')]=dg+os.urandom(136)
S['tree']=tree; S['plant']=plant
class G(S['TN']):
    out=b''
    def put(s,b): s.out+=b; return b
    def rd(s,n): return s.put(os.urandom(n))
    def coin(s,g,fix=0):
        g+=(s.x-2)*(1-fix); st,n,buf=s.st,s.n,s.buf; b=[buf[i:i+128] for i in range(0,len(buf),128)]
        for mm in b[:-1]: st=K0(st,mm,1,n)[:32]; n+=1
        c=0
        while int.from_bytes(K0(st,b[-1],1,n,c)[160:],'little')%2**g: c+=1
        s.out+=struct.pack('<I',c); s.close(c); return s.more(0)
S['TN']=G
for sh,runs in(([5,34,5,41,5,9,4],6),([6,28,5,41,5,8,4],3)):
    R={}; TAB.clear()
    def t(k,*a): R.setdefault(k,[]).append(V['verify']('chain',sh,*a))
    for it in range(runs):
        pin,msg=os.urandom(64),os.urandom(32); assert S['verify']('chain',sh,pin,msg,b'') is True; pf=PF.pop()
        PLANT[0]=1; t('planted',pin,msg,pf); t('other s',pin,os.urandom(32),pf); t('other u',os.urandom(64),msg,pf)
        PLANT[0]=0; t('real hash',pin,msg,pf); PLANT[0]=1
    print(sh,len(pf),'planted points',len(TAB),{k:{x:v.count(x) for x in set(v)} for k,v in R.items()})
