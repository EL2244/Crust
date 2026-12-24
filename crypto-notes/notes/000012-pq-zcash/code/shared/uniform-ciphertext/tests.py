# Tests of the code and the wrappers on seeded coins. "quick" runs small counts and exits with 1 at the first failure.
import sys, random, struct, hashlib
import numpy as np, reference as R
from wrappers import *
Q='quick' in sys.argv; N=lambda a,b:b if Q else a; rnd=random.Random(1); rb=rnd.randbytes; bad=0
def say(t,ok,n):
    global bad; print('%-66s %d of %d'%(t,ok,n)); bad+=ok!=n
    if Q and bad: sys.exit(1)
pack=lambda l,v,z:struct.pack('<1024H',*l)+bytes(v)+z.to_bytes(32,'little')
flip=lambda c,i,b=None:c[:i]+bytes([c[i]^(1<<(rnd.randrange(8) if b is None else b))])+c[i+1:]
say('cSHAKE256, sample of SP 800-185',cshake(b'Email Signature',bytes(range(4)),8).hex()=='d008828e2b80ac9d',1)
ext=lambda n:[bytes([b])*n for b in(0,255,0x55,0xaa,1,0x80)]
XS=ext(1688)+[rb(1688) for _ in range(N(194,24))]
say('Unc and Cp equal the reference; the inverse returns the string',sum(unc(X)==pack(*(u:=R.unc(X))) and ctof(unc(X))==R.ct(*u[:2]) and inv(unc(X))==X for X in XS),len(XS))
CS=[(c,k) for c in ext(1568) for k in ext(184)]+[(rb(1568),rb(184)) for _ in range(N(164,14))]
say('Lift and the inverse equal the reference; Unc undoes them',sum(lift(c,k)==pack(*(u:=R.lift(c,k))) and (X:=inv(lift(c,k)))==R.inv(*u) and unc(X)==lift(c,k) and ctof(unc(X))==c for c,k in CS),len(CS))
def edge(c,r):   # coins whose integer tau lies just above a step of floor(tau B / 2^448), so that its lowest word decides the state
    B=R.bound(R.lift(c,bytes(184))[1]); return r.randbytes(128)+(-(-(r.randrange(B)<<448)//B)).to_bytes(56,'little')
r2=random.Random(2); ES=[(c,edge(c,r2)) for c in(r2.randbytes(1568) for _ in range(N(100,5)))]
say('Lift equals the reference on coins at a step of the state',sum(lift(c,k)==pack(*R.lift(c,k)) for c,k in ES),len(ES))
def at(c,k): return call(L.uc_lift_at,WN,c,k,call(L.uc_bound,32,lift(c,k)[2048:2304]))
say('Lift with a kept bound equals Lift',sum(at(c,k)==lift(c,k) for c,k in CS),len(CS))
w=unc(XS[9]); say('the comparison sees a flip in each byte of a word',sum(not same(w,flip(w,i)) for i in range(WN))+same(w,w),WN+1)
name=lambda s:'%s g=%d'%({(MK,0):'MK',(MK,1):'MKs',(KS,0):'KS plain',(KS,1):'KS padded'}[type(s),s.padded],s.g)
ALL=[MK(p,g) for p in(0,1) for g in(1,8)]+[KS(p,g) for p in(0,1) for g in(1,4,8)]
h=hashlib.sha256()
for s in ALL: h.update(s.enc(s.addr(b'a'*32,b'b'*16),b'c'*32,b'd'*32)+s.fill(b'e'*32))
say('known answer over all forms',h.hexdigest()[:16]=='ac782a408633436e',1)
def pay(s,dt=None): dt=dt or rb(32); a=s.addr(dt,rb(16)); mu,ad=rb(32),rb(32); return dt,a,mu,ad,s.enc(a,mu,ad)
want=lambda s,a,mu,ad:(a[0],mu) if type(s) is MK else [(a[0],s.F(mu,'ks.n',ad))]
def relift(s,c,part=2):   # another code word for the same ciphertext: other bits, another state, or both
    w=unc(c[:1688]); o=lift(ctof(w),rb(184)); return inv([o[:2304]+w[2304:],w[:2304]+o[2304:],o][part])+c[1688:]
for s in ALL:
    dt=rb(32); n=N(200,3); say(name(s)+': round trips, lengths',sum(s.dec(dt,c,ad)==want(s,a,mu,ad) and len(c)==len(s.fill(mu))==s.ny+s.nt for _,a,mu,ad,c in(pay(s,dt) for _ in range(n))),n)
LS=[(s,f,s.enc(s.addr(b'a'*32,b'b'*16),b'c'*32,b'd'*32)) for s in ALL for f in ('DKS' if type(s) is MK else [''])]
say('a ciphertext with bytes added or cut is rejected',sum(bool(s.dec(b'a'*32,c,b'd'*32,*f)) and not any(s.dec(b'a'*32,x,b'd'*32,*f) for x in(c[:s.ny]+b'\0'+c[s.ny:],c[1:],c[-s.nt:],b'')) for s,f,c in LS),len(LS))
for s in ALL:
    if s.g==1 or (type(s),s.g)==(KS,4) and not Q:
        dt,a,mu,ad,c=pay(s); I=sorted({*range(0,len(c),N(1,97)),*range(len(c)-s.nt,len(c),N(1,5))})
        for f in ('DKS' if type(s) is MK else ['']): say(name(s)+' '+f+': a flip in each byte is rejected',sum(not s.dec(dt,flip(c,i),ad,*f) for i in I),len(I))
for s in (ALL[1],ALL[3]):
    dt,o=rb(32),rb(32); ok=n=0
    for r in range(N(160,2)):
        _,a,mu,ad,c=pay(s,dt); b=s.keys(dt)[1][(s.scope(dt,a[0])+1)%8][1]
        for i,x in enumerate([c,flip(c,rnd.randrange(s.ny)),flip(c,len(c)-1-rnd.randrange(48)),relift(s,c,r%3) if s.padded else flip(c,0,0),s.enc(s.addr(o,a[0]),mu,ad),s.enc((*a[:2],b),mu,ad),s.enc(a,mu,ad,m=rb(32)),s.fill(rb(32)),bytes([r])*len(c)]):
            n+=1; ok+=[s.dec(dt,x,ad,f) for f in'DKS']==[(a[0],mu) if i==0 else None]*3
    say(name(s)+': Dec, form K and form S agree on nine kinds of input',ok,n)
# attacks: each returns (c, ad) that no honest run makes
def other(s,dt,d,eq):
    while 1:
        e=rb(16)
        if (s.scope(dt,e)==s.scope(dt,d))==eq: return s.addr(dt,e)
scope=lambda s,dt,a,mu,ad,c:(s.enc((*a[:2],other(s,dt,a[0],False)[2]),mu,ad),ad)
label=lambda s,dt,a,mu,ad,c:(c,rb(32)); nosg=lambda s,dt,a,mu,ad,c:(s.enc((a[0],rb(32),a[2]),mu,ad),ad)
rl=lambda p:lambda s,dt,a,mu,ad,c:(relift(s,c,p),ad); junk=lambda s,dt,a,mu,ad,c:(s.fill(rb(32)),ad)
free=lambda s,dt,a,mu,ad,c:(s.enc(a,mu,ad,m=rb(32)),ad); maul=lambda s,dt,a,mu,ad,c:(s.enc(a,mu,ad,maul=lambda t:flip(t,0,0)),ad)
def retag(s,c,ad,a,b,w2,x2): y,w,t,x=s.split(c); u=s.u(ad,s.H('ks.ek',a[2]),y); return y+w2+(t if s.on('t.K') else s.tag(b'',b[1],u,w2,x2))+x2,ad   # K is unknown
def move(s,dt,a,mu,ad,c): b=other(s,dt,a[0],True); return retag(s,c,ad,a,b,c[-64:-32],xor(c[-16:],xor(a[0],b[0])))   # a holder of two addresses of one scope
def seed(s,dt,a,mu,ad,c):    # a holder of n who may ask for the address at any diversifier
    while 1:
        n=rb(32); d=xor(c[-16:],s.F(n,'ks.x',ad,n=16))
        if s.scope(dt,d)==s.scope(dt,a[0]): return retag(s,c,ad,a,s.addr(dt,d),xor(c[-64:-32],xor(n,s.F(mu,'ks.n',ad))),c[-16:])
RL=[('other bits',rl(0)),('other state',rl(1)),('re-lift',rl(2))]
def table(s):
    if type(s) is KS: return [('','scope','wrong scope',scope),('','tag','filler',junk),('','t.sg','no sg',nosg),('','t.K','moved',move),('','t.K','other seed',seed),('','t.x t.sg','moved',move),('','t.w t.sg','other seed',seed),('','ad','other label',label)]+[('',c,*r) for c in('u.padded','u.y') for r in RL if s.padded]
    return [(f,*x) for f in'DKS' for x in[('scope','wrong scope',scope),('ad','other label',label),('sg','no sg',nosg),({'D':'enc','K':'key','S':'coin'}[f],'free coin',free)]+[('lift',*r) for r in RL if s.padded]]+[('S','enc','mauled',maul)]
def run(s,f,A,n): return sum(bool(s.dec((p:=pay(s,b'w'*32))[0],*A(s,*p),*f)) for _ in range(n))
for s in ALL:
    T=[t for t in table(s) if s.g>1 or t[1]!='scope']; n=N(16,8)
    say(name(s)+': attacks refused, and winning with the check deleted',sum(run(s,f,A,N(8,1))==0 and run(type(s)(s.padded,s.g,c.split()),f,A,n)>0 for f,c,_,A in T),len(T))
if Q: sys.exit(0)
for p,cs in((0,('u.h','u.y','t.u','t.w','t.x')),(1,('u.h','t.u','t.w','t.x'))):
    for c in cs: s=KS(p,4,[c]); print('%s, %s deleted: %d wins over all attacks above'%(name(s),c,sum(run(s,'',t[3],4) for t in table(s))))
for p in(0,1): s=KS(p,4,['tag']); print(name(s)+', tag deleted: a lower scope passes first in %d of 200 payments'%sum(s.dec(dt,c,ad)[:1]!=want(s,a,mu,ad) for dt,a,mu,ad,c in(pay(s,b'w'*32) for _ in range(200))))
HV=np.array([R.heavy(R.Cp(l)) for l in range(R.q)]); UP=np.array([l>R.LO[R.Cp(l)] for l in range(R.q)])
for s in (MK(1,8),KS(1,4)):
    for t,g in(('payments',lambda:pay(s,b'w'*32)[4]),('fillers',lambda:s.fill(rb(32)))):
        n=4000; c=[g() for _ in range(n)]; b=np.unpackbits(np.frombuffer(b''.join(c),np.uint8).reshape(n,-1),axis=1); z=abs(b.sum(0)-n/2)/(n/4)**.5
        W=[unc(x[:1688]) for x in c]; l=np.frombuffer(b''.join(w[:2048] for w in W),'<u2'); v=np.frombuffer(b''.join(w[2048:2304] for w in W),np.uint8)
        zb=sum(R.num(w[2304:])/R.num(call(L.uc_bound,32,w[2048:2304])) for w in W)/n; sd=lambda k,m,p:(k-m*p)/(m*p*(1-p))**.5
        print('%s, 4,000 %s: greatest z of a bit %.1f (13,504 bits), %.1f (all); deviations: heavy %.1f, upper preimage %.1f, v = 0 %.1f, z/B %.1f'%(name(s),t,z[:13504].max(),z.max(),sd(HV[l].sum(),l.size,2562/R.q),sd(UP[l].sum(),HV[l].sum(),.5),sd((v==0).sum(),v.size,105/R.q),(zb-.5)*(12*n)**.5))
def probe(s,one):   # two addresses, of two scopes of one wallet or of two wallets: the diversifier and tag of the second under the key of the first, tried by every wallet
    dt=rb(32); o=dt if one else rb(32); a=s.addr(dt,rb(16)); b=other(s,dt,a[0],False) if one else s.addr(o,rb(16)); ad=rb(32); c=s.enc((*b[:2],a[2]),rb(32),ad)
    return any(s.dec(k,c,ad) for k in {dt,o})
for T,p,g,c in((MK,0,8,'sg'),(MK,1,8,'sg'),(KS,0,4,'t.sg'),(KS,1,4,'t.sg')):
    r=[sum(probe(T(p,g,off),one) for _ in range(400)) for off in([],[c]) for one in(1,0)]
    print(name(T(p,g))+', probes accepted of 400, for one wallet and for two: %d and %d; with sg deleted from the test, %d and %d'%tuple(r)); bad+=r[:3]!=[0,0,0] or not r[3]
print('failures',bad); sys.exit(bad>0)
