# one negative a clause: the device must refuse; with that test off, mine it if the ledger lets it, and see what Rec misses
import sys,wallet as d
from wallet import *
def world(ledger):
    setup(ledger=ledger,lgL=7); w=Plan(); w.a,w.b,w.e=Acct(b'payer'),Acct(b'payee'),Acct(b'evil'); C=w.C=Chain(); w.s=w.b.addr(99)[0]; w.s2=w.b.addr(5)[0]
    w.o=[pubout(w.a,i,10**7,b's') for i in range(6)]; w.oe=[pubout(w.e,i,10**7,b's') for i in range(3)]; C.add(outs=w.o+w.oe,mints=[H(1,Z)]); run(C,20)
    for x,l in((w.a,w.o[:4]),(w.e,w.oe[:2])):
        R=Rec(x).scan(C,0,len(C.bl)); ps=[plan(x,C,C.base(),[],[],o[0],pub=[(o[0],R.coins[o[0]])]) for o in l]; [press(p) for p in ps]; assert not any(C.add([form(p,al(p)) for p in ps]))
    run(C,18); w.h0=len(C.bl); p=Host(w.a).send(C,[(w.s,50000,b'open')],b'o'); press(p); w.open=p; assert C.add([form(p,al(p))])==[None]; run(C,18); return w
al=lambda p:p.b+(p.b&1)
def run(C,n):
    for _ in range(n): C.add()
def view(w,x,C=None): C=C or w.C; R=Rec(x).scan(C,0,len(C.bl)); return R,[n for c,n in R.notes.items() if c not in R.spent]
def thin(w,R,C=None,t=None,b=None,**k): C=C or w.C; t=t or list(R.par.values())[0][-1]; return dict(dict(v=60000,text=b't',ph=t['ph'],ch=t['ch'],ev=C.evidence(t,R.notes[t['in'][2]],b or C.base())),**k)
def fake(w,C,h,x,pay,nt):   # a parent record for any mined output
    for bi,y in enumerate(C.bl[h]['bodies']):
        for i,(cm,ps) in enumerate(y.pairs):
            if note(pay['ch'],pay['ph'][:32],F(14,pay['ph'][:32],pay['ph'][32:]),ps,pay['v'],pay['text'].ljust(64,b'\0'))[0]==cm:
                j=[k for k,g in enumerate(y.pairs) if g[0]==nf(nt['mk'],y.e)]; j=j[0] if j else 0
                return {'h':h,'bi':bi,'r':i//4,'i':i%4,'psi':ps,'v':pay['v'],'text':pay['text'].ljust(64,b'\0'),'in':(j//4,j%4,0)}
hk=lambda **k:(lambda st,q:q.update(k) if st=='head' else None)
S={}
def sc(name,code,ledgers=(1,2)):
    def f(g): S[name]=code,ledgers,g
    return f
ph=lambda s:s[1:33]+hrof(s); CHX=H(1,Z,Z)
def P_(w,pays,C=None,k=1,**a): C=C or w.C; R,n=view(w,w.a,C); return plan(w.a,C,C.base(),n[:k],pays,b'n',**a),C
fat=lambda w,**k:dict(dict(v=60000,text=b'f',s=w.s2,i=3),**k)
@sc('X = 0','X',(1,))
def _(w): return P_(w,[fat(w)],edit=hk(X=Z))
@sc('three places','PL')
def _(w): return P_(w,[fat(w)],edit=hk(places=3))
@sc('expiry 0','EXP',(1,))
def _(w): return P_(w,[fat(w)],expiry=0)
@sc('unlisted version','VER')
def _(w): return P_(w,[fat(w)],edit=hk(ver=12))
@sc('dummy of value to a thief','DUM')
def _(w): return P_(w,[fat(w)],edit=hk(dum=(w.e.own(N(1))[2],5*10**6)))
@sc('payee pk = 0','PK')
def _(w): return P_(w,[fat(w,s=w.b.addr(5,Z)[0][:1]+Z+w.s2[33:])])
@sc('v = v_0 - 1','V0')
def _(w): return P_(w,[fat(w,v=39999)])
@sc('ek off modulus','KEY')
def _(w): return P_(w,[fat(w,s=w.s2[:817]+b'\xff\xff'+w.s2[819:])])
@sc('label 40','I')
def _(w): return P_(w,[fat(w,i=40)])
def mem(o):
    def g(w):
        def h(st,q):
            if st=='memo': q['memo'][o]^=1; q['tail']=B(len(q['memo'])//32,2)+bytes(q['memo'])
        return P_(w,[fat(w)],edit=h)
    return g
for nm,o in(('n',2),('o top',10),('o low',17),('d top',18),('d low',25),('record',30),('box',60),('t',121),('ch copy',130),('pk, hr',170),('ct',900),('padding',1791)): sc('host memo: '+nm,'MEMO')(mem(o))
@sc('two public coins','SEC')
def _(w): R,_=view(w,w.a); return P_(w,[],k=0,pub=[(o[0],R.coins[o[0]]) for o in w.o[4:6]])
@sc('mint in the section','MINT')
def _(w): return P_(w,[],outs=[(1,5*10**6,Z)])
@sc("another's coin",'OWNC')
def _(w): o=w.oe[2]; return P_(w,[],k=0,pub=[(o[0],(0,o[3],o[1],o[4]))])
@sc('two payees in a cell','TWO')
def _(w): R,_=view(w,w.a); return P_(w,[thin(w,R),thin(w,R,v=70000)],c=1,edit=hk(two=1))
@sc('no parent','PAR')
def _(w): return P_(w,[dict(v=60000,text=b't',ph=ph(w.s2),ch=CHX)])
@sc('parent on another ch','CM')
def _(w): R,_=view(w,w.a); return P_(w,[thin(w,R,ch=CHX)])
@sc('parent on another fp','CM')
def _(w): R,_=view(w,w.a); return P_(w,[thin(w,R,ph=ph(w.s2))])
def plant(w):   # evil pays on an unopened key with its own notes
    R,n=view(w,w.e); y=dict(v=50000,text=b'p',ph=ph(w.s2),ch=CHX); p=plan(w.e,w.C,w.C.base(),n[:1],[y],b'e'); sign(p); h=len(w.C.bl); assert w.C.add([form(p,al(p))])==[None]; run(w.C,18); return y,h,n[0]
@sc("parent in a stranger's bundle",'NF')
def _(w): y,h,n=plant(w); return P_(w,[dict(y,ev=w.C.evidence(fake(w,w.C,h,0,y,n),n,w.C.base()))])
@sc('nullifier of another bundle','ONE')
def _(w):
    y,h,n=plant(w); R,_=view(w,w.a); t=list(R.par.values())[0][0]; nt=R.notes[t['in'][2]]; f=fake(w,w.C,h,0,y,n); ev=bytearray(w.C.evidence(f,nt,w.C.base())); g=128*P.ledger
    ev[181]=t['in'][1]<<P.ledger-1; ev[182]=1; o=183+g+17; yb=w.C.bl[t['h']]['bodies'][t['bi']]; ev[o:o]=yb.grp(0,0 if P.ledger==1 else None)+B(0,17); return P_(w,[dict(y,ev=bytes(ev))])
@sc('unmined form (proof word set)','MINED')
def _(w): R,_=view(w,w.a); t=list(R.par.values())[0][0]; return P_(w,[thin(w,R,ev=w.C.evidence(t,R.notes[t['in'][2]],w.C.base(),H(1,Z)))])
@sc('second word as nullifier','FIRST',(2,))
def _(w): R,_=view(w,w.a); y=thin(w,R); ev=bytearray(y['ev']); ev[181]+=1; return P_(w,[dict(y,ev=bytes(ev))])
@sc('unmined form among the other header words','HEAD',(2,))
def _(w):   # the word is the wtxid of an approved version that is never mined
    C=w.C; R,n=view(w,w.a); y=fat(w); p=plan(w.a,C,C.base(),n[:1],[y],b'u'); press(p); b=form(p,al(p))[0]; h=len(C.bl); C.add(rest=[b.wtxid()]); run(C,18)
    ps=[t['psi'] for t in p.w['cells'][0]['acts'] if not t['sp'] and t['v']][0]; c,K=enc(w.s2[817:],F(19,w.a.ovk,F(14,w.s2[1:33],hrof(w.s2)),ps)); y=dict(y,ph=ph(w.s2),ch=F(21,K,F(20,c)))
    C.bl[h]['bodies']=[b]; ev=C.evidence(fake(w,C,h,0,y,n[0]),n[0],C.base()); C.bl[h]['bodies']=[]
    return plan(w.a,C,C.base(),n[1:2],[dict(v=60000,text=b't',ph=y['ph'],ch=y['ch'],ev=ev)],b'n'),C
def split(w): D=w.C.fork(w.h0); D.add(mints=[H(2,Z)]); run(D,len(w.C.bl)-len(D.bl)); return D   # a fork without the opening
@sc('parent on a lost fork','CLIMB')
def _(w): R,_=view(w,w.a); D=split(w); n=view(w,w.a,D)[1]; return plan(w.a,D,D.base(),n[1:2],[thin(w,R)],b'n'),D
@sc('rho on X = 0, re-proved on a fork','RHO',(1,))
def _(w): R,n=view(w,w.a); return plan(w.a,w.C,w.C.base(),n[:1],[thin(w,R)],b'n',edit=hk(X2=Z)),split(w)
@sc('class 0, re-proved on a fork','CLS',(2,))
def _(w): R,n=view(w,w.a); return plan(w.a,w.C,w.C.base(),n[:1],[thin(w,R)],b'n',edit=hk(x=0)),split(w)
def late(w,dl,to):
    run(w.C,w.h0+to-len(w.C.bl)); R,n=view(w,w.a); ex=w.h0+128+dl; b=ex-56; p=plan(w.a,w.C,b,n[:1],[thin(w,R,b=b)],b'n',expiry=ex); p.al=len(w.C.bl); return p,w.C
@sc('expiry = parent + Lam + 1, mined last','LIFE')
def _(w): return late(w,1,129)
@sc("height of lx's block",'LX',(2,))
def _(w): return late(w,1,129)
@sc('CONTROL expiry = parent + Lam, mined last',None)
def _(w): return late(w,0,128)
@sc('CONTROL thin on the fork is invalid',None)
def _(w): R,n=view(w,w.a); return plan(w.a,w.C,w.C.base(),n[:1],[thin(w,R)],b'n'),split(w)
@sc('net: value kept overstated','NET')
def _(w):
    p,C=P_(w,[fat(w)]); o=20+(104 if P.ledger==2 else 96)+2; p.rq=p.rq[:o]+B(I(p.rq[o:o+8])+1,8)+p.rq[o+8:]; return p,C
@sc('request cut or padded','LEN')
def _(w): p,C=P_(w,[fat(w)]); p.rq=p.rq[:-1]; return p,C
def harm(w,p,r,C):
    bal=lambda R:sum(n['v'] for c,n in R.notes.items() if c not in R.spent)+sum(y[1] for c,y in R.coins.items() if c not in R.spent)
    b0=bal(view(w,w.a,C)[0]); n0=set(view(w,w.b,C)[0].notes); x=C.add([form(p,getattr(p,'al',min(al(p),len(C.bl))))])[0]
    if x: return 'not mined ('+x+')'
    Ra,Rb=view(w,w.a,C)[0],view(w,w.b,C)[0]; got=sorted(n['v'] for c,n in Rb.notes.items() if c not in n0); sh={w.b.addr(j)[1] for j in(5,99)}; o=[]
    if got!=sorted(v for f,v,_ in r['lines'] if f in sh): o.append('STRAND')
    if bal(Ra)!=b0-sum(v for _,v,_ in r['lines'])-sum(I(y[:8]) for y in r['pay'])-10000: o.append('OWN VALUE')
    if not o and (Ra.hist[-1][1]!=p.head['A'][-1] or Ra.hist[-1][2] and not p.head['sec']): o.append('history')
    return ' + '.join(o) or 'none'
if __name__=='__main__':
    for nm,(code,ledgers,g) in S.items():
        o=[]
        for ledger in ledgers:
            w=world(ledger); p,C=g(w); r=check(w.a,p.rq); r0=r if isinstance(r,str) else 'PRESSED'; r=press(p,[code] if code else [])
            o.append('ledger %d: %s; off: %s'%(ledger,r0,'refused '+r if isinstance(r,str) else harm(w,p,r,C)))
        print('%-42s %s'%(nm,' | '.join(o)))
