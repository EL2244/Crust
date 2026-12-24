# padded trip sizes (fat, full) that a server sees after a payment, copies by strangers and rows from a holder; a junk cut that passes by chance doubles a trip whose 4 slots are taken
from liars import *
setup(lgE=7,lag=40,lgL=7); Q.rclear=300; Q.deep=32; Q.small=0; r=random.Random(2); L.seed(C.c_uint64(6))
a,b,m=[[d.Acct(x,i) for i in range(8)] for x in(b'a',b'b',b'm')]; s=b[0].addr(5)[0]; N_=Node(); h=d.Host(a[0]); hm=d.Host(m[0]); o=[d.pubout(x[0],i,10**9,b'x') for x in(a,m) for i in range(9)]; k_=[0]
def run_(n,ch=None,k=6):
    ch=ch or N_
    for _ in range(n): ch.add(raw=junk(len(ch),k) if len(ch)>24 else [])
def pay(hh,ch,to,**k): k_[0]+=1; p=hh.send(ch,to,B(k_[0],4),**k); assert not isinstance(p,str),p; d.press(p); return d.form(p,p.b)
run_(200); h.plans=[]
N_.add(outs=o); run_(20)
N_.add([d.form(p,p.b) for x,l in((a,o[:9]),(m,o[9:])) for y in l for p in [d.plan(x[0],N_,N_.base(),[],[],y[0],pub=[(y[0],(0,y[3],y[1],y[4]))])] if d.press(p)]); run_(20)
s2=b[1].addr(9)[0]; N_.add([pay(h,N_,[(s,50000,b'')]),pay(hm,N_,[(s2,50000,b'')])]); run_(24); h.lost=hm.lost=False; h.plans=[]; hm.plans=[]
RA,RB=Reader(a),Reader(b); ca,cb=RA.sync(blank(192),Server(N_))[0],RB.sync(blank(192),Server(N_))[0]
run_(8)
while len(N_)%8!=1: run_(1)
ca,cb=RA.sync(ca,Server(N_))[0],RB.sync(cb,Server(N_))[0]
sz=lambda R,c,ch:[y[1] for y in R.sync(c,Server(ch),b'z'*32)[1] if isinstance(y[0],tuple) and y[0][0] in 'FA']
def scene(nm,first,later,gap=8):
    F=N_.fork(len(N_)); assert not any(F.add([y for y in first if isinstance(y,tuple)],raw=[y for y in first if not isinstance(y,tuple)])); run_(gap-1,F); assert not any(F.add([y for y in later if isinstance(y,tuple)],raw=[y for y in later if not isinstance(y,tuple)])); run_(20,F); print('%-44s payer %s payee %s'%(nm,sz(RA,ca,F),sz(RB,cb,F)))
th=pay(h.copy(),N_,[(s,50000,b'')]); g=h.copy(); ft=pay(g,N_,[(b[2].addr(1)[0],50000,b'')]); H_=len(N_); tw=lambda y,k,n:[twin(y[0],0,r,k,H_) for _ in range(n)]
scene('quiet',[],[]); scene('thin',[th],[]); scene('fat',[ft],[])
for nm,y in(('thin',th),('fat',ft)):
    scene(nm+', 9 copies after',[y],tw(y,'same',9)); scene(nm+', 9 in its unit',[y]+tw(y,'same',9),[],1); scene(nm+', 1 copy a unit before',tw(y,'same',1),[y]); scene(nm+', 9 a unit before',tw(y,'same',9),[y])
    scene(nm+', wide, other type before',tw(y,'wide',3)+tw(y,'type',3),[y]); scene(nm+', dropped, 1 copy',tw(y,'same',1),[]); scene(nm+', 5 on equal W',[y]+tw(y,'W',5),[],1); scene(nm+', 5 off shape',[y]+tw(y,'off',5),[],1)
scene('fat copy before + one thin send',tw(ft,'same',1),[ft,pay(g,N_,[(s,50000,b'')])])
g=hm.copy(); hs=[pay(g,N_,[(s2,50000,b'')]) for _ in range(5)]
for k in(3,4,5): scene('holder %d thin'%k,hs[:k],[])
scene('holder 3 thin + copy of a dropped thin',hs[:3]+tw(th,'same',1),[]); scene('holder 4 thin + copy of a dropped thin',hs[:4]+tw(th,'same',1),[])
g=hm.copy(); w=pay(g,N_,[(s2,50000,b''),(s2,60000,b'')]); scene('holder: one 2-cell bundle',[w],[]); scene('holder: 2-cell + 1',[w,pay(g,N_,[(s2,50000,b'')])],[])
g=hm.copy(); w=pay(g,N_,[(b[0].addr(77)[0],50000,b''),(b[1].addr(78)[0],60000,b'')]); scene('holder: 2 fat cells, two accounts, 1 bundle',[w],[])
