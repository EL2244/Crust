# notes, files, parks, late birthday, Lam edge through the reader; ledger from argv
from liars import *
from liars import _S
ledger=int(sys.argv[1]); print('ledger',ledger); setup(lgE=7,lag=40,lgL=8,ledger=ledger); Q.rclear=300; Q.deep=32; Q.small=0; Q.clear=80000; r=random.Random(4); L.seed(C.c_uint64(8))
a,b=[d.Acct(b'a',i) for i in range(2)],[d.Acct(b'b',i) for i in range(2)]; N_=Node(); h=d.Host(a[0]); hb=d.Host(b[0]); o=d.pubout(a[0],0,10**11,b'x'); k_=[0]
def run_(n,k=3):
    for _ in range(n): N_.add(raw=junk(len(N_),k) if len(N_)>24 else [])
def pay(hh,to,ch=None,**k):
    k_[0]+=1; p=hh.send(ch or N_,to,B(k_[0],4),**k)
    if isinstance(p,str): return p
    y=d.press(p); assert not isinstance(y,str),y; x=N_.add([d.form(p,p.b+(p.b&1))]); assert x==[None],x; hh.lost=False; return p
fl=lambda tr:[(y[0][0]+str(y[0][1]),y[1]) for y in tr if isinstance(y[0],tuple) and y[0][0] in 'H']
run_(20); N_.add(outs=[o]); run_(20); pay(h,[],pub=o[0]); run_(19); s=b[0].addr(5)[0]; pay(h,[(s,50000,b'')]); run_(19); R=Reader(b); c=blank(0)
def to(n):
    global c
    run_(n-len(N_)); c,tr,st=R.sync(c,_S(N_)); RR=R.recs(c); g=ready(c,RR[0]); return st,fl(tr),'notes',sum(m not in d.Rec(b[0]).scan(N_,0,c['a']).spent for m in RR[0].notes),'usable',g and sum(m not in g.spent for m in g.notes)
pay(h,[(s,40000+i,b'') for i in range(15)]); print('16 notes',to(190)); pay(h,[(s,41000,b'')]); print('17 notes',to(318))
for j in range(3): pay(h,[(s,42000+50*j+i,b'') for i in range(42)]); run_(19)
print('143 notes',to(446)); s2=a[0].addr(9)[0]
p=pay(hb,[(s2,64*40000,b'')],Light(c),R=ready(c,R.recs(c)[0])); print(' sweep cells',len(p.head['A']),'inputs',len(p.ins)); print(' same epoch',to(500)); print(' next file',to(574))
run_(12); print('link idle: thin?',['s' not in y for y in pay(h,[(s,50000,b'')]).pays]); run_(19); pay(h,[(s,50000,b'')]); run_(60); pay(h,[(s,51000,b'')]); run_(20)
t=R.sync(blank(0),_S(N_)); l=R.sync(blank(5<<7),_S(N_)); T_=d.Rec(b[0]).scan(N_,0,t[0]['a'])
print('restore',t[2],R.recs(t[0])[0].state()==T_.state(),'; late birthday (epoch 5):',l[2],'credits',len(R.recs(l[0])[0].notes),'of',sum(n['h']>=5<<7 for n in T_.notes.values()))
class NoF(_S):
    def finfo(s,f): return 0,b'',Z
run_(704-len(N_)); c2,tr,st=R.sync(c,NoF(N_)); print('files denied:',st,'ready',ready(c2,R.recs(c2)[0]))
