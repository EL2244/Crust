# ledger I scenes: order of equal keys under the proof; public outputs under an equal root; tiny bodies
from liars import *
from liars import _S
setup(lgE=7,lag=40,lgL=7,ledger=1); Q.rclear=300; Q.deep=32; Q.small=0; r=random.Random(3); L.seed(C.c_uint64(7))
a,b=[d.Acct(b'a',i) for i in range(2)],[d.Acct(b'b',i) for i in range(2)]; N_=Node(); h=d.Host(a[0]); o=d.pubout(a[0],0,10**9,b'x')
def run_(n,ch=None,k=3):
    ch=ch or N_
    for _ in range(n): ch.add(raw=junk(len(ch),k) if len(ch)>24 and k else [])
def pay(ch,to,c,**k): p=h.send(ch,to,c,**k); d.press(p); return d.form(p,p.b+(p.b&1))
run_(20); N_.add(outs=[o]); run_(20); N_.add([pay(N_,[],b'1',pub=o[0])]); run_(23); R=Reader(b); c=R.sync(blank(16),_S(N_))[0]
f=pay(N_,[(b[0].addr(5)[0],50000,b'')],b'2'); N_.add([f],raw=[twin(f[0],0,r,'same',len(N_))]); run_(20)
class Pm(Liar):
    def ask(s,t,pl): return None if t[0]=='A' else _S.ask(s,t,pl)
c1,tr,st=R.sync(c,Pm(N_,r,{'perm':1},0,None)); print('permuted list:',st,'held',len(c1['held']))
for i in range(3): c1,tr,st=R.sync(c1,_S(N_)); print(' true server, try',i,st,c1['a']); run_(9)
RA=Reader(a); ca=RA.sync(blank(16),_S(N_))[0]
# equal shielded words, other public outputs
while len(N_)%8: run_(1)
ca=RA.sync(ca,_S(N_))[0]; F1=N_.fork(len(N_)); F1.add(outs=[d.pubout(a[0],1,7*10**6,b'y')]); run_(12,F1,0); c1=RA.sync(ca,_S(F1))[0]
F2=N_.fork(len(N_)); F2.add(outs=[d.pubout(a[0],2,9*10**6,b'z')],work=50); run_(30,F2,0); c2,tr,st=RA.sync(c1,_S(F2)); print('honest fork, equal roots:',st,'coins held',sorted(y[1] for y in RA.recs(c2)[0].coins.values()),'true',sorted(y[1] for y in d.Rec(a[0]).scan(F2,16,c2['a']).coins.values()))
y=d.Body(n=1,vbal=0,branch=1,expiry=0,x=0,id=Z,lane=Z,A=[Z],memo=b'',e=0,pairs=[(Z,Z)],fee=0,cmchg=Z,pin=None,sec=b'').bytes(); y=(B(30000,4)+(B(len(y),4)+Z+y)*30000+B(0,8))*8+bytes(64); sys.stdout.flush(); pid=os.fork()
if not pid: nc=L.blob_ok(y,I8(len(y))); nc>=0 and build(flagst([],30),y,30,b'',nc,cap=10,trees=0); os._exit(nc>=0)
print('240,000 tiny bodies: exit',os.waitpid(pid,0)[1])
