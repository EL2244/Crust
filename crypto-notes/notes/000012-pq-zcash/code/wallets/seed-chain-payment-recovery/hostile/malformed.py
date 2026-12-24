# aimed scenes on the reader: empty headers, a held row across a fork, malformed answers, hostile bodies
from liars import *
import signal
setup(lgE=7,lag=40,lgL=7); Q.rclear=300; Q.deep=32; Q.small=0; r=random.Random(1); L.seed(C.c_uint64(5))
a,b=[d.Acct(b'a',i) for i in range(2)],[d.Acct(b'b',i) for i in range(2)]; s=b[0].addr(5)[0]; N_=Node(); h=d.Host(a[0]); o=d.pubout(a[0],0,10**9,b'x')
def run_(n,ch=None,k=3):
    ch=ch or N_
    for _ in range(n): ch.add(raw=junk(len(ch),k) if len(ch)>24 else [])
def pay(ch,to,c,**k): p=h.send(ch,to,c,**k); d.press(p); return d.form(p,p.b)
run_(20); N_.add(outs=[o]); run_(20); N_.add([pay(N_,[],b'1',pub=o[0])]); run_(20); N_.add([pay(N_,[(s,50000,b'')],b'2')]); run_(330)
R=Reader(b); c,tr,st=R.sync(blank(16),Server(N_)); print('first sync',st,c['a'],'passes',sum(isinstance(x[0],int) for x in tr)); run_(16)
class E(Server):
    q=[]
    def headers(s,g): s.q.append(g); return Server.headers(s,g) if g<100 else []
print('empty headers:',R.sync(c,E(N_))[2],E.q)
# a row held above an epoch end, re-mined below it
while len(N_)%128!=118: run_(1)
c=R.sync(c,Server(N_))[0]; f=pay(N_,[(b[0].addr(6)[0],60000,b'')],b'3'); F1=N_.fork(len(N_)); run_(11,F1); F1.add([f]); run_(12,F1)
class D2(Server):
    def ask(s,t,pl): return None if t[0]=='A' and t[1]==len(s.n)>>7 else Server.ask(s,t,pl)
c1,tr,st=R.sync(c,D2(F1)); print('held row, fork 1:',st,'held',len(c1['held'])); F2=N_.fork(len(N_)); run_(3,F2); print(' mined',F2.add([f],work=99)); run_(30,F2)
for i in range(3): c1,tr,st=R.sync(c1,Server(F2)); print(' true server, try',i,st,c1['a']); run_(40,F2)
# malformed answers must not crash the reader; cases that end in ok or in a crash are printed
base=R.sync(blank(16),Server(N_,200))[0]
def mk(name,fn): return type('X',(Server,),{name:lambda s,*x:fn(getattr(Server,name)(s,*x))})(N_)
T_=[('ask',lambda y:y[:-1]),('ask',lambda y:[q[:100] for q in y]),('ask',lambda y:[b'\xff'*len(q) for q in y]),('ask',lambda y:[]),('feed',lambda y:(b'',)+y[1:]),('feed',lambda y:y[:2]+(b'',y[3])),('feed',lambda y:y[:3]+(b'',)),('feed',lambda y:(y[0],y[1]*40)+y[2:]),('public',lambda y:y+b'1'),('finfo',lambda y:(2**40,)+y[1:]),('finfo',lambda y:(-5,)+y[1:]),('finfo',lambda y:(y[0],y[1]*999,y[2])),('finfo',lambda y:y[:2]+(b'',)),('router',lambda y:b''),('router',lambda y:y[::-1]),('router',lambda y:y*50),('headers',lambda y:[q[:50] for q in y]),('headers',lambda y:[q+bytes(4000) for q in y]),('headers',lambda y:y[:1]),('start',lambda y:([],)+y[1:]),('start',lambda y:(y[0]*9,)+y[1:]),('off',lambda y:{'F':-9,'A':10**12}),('off',lambda y:{}),('clear',lambda y:None),('finfo',lambda y:(2**63-1,)+y[1:]),('finfo',lambda y:(0,)+y[1:])]
for i,(nm,fn) in enumerate(T_):
    for lab,cc in(('kept',base),('blank',blank(16))):
        sys.stdout.flush(); pid=os.fork()
        if not pid:
            signal.alarm(300)
            try: x=R.sync(cc,mk(nm,fn))[2]
            except BaseException as e: x='CRASH '+type(e).__name__
            if x[:2] in('ok','CR'): print(' malformed',i,nm,lab,x,flush=True)
            os._exit(0)
        z=os.waitpid(pid,0)[1]
        if z: print(' malformed',i,nm,lab,'SIGNAL',z&127,flush=True)
# hostile bodies: mutated blobs into blob_ok + build
Q.cut=0; Q.clear=10**9; bad=collections.Counter(); blob=max((N_.unit(k)['blob'] for k in range(20,50)),key=len)
def big(nb,n=1,mw=0,ex=900): y=d.Body(n=n,vbal=0,branch=1,expiry=ex,x=0,id=Z,lane=Z,A=[Z]*(-(-n//4)),memo=bytes(32*mw),e=0,pairs=[(Z,Z)]*n,fee=0,cmchg=Z,pin=None,sec=b'').bytes(); return (B(nb,4)+(B(len(y),4)+Z+y)*nb+B(0,8))*8+bytes(64)
cases=[('100K bodies a block',big(100000)),('n 65,535',big(1,65535)),('n 8,000',big(1,8000)),('memo 65,535',big(1,4,65535)),('n 0',big(3,0))]+[('mut',None)]*400
for nm,y in cases:
    if y is None:
        y=bytearray(blob)
        for _ in range(r.choice([1,1,2,8])): i=r.randrange(len(y)) if r.random()<.5 else r.randrange(60); y[i]=r.choice([0,255,r.randrange(256)])
        y=bytes(y[:r.randrange(len(y))] if r.random()<.1 else y)
    sys.stdout.flush(); pid=os.fork()
    if not pid:
        signal.alarm(300)
        try:
            nc=L.blob_ok(y,I8(len(y)))
            if nc>=0: build(flagst([],30),y,30,b'',nc)
            os._exit(0 if nc<0 else 1)
        except BaseException: os._exit(2)
    z=os.waitpid(pid,0)[1]; bad[nm,('SIGNAL %d'%(z&127)) if z&127 else ['refused','built','CRASH'][z>>8]]+=1
print('hostile bodies',dict(bad),flush=True)
