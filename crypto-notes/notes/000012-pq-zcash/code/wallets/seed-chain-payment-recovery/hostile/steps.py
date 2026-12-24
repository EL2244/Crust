# steps in an epoch tree: values that share a followed nullifier's top 40 bits fill 1 to 4 row ends, and the router points at each near row in turn
from liars import *
setup(lgE=7,lag=40,lgL=8,ledger=1); Q.rclear=10**9; r=random.Random(11); T=r.randbytes(5); x=r.randbytes(27)+T
class St:
    sec=0
    def __init__(s,f,j): s.f,s.j=f,j
    def router(s,f,whole): y=[s.f['rt'][5*i:5*i+5] for i in range(s.f['nr'])]; return b''.join(B(I(T)+1,5) if i>s.j and e==T else e for i,e in enumerate(y))
    def ask(s,t,pl): return [s.f['H'][p*RW:p*RW+RW] for p in pl]
def trace(f,j,off):
    R=Reader([d.Acct(b'a',0)],off=off); R.z,R.ctr,R.tr=Z,0,[]; R.dn,R.upb,R.t=[collections.defaultdict(int) for _ in range(3)]; R.inf={0:(f['s'],f['cap'],Z)}; c=dict(fr={},park=set())
    R.ftrip(c,St(f,j),0,[(0,-1,b'n',Z,x)],16); y=c['fr'][b'n'][0]; return [n for _,n in R.tr],y
for m in (24,48,72,96):
    w=[r.randbytes(32) for _ in range(3000)]+[r.randbytes(27)+T for _ in range(m)]; f=mkfile(S(Z+b''.join(w)+bytes(1400)),len(w),Z,0)
    near=[i for i in range(f['nr']) if k40(f['H'][i*RW:i*RW+32])<=I(T)<=k40(f['H'][i*RW+768:i*RW+800])]
    for off in ((),('turns',)):
        o=[trace(f,j,off) for j in near]; print(len(near),'near rows, rule','off' if off else 'on ','batches by starting row',[a for a,_ in o],'one row kept',len({y for _,y in o})==1 and o[0][1] is not None)
