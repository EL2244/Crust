# joined run: the wallet (wallet.py) on this reader.  two wallets, clones, rollbacks, forks, restore from seed; Send uses the cache alone.  joined.py FROM:TO BLOCKS [real]
from sync import *
import random
setup(lgE=6,lag=15,lgL=8,ledger=int(os.environ.get('LEDGER',2))); real=len(sys.argv)>3; box=Real() if real else Ideal(); Q.rclear=0 if real else 300; Q.deep=15; Q.clear=8000; Q.share=1; Q.small=int(os.environ.get("SMALL",12)); Q.cut=int(os.environ.get("CUT",64))
class Late(Server):   # ledger I: the prover is some units late
    def feed(s,k): x=Server.feed(s,k); return x if P.ledger==2 or 8*k+s.tip%40<s.tip else (x[0],x[1],None,x[3])
class Liar(Late):   # lies in tables (both boxes), lists, offsets, tips; denials
    def __init__(s,n,r): Late.__init__(s,n,max(20,len(n)-r.choice((0,0,5,12)))); s.r=random.Random(r.random()); s.m=r.randrange(7); s.left=r.randrange(4)
    def table(s,t):
        if (t,2) not in s._t:
            x,w=Late.table(s,t); x=[x[i:i+w] for i in range(0,len(x),w)]
            for i in range(len(x)):
                if s.r.random()<.1 and s.m<3: x[i]=(x[i-1],s.r.choice(x),x[i][:9]+bytes([x[i][9%w]^1])+x[i][10:])[s.m][:w]
            s._t[t,2]=b''.join(x),w
        return s._t[t,2]
    def deny(s): s.left-=1; return s.m==3 and s.left<0
    def ask(s,t,pl): return None if s.deny() else Late.ask(s,t,pl)
    def answer(s,t,up): return None if s.deny() else Late.answer(s,t,up)
    def off(s,k): return {t:v+(s.m==4) for t,v in Late.off(s,k).items()}
    def feed(s,k):
        x=Late.feed(s,k); u=s.n.unit(k)
        if s.m!=5 or not u['n'] or s.r.random()<.7: return x
        o=S(40*u['n']+64); return x[0],x[1],o[:L.enc(C.byref(u['c'],48),u['n']-1,k,o)],x[3]
    def public(s,k): return Late.public(s,k)[85*(s.m==6):]
def echo(y,r,h):   # a stranger's copy of a shown body: same memo, 24 or 64 equal bits of each A
    z=d.Body.parse(y.bytes()); k=r.choice((3,3,8)); z.A=[a[:k]+r.randbytes(32-k) for a in z.A]; z.pairs=[(r.randbytes(32),r.randbytes(32)) for _ in z.pairs]; z.cmchg=r.randbytes(32); z.pin=y.pin; z.e=ep(h); tot['copy']+=1; return z
tot=dict(copy=0,lied=0,alarm=0,void=0,sync=0,bad=0,press=0,thin=0,mined=0,refused=0,evdiff=0,fork=0,stuck=0,filebad=0,strand=0,long=0); up=dn=0
for seed in range(*map(int,sys.argv[1].split(':'))):
    r=random.Random(seed); L.seed(C.c_uint64(seed+1)); A=[[d.Acct(b'w%d-%d'%(seed,w),i) for i in range(8)] for w in (0,1)]; C_=Node(); R=[Reader(a,box,off=os.environ.get('OFF','').split()) for a in A]; ad=[[A[w][i].show(r.getrandbits(56))[0] for i in (0,0,1)] for w in (0,1)]
    for _ in range(24): C_.add(raw=junk(len(C_)+10,2) if len(C_)>12 else [])
    ca=[[blank(16)],[blank(16)]]; ho=[[d.Host(A[w][0],16)] for w in (0,1)]; waiting=[]; C_.add(outs=[d.pubout(A[w][0],i,10**8,b'%d'%i) for w in (0,1) for i in (0,1,2)]); owed=[]
    while len(C_)<int(sys.argv[2]):
        if r.random()<.04: wk=C_.bl[-1]['work']; C_=C_.fork(max(26,len(C_)-r.choice((1,3,9,17,40,105)))); tot['fork']+=1; C_.add(work=wk-C_.bl[-1]['work']+1)
        for _ in range(r.randint(1,9)):
            f=[x for x in waiting if r.random()<.7]; rs=C_.add(f,raw=[echo(x[0],r,len(C_)) for x in waiting if r.random()<.03 and x[0].expiry>=len(C_)]+junk(len(C_),r.choice((0,1,5)),r.choice((0,0,0,0,1,2,3)),r.choice((600,3000,20000)))); tot['mined']+=rs.count(None); waiting=[x for x in waiting if x[0].expiry>len(C_)]
        w=r.randrange(2); x=r.random(); c=blank(16) if x<.08 else r.choice(ca[w]) if x<.3 else ca[w][-1]; h=d.Host(A[w][0],16) if x<.08 else r.choice(ho[w]).copy() if x<.3 else ho[w][-1].copy()
        lie=r.random()<.35; n,tr,st=R[w].sync(c,Liar(C_,r) if lie else Late(C_),B(r.getrandbits(256),32)); tot['sync']+=1; up+=sum(R[w].upb.values()); dn+=sum(R[w].dn.values()); ca[w].append(n); RR=R[w].recs(n)
        if lie:
            tot['lied']+=1; tot['alarm']+=st[0]=='a'; tot['void']+=st[0]=='v'; tot['bad']+=n['a'] is not None and st!='void headers' and any(a.state()!=d.Rec(a.a).scan(C_,16,n['a']).state() for a in RR[:2]); continue
        if st!='ok' or n['a']<(len(C_)-3)//8*8: tot['stuck']+=1; 'OFF' in os.environ or print('stuck',seed,len(C_),st,tr); continue
        tot['bad']+=any(a.state()!=d.Rec(a.a).scan(C_,16,n['a']).state() for a in RR[:2]); b=C_.base(); b+=b&1
        tot['filebad']+=(b in n['ends'])*sum(n['fr'].get(m,{}).get(f) is None for a in RR for m,y in a.notes.items() if y['v']>=P.v0 and m not in a.spent for f in range(y['h']>>P.lgE,ep(b)))+len(n['park']-{m for a in RR for m in a.spent})
        if b<32: continue
        if b not in n['ends'] or not ready(n,RR[0]): tot['gate']=tot.get('gate',0)+1; continue
        co=[i for i,y in RR[0].coins.items() if i not in RR[0].spent and y[0]<b]; to=[(y,r.randint(4,40)*10000,b't') for y in r.sample(ad[1-w],r.choice((1,1,1,2,3)))]; coin=B(r.getrandbits(64),8); pub=co[0] if co and r.random()<.5 else None
        h2=h.copy(); p=h.send(Light(n),to*(not pub),coin,pub=pub,R=RR[0]); ho[w].append(h)
        if isinstance(p,str): tot[p]=tot.get(p,0)+1; continue
        tot['evdiff']+=p.rq!=h2.send(C_,to*(not pub),coin,pub=pub,R=RR[0]).rq; y=d.press(p); tot['press']+=1; tot['thin']+=sum('ch' in q for q in p.pays); tot['refused']+=isinstance(y,str); h.lost=False
        if not isinstance(y,str): waiting.append(d.form(p,p.b+(p.b&1))); owed.append((1-w,p))
    for _ in range(20): C_.add()
    for w in (0,1):   # restore from seed
        n,tr,st=R[w].sync(blank(16),Server(C_)); RR=R[w].recs(n); tot['bad']+=st!='ok' or any(a.state()!=d.Rec(a.a).scan(C_,16,n['a']).state() for a in RR); got={m for a in RR for m in a.notes}; As={y.A[0] for b in C_.bl for y in b['bodies']}
        tot['strand']+=sum(d.cmv(t['rcm'],t['pk'],t['psi'],t['v']) not in got for v,p in owed if v==w and p.head['A'][0] in As for q in p.w['cells'] for t in q['acts'] if not t['sp'] and t['v'])
    tot['long']+=sum(u['c'][i].lng for k in range(len(C_)//8) for u in [C_.unit(k)] for i in range(u['n']))
print(os.environ.get('OFF',''),'ledger',P.ledger,'real' if real else 'ideal',tot,'row sizes seen',list(SZ),'MB up %.1f down %.1f'%(up/1e6,dn/1e6))
