# liars, forks, stale caches, copies and junk against the reader, with the wallet on it.  liars.py WORLDS MODE[,MODE].. ; modes ledger1 aim cut top perm probe off size, or a reader test to switch off
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../reader')
from sync import *
import random,collections
from multiprocessing import Pool
def twin(y,r,R,kind,h):   # a ground copy of cell r of y (A agrees on 24 bits; 64 for 'W' and 'off'), accepted without a check as a payer's own bundle
    v=d.View(y,r); f,k,l,dt=d.shape(v); c=d.cut(v); n=2 if kind=='wide' else len(y.A); f2=1-f if kind=='type' else f; l2=d.lay(n,f2); m=bytearray(R.randbytes(32*l2[5])); m[0]=11; m[1:l2[0]]=B(f2,l2[0]-1); m[l2[0]:l2[0]+16]=c[3]+c[4]
    if f and f2: m[l2[1]:l2[1]+8]=c[5]
    if kind=='off': m+=bytes(32)
    q=8 if kind in('W','off') else 3
    return d.Body(n=4*n,vbal=0,branch=1,expiry=y.expiry,x=0,id=Z,lane=Z,A=[v.A[:q]+R.randbytes(32-q)]+[R.randbytes(32) for _ in range(n-1)],memo=bytes(m),e=ep(h),pairs=[(R.randbytes(32),R.randbytes(32)) for _ in range(4*n)],fee=1,cmchg=R.randbytes(32),pin=None,sec=b'')
_S=Server
class Server(_S):   # ledger I: some units have no proof yet
    def feed(s,k): x=_S.feed(s,k); return x if P.ledger==2 or (k*7+s.tip)%4 else x[:2]+(None,x[3])
class Liar(Server):
    def __init__(s,n,R,kinds,p,alt): Server.__init__(s,n); s.R,s.k,s.p,s.alt=R,kinds,p,alt; s.sh=R.randrange(1,4); s.calls=0; s.named=[]; s.od={}
    def on(s,k): return k in s.k and s.R.random()<s.p
    def headers(s,a):
        x=Server.headers(s,a); s.calls+=1
        if 'probe' in s.k: x=[x[-1:],x[8:] or x,Server.headers(s,max(a-40,0)),(Server(s.alt).headers(a) if s.alt else x),x[:-1] or x][s.k['probe']%5]
        s.named.append(a); return x
    def parents(s,x,k):
        try: y=Server.parents(s,x,k)
        except ValueError: return Server(s.alt).parents(x,k)
        return y[-1:] if s.on('deny') else y
    def bodies(s,k):
        y=Server.bodies(s,k)
        if s.on('deny'): return None
        if s.on('spoil'): y=bytearray(y); y[s.R.randrange(len(y))]^=1<<s.R.randrange(8); y=bytes(y)
        if s.on('alt') and s.alt and len(s.alt)>=8*k+8: y=Server(s.alt).bodies(k)
        if s.on('swap'): y=Server.bodies(s,max(k-1,0))
        return y
    def off(s,k): w=Server.off(s,k); return {t:v+s.sh for t,v in w.items()} if 'off' in s.k else w
    def feed(s,k):
        x=Server.feed(s,k)
        if s.on('feed'):
            i=s.R.choice([j for j in range(4) if x[j]]); y=bytearray(x[i]); y[s.R.randrange(len(y))]^=1<<s.R.randrange(8); x=x[:i]+(bytes(y),)+x[i+1:]
        if s.on('altfeed') and s.alt and len(s.alt)>=8*k+8: x=Server(s.alt).feed(k)
        if s.k.get('aim'):
            u=s.n.unit(k); n=u['n']; c=u['c']; e=lambda i:bytes(c[i])[:40]; m=s.k['aim']; s._t={}
            if m==1:
                od=s.od[k]=[i for i in range(n) if c[i].W&0xffffff not in s.tg]; l=S(40*n+64); x=x[:2]+(l[:L.enc((Cut*(n+1))(*[c[i] for i in od]),len(od),k,l)],x[3]) if len(od)<n else x
            else: g=lambda i:[j for j in range(n) if e(j)==e(i)]; s.od[k]=[g(i)[s.sh%len(g(i))] if m==2 else g(i)[len(g(i))-1-g(i).index(i)] for i in range(n)]
        if P.ledger==1 and s.k.get('perm'):   # a real prover may order equal keys as it likes
            u=s.n.unit(k); n=u['n']; c=u['c']; ky=lambda e:(e.D,e.lgc,e.ty,e.lng,e.n>>24 if e.ty else (e.W&0xffffff,e.n>>48)); od=sorted(range(n),key=lambda i:(next(j for j in range(i+1) if ky(c[j])==ky(c[i])),-i)); s.od[k]=od
            c2=(Cut*(n+1))(*[u['c'][i] for i in od]); l=S(40*n+64); l=l[:L.enc(c2,n,k,l)]; c3=(Cut*(n+1))(); L.dec(l+bytes(16),I8(len(l)),k,c3,n+1,(C.c_int*3)()); TRUE.add(tup(u['roots'],x[3][32:],l,c3,n)); x=x[:2]+(l,x[3]); s._t={}
        return x
    def table(s,t):
        if not(s.k.get('perm') or s.k.get('aim')) or t[0] not in 'FA': return Server.table(s,t)
        o=[]; e=1<<P.lgE-3
        for k in range(t[1]*e,min(t[1]*e+e,s.tip//8)):
            u=s.n.unit(k); p=[0]
            for i in range(u['n']): p.append(p[-1]+PT[u['c'][i].ty][u['c'][i].lgc]*(t[0]=='A' or u['c'][i].ty))
            o+=[u[t[0]][p[i]*RW:p[i+1]*RW] for i in s.od.get(k,range(u['n']))]
        return b''.join(o),RW
    def opening(s,k):
        y=_S(s.n).opening(k)
        if s.on('feed'): y=bytearray(y); y[s.R.randrange(len(y))]^=1<<s.R.randrange(8); y=bytes(y)
        if s.on('altfeed') and s.alt and len(s.alt)>=8*k+8: y=Server(s.alt).opening(k)
        return y
    def finfo(s,f): z,c,p=Server.finfo(s,f); return (max(z//24*24-3-24*s.R.randrange(2),0) if 'size' in s.k else z),c,p
    def ask(s,t,pl):
        if s.on('deny') or s.k.get('perm') and t[0]=='A' and s.R.random()<.6 or s.k.get('aim')==3 and s.R.random()<.3: return None
        if 'off' in s.k and s.k['off'] and t[0] in 'FA': pl=[p-s.sh for p in pl]
        o=Server.ask(s,t,pl); n=max(len(s.table(t)[0])//s.table(t)[1],1)
        for i in range(len(o)):
            if s.on('spoil'): y=bytearray(o[i]); y[s.R.randrange(len(y))]^=1; o[i]=bytes(y)
            if s.on('swap'): o[i]=Server.ask(s,t,[(pl[i]+s.R.choice([-2,-1,1,2]))%n])[0]
            if s.on('dup'): o[i]=o[s.R.randrange(len(o))]
            if s.on('alt') and s.alt and t[0] in 'FA': o[i]=Server(s.alt).ask(t,[pl[i]])[0]
        return o
    def clear(s,t,lo,hi):
        y=Server.clear(s,t,lo,hi)
        if s.on('swap') and hi-lo>1: i=s.R.randrange(hi-lo-1); y=y[:i*RW]+y[i*RW+RW:i*RW+2*RW]+y[i*RW+RW:]
        return y
def run(a):
    seed,MU=a; r0=random.Random(seed+99); setup(lgE=7,lag=40,lgL=7,ledger=1 if 'ledger1' in MU else 2); Q.rclear=300; Q.deep=32; Q.cut=2 if 'aim' in MU else 8 if 'cut' in MU else 64; Q.clear=r0.choice([800,8000]) if 'aim' not in MU else 1; Q.small=r0.choice([0,6,12]); d.SIG.clear(); r=random.Random(seed); L.seed(C.c_uint64(seed+1)); S=collections.Counter(); off=[m for m in MU if m in('class','held','pads','newkeys','edge','index')]
    A=[[d.Acct(b'w%d-%d'%(seed,w),i) for i in range(2)] for w in (0,1)]; N_=Node(); Rd=[Reader(x,off=off) for x in A]; ad=[[A[w][i].addr(r.getrandbits(56))[0] for i in (0,0,1)] for w in (0,1)]
    for _ in range(24): N_.add(raw=junk(len(N_)+10,2) if len(N_)>12 else [])
    ca=[[blank(16)],[blank(16)]]; ho=[d.Host(A[w][0],16) for w in (0,1)]; waiting=[]; N_.add(outs=[d.pubout(A[w][0],i,10**8,b'%d'%i) for w in (0,1) for i in (0,1,2)]); old=None; vw=[]
    def truth(w,n,ch): return all(x.state()==d.Rec(x.a).scan(ch,16,n['a']).state() for x in Rd[w].recs(n))
    while len(N_)<420:
        if r.random()<.08: old=N_; N_=N_.fork(max(26,len(N_)-r.choice((1,3,9,17,30,60)))); N_.add([x for x in waiting if r.random()<.8],work=200); S['forks']+=1
        for _ in range(r.randint(1,9)):
            h=len(N_); cp=[twin(x[0],r.randrange(len(x[0].A)),r,r.choice(['same','same','wide','type','W','off']),h) for x in waiting[-4:] if x[0].expiry>=h and r.random()<.3 for _ in range(r.choice([1,1,3]))]
            fs=[x for x in waiting[-8:] if r.random()<.5]; N_.add(fs,raw=junk(h,r.choice((0,1,4)),r.choice((0,0,0,1,2,3)),r.choice((600,3000)))+cp+[twin(x[0],0,r,'W',h) for x in fs if 'aim' in MU and x[0].expiry>=h and not N_.valid(x) and r.random()<.5])
        w=r.randrange(2); x=r.random(); c=blank(16) if x<.08 else r.choice(ca[w]) if x<.3 else ca[w][-1]; z=r.randbytes(32)
        ks={k:1 for k in r.sample(['feed','altfeed','deny','spoil','swap','dup','alt'],2)}
        for k,v in(('off',r.randrange(2)),('probe',r.randrange(5)),('size',1),('perm',1),('aim',r.choice([1,2,2,3,3]))):
            if k in MU and r.random()<.3: ks={k:v}
        lie=r.random()<.6; sv=Liar(N_,r,ks,r.choice([.03,.1,.4]),old) if lie else Server(N_); bump=0; sv.tg={I(y[0].A[0][:3]) for y in waiting[-3:]}
        if 'top' in MU and r.random()<.3:   # an invalid top with work: echoes, unmined and rival forms, omissions
            F=N_.fork(max(26,len(N_)-r.choice((0,2,5,12,20,45)))); lie=0; S['tops']+=1
            for i in range(len(N_)-len(F)+r.choice((1,4,12,30))): F.add(raw=junk(len(F),r.choice((0,0,2)))+[y[0] for y in waiting[-8:] if y[0].expiry>=len(F) and r.random()<.2],work=1 if i else N_.bl[-1]['work']-F.bl[-1]['work']+1)
            sv=Server(F); bump=F.bl[-1]['work']-N_.bl[-1]['work']+1
        try: n,tr,st=Rd[w].sync(c,sv,z)
        except IndexError:
            import traceback; S['fault '+str([(f.name,f.lineno) for f in traceback.extract_tb(sys.exc_info()[2])][-4:])+str(ks)]+=1; continue
        bump and N_.add(work=bump); S['bodies']+=any(y[1]=='bodies' for y in tr); S['clear']+=any(y[1]=='clear' for y in tr); S['sync']+=1; S[st.split()[0]]+=1; ca[w].append(n)
        if lie:
            s2=Liar(N_,r,{},0,None); t2=Rd[w].sync(c,s2,z)[1]
            if not set(sv.named)<=set(s2.named) and ks.get('probe',0) not in(3,4): S['FLAG lower height named']+=1
            # the trace is compared with that of one honest server, so lies that change the tip (probe 3, 4) or supply other lists than it does (perm, aim 1, altfeed on ledger I) are left out
            if tr!=t2[:len(tr)] and ks.get('probe',0) not in(3,4) and 'perm' not in ks and ks.get('aim')!=1 and not('altfeed' in ks and P.ledger==1): S['FLAG trace differs before any alarm '+','.join(sorted(set(ks)&{'off','probe','size'}))]+=1
        if n['a'] is not None and n['a'] in n['ends'] and n['a']<=len(N_) and n['ends'][n['a']]['rt']==N_.rt(n['a']) and not truth(w,n,N_): S['FLAG wrong']+=1
        if st!='ok' or n['tip']<44: continue
        RR=Rd[w].recs(n)
        if not ready(n,RR[0]): S['FLAG ok but not ready']+=1; continue
        co=[i for i,y in RR[0].coins.items() if i not in RR[0].spent]; pub=co[0] if co and r.random()<.4 else None
        p=ho[w].send(Light(n),[(y,r.randint(4,40)*10000,b't') for y in r.sample(ad[1-w],r.choice((1,1,2)))]*(not pub),r.randbytes(8),pub=pub,R=RR[0]); ho[w].lost=False
        if not isinstance(p,str): y=d.press(p); S['press']+=1; S['FLAG refused' if not bump else 'refused on a false top']+=isinstance(y,str); waiting.append(d.form(p,p.b+(p.b&1))); vw.append((w,p,copy.deepcopy(Rd[w].recs(n,hi=p.b)[0].state()[:4])))
    N_.add(work=5000); As={y.A[0] for b in N_.bl for y in b['bodies']}
    for w,p,v in vw:
        if p.head['A'][0] in As: S['views']+=1; S['FLAG view']+=v!=d.Rec(A[w][0]).scan(N_,16,p.b).state()[:4]
    for w in (0,1):
        for c in ca[w][1:][-14:]:
            S['final']+=1
            for _ in range(3):
                c,tr,st=Rd[w].sync(c,Server(N_),r.randbytes(32))
                if st=='ok': break
            if st!='ok': S['FLAG stuck on a true server: '+st[:9]]+=1
            elif not truth(w,c,N_): S['FLAG wrong']+=1
    # short cuts that share a key with another short cut
    pt=collections.Counter((u['c'][i].D,u['c'][i].lgc,u['c'][i].ty,u['c'][i].W&0xffffff,u['c'][i].n>>48) for k in range(len(N_)//8) for u in [N_.unit(k)] for i in range(u['n']) if not u['c'][i].lng); S['FLAG short twice']+=sum(v-1 for v in pt.values())
    return +S
if __name__=='__main__':
    with Pool(int(os.environ.get('JOBS',1))) as pl:
        for a in sys.argv[2:]:
            S=collections.Counter()
            for s in pl.imap_unordered(run,[(i,set(a.split(','))) for i in range(int(sys.argv[1]))]): S+=s
            print(a,{k:v for k,v in sorted(S.items()) if k[:4]!='FLAG'},'FLAGS',{k[5:]:v for k,v in sorted(S.items()) if k[:4]=='FLAG'},flush=True)
