# wallet.py: files, wallet, plan, device, host.
from ledger import *
RB,LB=ev('RB',30),ev('LB',30); TX='memo %d.%d'%(RB,LB); assert 16<RB<33 and 12<LB<33      # widths of r and lb name the text
KM=Kem(ev('KEM',1024)); PAR=G('par',PID,TX,KM.a,n=8); LP=KM.ct+34+LB; BACK,LF,TAIL=ev('BACK',1),ev('LF',4),ev('LIFE',min(20,LA//2)); BUILD=G('build',[re.sub(r'\s*#.*','',open('%s/%s.py'%(HERE,x)).read()) for x in('primitives','ledger','proofs','wallet')])      # KEM: 768 or 1024; full size: BACK 10, LF 1,024, TAIL 20
he=functools.lru_cache(999)(lambda ek:hl('en',ek,1<<32|len(ek),32)); sstr=lambda s:s['par']+s['pk']+s['ek']+s['lb']; fp=lambda s:(lambda d:hl('en',d,len(d),32))(s['sa']+sstr(s))
sok=lambda a:{k:type(v) is bytes and len(v) for k,v in a.items()}==dict(par=8,pk=64,ek=KM.ek,lb=LB,sa=32)      # a string has one form
class Acct:      # a file and what vr gives
    def __init__(s,t,leaves,vr): s.t,s.lv,s.vr=t,leaves,vr; s.rp,s.pp=ptree(dict(enumerate(leaves))); s.hv=G('hv',vr,n=64); s.kd=h('po',s.rp,s.hv,2**t-1); s.ok,s.hk,s.og=s.g('ok'),s.g('hk'),G('og',vr); s.K={}
    par=PAR; g=lambda s,r,*a,n=32:G(r,s.vr,s.par,*a,n=n); g1=lambda s,r,x,n:G(r,s.vr+s.par+x,n=n)      # g1: one field, one block
    def kem(s,i):
        if len(s.K)>99: [L.rel(k) for k,_ in s.K.values()]; s.K.clear()
        if i not in s.K: s.K[i]=KM.gen(s.g('kg',i,n=64))
        return s.K[i]
    def keys(s,kind,x): y=s.g1(dict(u='ad',c='cg',h='mh')[kind],x,n=100); s.i=y[96]%8; return y[:32],y[32:64],y[64:96]      # u address: bl, nk, sa; c change; h handle: bl, nk, rcm
    def string(s,u): u=G('au',s.hk,s.par,u,n=LB) if type(u) is int else u; b,k,a=s.keys('u',u); return dict(par=s.par,pk=pkf(s.kd,b,k),ek=s.kem(s.i)[1],lb=u,sa=a)      # u: lb, or a number that stands for fr
    def part(s,a,v,tx,r,x,al): ct,k=KM.enc(a['ek'],G('ec',s.og,a['par'],a,r,x)); K=Kf(a,ct,k); p=X(le(v,7)+tx,h('pd',K+al,b'',x))+ct+X(z(a['lb'],LB+3),G('hd',k,a['par'],he(a['ek']),al,x,n=LB+3)); return p,owf(h('ch',K+al,lam(p),x)[:32],a['pk']),K
    def handle(s,r): r=G('ah',s.hk,PAR,r,n=12) if type(r) is int else r; b,k,c=s.keys('h',r); return owf(c,pkf(s.kd,b,k)),r
    def rc0(s,r,w,seal): d=r+le(w,7)+seal; return h('ch',s.ok,hl('en',d,3<<32|len(d)))[:32]
    scan=lambda s,f:list(s.scan1(f))
    def scan1(s,f):      # notes (J, kind, id, rcm, v, text or records) of one form
        for x,p in enumerate(f.parts):
            al=f.al[x//2]; tst=lambda k,i,rc,v:0<=v<LIM and cmf(owf(rc,pkf(s.kd,*s.keys(k,i)[:2])),al,x%2,v)==f.cm[x]
            if x<1 and len(p)==RB+16+58*(f.n-1):      # r1|seal|y|r2
                r=p[:RB-16]+p[-16:]; w=X(p[-32:-16],h('pd',s.ok,al+p[-16:])); p=p[RB-16:-32]
                if not any(w[7:]):
                    rc=s.rc0(r,num(w),p); v=num(w)-f.fee
                    if tst('c',r,rc,v): yield x,'c',r,rc,v,X(p,s.g1('sl',r,n=len(p)))
            if x and len(p)==LP:      # zeros and i on ALL keys, then the tail twice, on keys that fit or dummies (calls are even; Python's clock is not)
                c=[]
                for i in range(8): dk,ek=s.kem(i); k=KM.dec(dk,p[31:-3-LB]); y=X(p[-3-LB:],G('hd',k,PAR,he(ek),al,x,n=LB+3)); s.keys('u',y[:LB]); c.append((any(y[LB:]) or s.i!=i,y[:LB],k))
                for i,(no,u,k) in enumerate(sorted(c)):
                    if i<2 or not no: yield from s.tail(f,x,'u',u,k,tst)*(not no)
    def tail(s,f,x,kind,u,k,tst): p,al=f.parts[x],f.al[x//2]; K=Kf(s.string(u),p[31:-3-LB],k); b=X(p[:31],h('pd',K+al,b'',x)); rc=h('ch',K+al,f.lam[x],x)[:32]; v=num(b[:7]); return [(x,kind,u,rc,v,b[7:])]*(tst(kind,u,rc,v%LIM) and v<LIM)
def Kf(a,ct,k): d=a['sa']+ct+he(a['ek'])+a['pk']+a['lb']; return G('k1',k,a['par'],hl('en',d,2<<32|len(d)))      # addresses share KEM keys; the digest binds the key to one address string
shared=lambda R:Acct(R[1],[x[0] for x in R[2]],G('vr',PID,R))      # R = (name, t, entries)
size=lambda n,R,br,p,x=0:9+2*(n>4 or R!=leastR(n))+len(leb(58*n+RB-42))+2*n-2+(n+1)//2*32+n*(W0+32+32*p)+16+RB+(58+LP)*(n-1)+7*D*(((n+1)//2-1>>lib(br).sd)+1)+3*D*R+x
def build(a,q):      # all groups from the request; host and device run it. a: the account of inputs and change
    bk=q.get('bk',[]); n=q['n']; c=(n+1)//2; kd=q['kd'] or a.kd; I,O,r,w=[],[None],q['r'],q['w']; must(2<=n<4096 and len(q['in'])==n==len(q['out'])+1 and len(q['th'])==c==len(q['seat']) and len(r)==RB and all(len(x)==32 for x in q['th']) and 0<=w<LIM and all(x is None or 0<=x<16 for x in q['seat']) and 0<=q.get('g',0)<c and 0<=min(q['cap'],q['lm'],q['exp']) and max(q['cap'],q['lm'])<2**64 and q['exp']<2**32 and 0<q['t']<17,'d.fmt')
    for i in q['in']+[None]*(n&1):
        o=dict(re=0,v=0,c=Z,bl=Z32,nk=Z32,rcm=Z32,al=Z32,j=0)
        if i: k,x,rc,v,al,j=i; must(0<=v<LIM and k in tuple('uch'),'d.fmt'); need('d.len',type(x) is bytes and(len(x),len(rc),len(al))==(dict(h=12,c=RB).get(k,LB),32,32)); b,nk,_=a.keys(k,x); o=dict(re=1,v=v,bl=b,nk=nk,rcm=rc,al=al,j=j,c=wd(cmf(owf(rc,pkf(kd,b,nk)),al,j,v),0))
        I.append(o)
    for x,o in enumerate(q['out'],1):
        if o[0]: must(len(o[0])==5 and o[0]['par']==PAR and KM.enc(o[0]['ek'],Z32) and 0<=o[1]<LIM and list(map(len,(o[2],o[0]['pk'],o[0]['lb'],o[0]['sa'])))==[24,64,LB,32],'d.fmt')
        else: must(len(o[1])==64 and len(o[2])==LP,'d.fmt')
    seal=X(J(z(le(2*LIM,7),58) if x in bk else le(o[1]+LIM,7)+fp(o[0])+o[2][:19] if o[0] else bytes(58) for x,o in enumerate(q['out'],1)),a.g1('sl',r,n=58*n)); ow=[owf(a.rc0(r,w,seal),pkf(a.kd,*a.keys('c',r)[:2]))]; vo=[w]+[o[1] if o[0] else 0 for o in q['out']]+[0]
    f=Form(br=q['br'],n=n,R=q['R'],vbal=q['vbal'],exp=q['exp'],tp=q['tp']); sm=ac=0; rm=2**q['t']-1; Gs=[]
    for g in range(c):
        sm+=I[2*g]['v']+I[2*g+1]['v']-vo[2*g]-vo[2*g+1]-q['vbal']*(g<1); o0=o0 if g else sm*(q['tp'][:1]==b'\1'); pe=0 if q['seat'][g] is None else 1<<q['seat'][g]; ac|=pe; rm>>=pe>0; cap=q['cap']*(g<1)
        Gs.append(dict(th=thw(q['th'][g],(sm-o0)%2**64,ac,rm),D=D0(ow[0]*(g<1),vo[2*g],cap,q['lm'],f.idw,I[2*g]['c'],I[2*g+1]['c']),pe=pe,w=vo[2*g],cap=cap,lm=q['lm']))
    f.a=[name(Bf(x['th'],x['D'],kd,n,g)) for g,x in enumerate(Gs)]; f.parts=[r[:-16]+seal+X(z(le(w,7),16),h('pd',a.ok,f.al[0]+r[-16:]))+r[-16:]]
    for x,o in enumerate(q['out'],1):
        al=f.al[x//2]
        if o[0]: p,y,_=a.part(*o,r,x,al); ow.append(y)
        else: _,y,p=o; ow.append(y)
        f.parts.append(p)
    f.cm=[None]+[cmf(ow[x],f.al[x//2],x%2,vo[x]) for x in range(1,n)]; return f,I,ow+[Z],vo,Gs,sm,rm
@functools.lru_cache(99)
def slk(c): b=buf(32); return L.gen(SA,c,48,b,32),b.raw
@functools.lru_cache(999)
def slsign(c,m): o=buf(SL); assert L.slh(SA,slk(c)[0],None,m,64,o,SL)==1; return o.raw
def cwords(cv,i):      # clear address i = account + 8 (ring word unused) + 16 dv: b0, b1, both words, dv|aw
    dv=le(i>>4,12); b=G('cb',cv[0],dv,PID*(~i>>3&1),1,n=64); x,y=tq(5,b[:32]) if i&8 else xR(b[:32],cv[2].kd),xS(b[32:],cv[1]); return b[:32],b[32:],x,y,dv+tq(2,x+y)
def plen(n,tp): b=bytes; return 99+len(enc([b(31),b(8),b(32),b(32),[[b(32),0,[[Z,Z32]]*16],0],[0]*9,Z,[['u',b(max(RB,LB)),Z32,0,Z32,0]]*n,[[dict(par=b(8),pk=Z,ek=b(KM.ek),lb=b(LB),sa=Z32),0,b(24)]]*n,tp,[[0,0]]*num(tp[1:2]),b(RB),[Z32,0]*n,Z32,[0]*n]))+14*24      # couriers pad to a length fixed by n, tp, 16 entries
pad=lambda x,n:(must(len(x)+4<=n,'pad'),z(le(len(x),4)+x,n*on('h.pad')))[1]; unpad=lambda x:x[4:4+num(x[:4])]
afp=lambda y:fp(y) if type(y) is dict else hl('en',J(y),4<<32|76,32); BLANK=ev('BLANK'); PADS={h('pp',b'',b'',i) for i in range(16)}      # fp of a string or a handle; BLANK=1: a request may blank a send record
class Device:      # a function of seed and request; log and screen are the user's
    def __init__(s,seed,press=lambda v:True): s.seed,s.press,s.log,s.brs=seed,press,[],BD      # brs: the branches of its image
    g=lambda s,u,k,*a,n=32:G('d'+u,s.seed,PID,*k,*a,n=n)
    bid=lambda s,P:P.bid; z=lambda s,k:lib(1).gen(s.seed,G('kn',k))
    def sign(s,P,k,*a): y=s.z(k); return P.approve(y[1],y[0],*a,s.bid(P))      # the tape reads ty, bid, m, g, k, z, G(request) under the key's own secret
    def ok(s,*v): need('d.press',s.press(v))
    who=lambda s,x:x if type(x) is int else(x[0][0],x[0][1],len(x[0][2]))      # on every screen: the account, or name, t, N
    def key(s,x): k=s.file(x)[1]; s.ok('key',k,s.who(x)); return s._key(k)      # Key, Pair, Join: a press each
    def view(s,x): need('d.acct',x in range(5)); k='s',x; s.ok('view',k); return [kleaf(*s._key(k))],s.g('vr',k)      # pairing of a host
    def ckey(s,x): s.ok('clear',x); return s.clear(x)
    c=lambda s,u,x,*a,n=32:G(u,s.seed,'net toy',x,*a,n=n); sig=lambda s,x,m:slsign(s.c('cs',x,1,0,n=48),m+tq(1,b'\1'+s.clear(x)[1]))      # cs, tv: answers of G on seed, role, network, account
    def clear(s,x): need('d.acct',x in range(5)); k='c',x; y=s._key(k); return s.c('tv',x),slk(s.c('cs',x,1,0,n=48))[1]+Z32,Acct(1,[kleaf(*y)],s.g('vr',k)),y      # tv, the signing key with its upgrade word (0), the ring file, Y and uw
    port=lambda s,x:pad(s.approve(unpad(x)),48000)
    def pair(s,nm): s.ok('pair',nm); return s._pair(nm)
    def join(s,x): y=s._join(x); s.ok('equal',y[0],s.who(x),x[1]); return y      # the place too
    _key=lambda s,k:(Fz(s.z(k)[0]),Z)      # Y and the upgrade word uw, which is 0
    _pair=lambda s,nm:(lambda k:[kleaf(*s._key(k)),s.g('pt',k)])(('m',G('lb',PID,nm)))
    def file(s,x):      # x: account number, or (X, place)
        if type(x) is int: need('d.acct',x in range(5)); k='s',x; return Acct(1,[kleaf(*s._key(k))],s.g('vr',k)),k,0
        (nm,t,en),p=x; en=list(en); need('d.place',type(p) is type(t) is int and 0<=p<len(en)); p<len(en) and en.__setitem__(p,s._pair(nm)); need('d.len',all(list(map(len,a))==[64,32] for a in en)); need('d.file',2<=t<=len(en)<=16 and all(a[0]<b[0] for a,b in zip(en,en[1:])) and all(a[0]!=h('pp',b'',b'',i) for i,a in enumerate(en))); need('d.pad',not PADS&{a[0] for a in en}); return shared([nm,t,en]),('m',G('lb',PID,nm)),p
    def _join(s,x): a,k,_=s.file(x); w=G('wd',a.kd,x[0]); return w,s.g('tau',k,w)
    def addr(s,x,u,tau=None): need('d.tau',type(x) is int or tau==s._join(x)[1]); need('d.len',type(u) is int or type(u) is bytes and len(u) in(12,LB)); need('d.hand',type(u) is int or len(u)==LB or type(x) is not int or x==4); a=s.file(x)[0]; y=a.string(u) if type(u) is int or len(u)==LB else a.handle(u); s.shown=s.who(x),afp(y),'handle' if type(y) is tuple else 'string'; return y
    def tkey(s,i): y=cwords(s.clear(i%8),i)[4]; s.shown=i%8,y,'clear'; return y
    def approve(s,raw):
        try: return s._approve(raw)
        except (KeyError,TypeError,IndexError,ValueError,AssertionError,AttributeError,OverflowError,RecursionError,struct.error,C.ArgumentError): raise Bad('d.fmt')
    def _approve(s,raw):
        q=dec(raw)[0]; need('d.keys',set(q)-{'bk'}==set('pid par br bid file n R t kd in out w cap lm vbal exp tp tin r th seat g k'.split()) and len(q['k'])==32 and any(q['k'])); need('d.enc',enc(q)==raw); must(q['br'] in s.brs,'d.br'); q['br']=BD.index(q['br'])+1; u=RU[q['br']-1]; need('d.type',(q['kd'] is None or len(q['kd'])==64) and all(x is None or x for x in q['in']+[o[0] for o in q['out']]) and q.get('bk',[1])==sorted(set(q.get('bk',[1])))!=[] and all(i>=0<=v for i,v in q['tin']) and not(q['kd'] and q['g'])); a,k,p=s.file(q['file']); P=lib(q['br']); f,I,ow,vo,Gs,sm,rm=build(a,q); g=q['g']; re=any(i['re'] for i in I); on_=[x for x in q['seat'] if x is not None]; ti,to=tpp(f.tp)
        need('d.pid',q['pid']==PID and q['par']==PAR); need('d.bk',all(0<x<f.n and q['out'][x-1][0] for x in q.get('bk',[]))); need('d.blank',BLANK or not q.get('bk')); need('d.own',k[0]=='s' or q['file'][0][2][p][0]==a.lv[p] and shared(q['file'][0]).kd==a.kd); need('d.dist',len({i['c'] for i in I if i['re']})==sum(i['re'] for i in I) and len(set(ti))==len(ti)); need('d.bid',q['bid']==s.bid(P)); need('d.bal',sm==0 and abs(f.vbal)<LIM and sum(v for _,v in q['tin'])+f.vbal==sum(v for _,v in to) and len(q['tin'])==len(ti)); need('d.R',leastR(f.n)<=f.R<=min(f.C,16))
        need('d.cap',u.PRC*size(f.n,f.R,f.br,1,extra(q))<=q['cap']<=q['w'] and q['lm']<2**56); need('d.sh',k[0]=='s' or re and f.idw==Z); need('d.kd',bool(q['kd'])!=re and(re or f.idw!=Z)); need('d.dep',k[0]!='s' or all(i%8==q['file'] for i,_ in q['tin']))
        rt=num(f.tp[:1]); need('d.route',not f.tp or u.ROUTES>>rt&1); need('d.exp',rt!=2 or q['exp']); cv=f.tp and k[0]=='s' and s.clear(k[1]); need('d.ring',rt!=1 or not re and q['kd']==cv[2].kd); k=('c',k[1]) if rt==1 else k
        need('d.seat0',re or q['t']==1 and on_==[0]==q['seat'][:1])
        if re: need('d.seat',q['t']==a.t==len(set(on_))==len(on_) and max(on_)<len(a.lv) and not any(x is not None for x in q['seat'][f.R:]) and q['seat'][g]==p)
        v=dict(pay=[(fp(o[0]),o[1],o[2]) for o in q['out'] if o[0]],vbal=f.vbal,tp=(ti,to),taken=sum(v for _,v in q['tin']),cap=q['cap'],last=1+(q['exp'] if rt==2 else min(q['lm']+LA-1,q['exp'] or 2**57)),br=BD[f.br-1],route=rt,own=[''.join(('ring+sig','sig')[j] for j in(0,1) if cv and cwords(cv,16*num(c[:12])+8*j)[4]==c and u.ROUTES&(6,4)[j]) for c,_ in to],file=k,who=s.who(q['file']),seat=(a.t,len(a.lv),p),m=f.m,par=q['par'],blank=q.get('bk',[])); must(s.press(v),'no press'); s.log.append((f.m,g,[i['c'] for i in I if i['re']],v))
        return enc([(re or rt==1) and s.sign(P,k,q['k'],f.m,g,G('rq',raw)+G('kn',k)),s.sig(q['file'],f.m) if rt==2 and k[0]=='s' else b''])
extra=lambda q:7*(q['vbal']!=0)+4*(q['exp']>0)+(lambda k:k and k+len(leb(k)))(len(q['tp'])+evl(q['tp']))
class Rel:      # release = form, stubs, bodies
    def __init__(s,f,b,ab): s.f,s.b,s.ab=f,b,ab
    wire=lambda s:fwire(s.f)+J(leb(len(x))+x for x in s.b+s.ab)
    def fill(s,S):
        cs=contents(S,s.f)
        for c in cs: c.body=s.b[c.g]; c.ab=s.ab[c.g] if c.g<len(s.ab) else None
        return cs
def rrel(b): r=Rd(b); f=rwire(r); x=Rel(f,[r.get(r.leb()) for _ in range(f.C)],[r.get(r.leb()) for _ in range(f.R)]); r.end(); return x
class Plan: pass
class Host:      # a function of file, chain, intent, fr, build; sc is a cache by block
    def __init__(s,dev,x=0,devs=None):      # solo: account x. Shared: x = R, devs by place (None: absent)
        s.x=x; s.devs=devs or [dev]; s.fx=lambda p:x if devs is None else [x,p]; s.a=Acct(1,*dev.view(x)) if devs is None else shared(x); s.cv=None; s.out=[]; s.ks={}; s.sc={}; s.held={}; s.K=[s]; s.made,s.void={},set(); s.mint=devs is not None or x==4
    def key(s,p):
        if p not in s.ks: d=s.devs[p]; s.ks[p]=d.key(s.fx(p)); must(kleaf(*s.ks[p])==s.a.lv[p],'key')
        return s.ks[p]
    def addr(s,fr,n=LB,tau=None,p=0): return s.devs[p].addr(s.fx(p),G('ar',s.a.hk,s.a.par,fr,n,n=n),tau)      # lb or a handle's r (12): coins under hk, fr
    def cview(s): s.cv=s.cv or s.devs[0].ckey(s.x); return s.cv
    coins=lambda s,S:sorted((i,q,c[1]) for q,c in S.ut.items() for i in(s.x+16*num(c[0][:12]),s.x+8+16*num(c[0][:12])) if cwords(s.cview(),i)[4]==c[0])      # Scan for coins
    def evid(s,p,sg,g=None,cv=None):      # openings, signature
        if not p.q['tin']: return []
        cv=cv or s.cview(); g=g or p.G[0]; w=[cwords(cv,i) for i,_ in p.q['tin']]
        return [g['th'][:32]+g['th'][40:44]+g['D']+cv[2].kd+J(y[0]+y[3] for y in w) if p.q['tp'][0]==1 else cv[1]+J(y[1]+y[2] for y in w)+sg]
    def found(s,S,t):
        B=S.b[t-T0].B
        if B.hd not in s.sc:
            m=S.mints(t-MD); o=[(i,['h',r,s.a.keys('h',r)[2],v,alm(t-MD,i),i%256],0,0) for i,(w,r,v) in enumerate(m) if s.mint and s.a.handle(r)[0]==w]; i=len(m)
            for f in B.fs: o+=[(i+x,[k,y,rc,v,f.al[x//2],x%2],tx,f) for x,k,y,rc,v,tx in s.a.scan(f)]; i+=f.n
            s.sc[B.hd]=[dict(t=t,i=i,o=y,v=y[3],tx=tx,f=f,c=wd(S.b[t-T0].lv[i][:W0],0)) for i,y,tx,f in o]
            for y in s.sc[B.hd]: y['kx']=kxf(s.a.keys(*y['o'][:2])[1],y['o'][2],y['c'])
        return s.sc[B.hd]
    nf=lambda s,o,f:name(yf(1,o['kx'],o['c'],f))
    def notes(s,S,l=None,live=1): return [o for t in range(T0,S.t if l is None else l) if S.b[t-T0].lv for o in s.found(S,t) if not live or not any(S.has(f,s.nf(o,f)) for f in range(era(t),era(S.t)+1))]
    bal=lambda s,S:sum(o['v'] for o in s.notes(S))
    def sent(s,S):      # sure records: in a form that files an own name
        A=s.notes(S,live=0); return [(o['f'].m,num(r[:7])%LIM,r[39:],r[7:39]) for o in A if o['o'][0]=='c' and any(s.nf(y,era(o['t'])) in sum(o['f'].nf,[]) for y in A) for r in(o['tx'][i:i+58] for i in range(0,len(o['tx']),58)) if any(r[:7])]
    def rows(s,S,l): return [(o,x,o['tx'][58*x-58:58*x]) for o in s.notes(S,l,0) if o['o'][0]=='c' for x in range(1,o['f'].n) if any(o['tx'][58*x-58:58*x-51])]      # records of every credited change below l
    def clear(s,S,l): return [(o['f'].m,o['f'].vbal,tpp(o['f'].tp)) for o in s.notes(S,l,0) if o['o'][0]=='c' and o['f'].tp]      # and their tp
    def rebuild(s,o,x,rc,st): must(st['par']==PAR,'par'); need('w.str',sok(st)); f=o['f']; al=f.al[x//2]; v=num(rc[:7])%LIM; K=s.a.part(st,v,bytes(24),o['o'][1],x,al)[2]; tx=X(f.parts[x][:31],h('pd',K+al,b'',x))[7:]; p,w,_=s.a.part(st,v,tx,o['o'][1],x,al); return None if fp(st)!=rc[7:39] else tx[:19]==rc[39:] and p==f.parts[x] and cmf(w,al,x%2,v)==f.cm[x]
    def kin(s):      # Restore: accounts 0-4, a press each
        if type(s.x) is int and len(s.K)<5: s.K+=[Host(s.devs[0],x) for x in range(5) if x!=s.x]
        return s.K
    def paid(s,S,pay,tout): return len({o['f'].m for k in s.kin() for o,x,r in k.rows(S,None) for a,v,_ in pay if(num(r[:7])%LIM,r[7:39])==(v,fp(a)) and k.rebuild(o,x,r,a)}|{y[0] for k in s.kin() for y in k.clear(S,None) if set(y[2][1])&set(tout)})      # mined forms with one of these rows
    look=lambda s,rows:True      # the user reads the rows; False: one of them is this debt
    def table(s,S): return [(k.x,o['t'],o['f'].m,num(r[:7])%LIM,r[7:39],r[39:],o['f'].m in u) for k in s.kin() for u in[{y[0] for y in k.sent(S)}] for o,x,r in k.rows(S,None)]+[(k.x,*y) for k in s.kin() for y in k.clear(S,None)]      # rows of every credited change, to the tip: account, height, m, v, fp, text, sure; then account, m, vbal, tp
    def plan(s,S,pay,fr,ins=None,sg=(0,),tin=(),tout=(),n=2,cap=0,far=0,exp=0,lent=0,R=0,br=None,blank=(),rt=2,pool=(),retry=0,ts=None,sweep=0,seen=0):      # pay: (string, v, text); tin: (address number, id, v); pool: checked forms; words: retry, ts = t* (a doubt), sweep, seen = like rows that were other debts
        a=s.a; br=br or brat(S.t)[1]; P=lib(br); l=max(S.t-BACK,T0); s.now(S,br,1); need('h.far',not(far and lent)); lm=far or l//LF*LF+2*LF; exp=exp or(lm+LA-1)*bool(tin and rt==2); rg=bool(tin) and rt==1; need('h.ring',not rg or ins==[] and type(s.x) is int); vb=sum(v for _,v in tout)-sum(x[2] for x in tin); out=sum(x[1] for x in pay)+vb; q=dict(vbal=vb,exp=exp,tp=tpb([x[1] for x in tin],tout,rt)); N=lambda k:max(n,k,len(pay)+1,2*a.t-1); cp=lambda k:cap*P.ru.PRC*size(N(k),R or max(a.t,leastR(N(k))),br,1,extra(q)) or least(N(k),R or max(a.t,leastR(N(k))),br,1,q,2)
        dt=ts is not None; retry=retry or dt; ds={(fp(x[0]),x[1]) for x in pay}|set(tout); s.void|={m for m,y in s.made.items() if retry and y&ds or dt and ts not in s.void}      # named tries are erased; at a new doubt all plans
        if dt: s.void.add(ts); need('h.ts',all(y[1]-BACK-LA-2*LF*y[4]<=ts for y in s.out if y[2]&ds)); ins=[o for o in s.notes(S,l) if o['t']<ts] if sweep and ins is None else ins
        ty=[y for y in s.out if(y[0]<br or retry) and not dt and S.t<y[1] and not any(f.m==y[5] for d in S.b for f in d.B.fs) and y[2]&ds]      # earlier tries: dead at t0, or named by the word retry
        pn={y for f in pool for x in f.nf for y in x} if on('h.pool') else(); hot=lambda o:S.t<s.held.get(o['c'],0) and on('h.held') or bool(pn) and any(s.nf(o,f) in pn for f in range(ix(S.t-LA),era(S.t)+2))
        if ins is None:      # notes of held releases and of the pool's forms are skipped; a retry takes them first, one of each try; ties by fr
            av=sorted((o for o in s.notes(S,l) if retry or not hot(o) or any(o['c'] in y[3] for y in ty)),key=lambda o:(hot(o),o['v'],G('pk',a.hk,fr,o['c']))); ins=list({o['c']:o for y in ty for o in[o for o in av if o['c'] in y[3]][-1:]}.values()); av=[o for o in av if o not in ins]
            while sum(o['v'] for o in ins)<out+cp(len(ins)): must(av,'funds'); ins.append(av.pop())
        n=N(len(ins)); c=(n+1)//2; t=a.t if ins else 1; q.update(pid=PID,par=a.par,br=br,n=n,R=R or max(t,leastR(n)),t=t,w=sum(o['v'] for o in ins)-out,cap=cp(n),lm=lm,tin=[x[::2] for x in tin]); must(not lent or ins,'loan')
        t0=brof(br)[0]; us={o['c'] for o in ins}|{x[1] for x in tin}; r0=None; db_=retry and ds; need('h.paid',not db_ or s.paid(S,pay,tout)<=seen); need('h.again',not db_ or dt or ty and all(y[3]&us for y in ty if y[0]==br))      # no try in the cache; r0 is part of the intent
        rho=t0 if not dt else ts if sweep else min([ts+2*LF+LA-(not on('h.wait'))]+[t0]*(ts+BACK*on('h.seam')<t0))      # tries with l + BACK < t0 died there
        if on('h.retry') and(any(y[0]<br and not y[3]&us for y in ty) or dt): must(type(s.x) is int and not lent and not any(y[4] for y in ty) and l>=rho,'h.retry'); r0=[rho,S.anchor(rho)[0]]; must(s.look(s.table(S)*on('h.rows')),'rows')
        if sweep: U=S.upto(rho); need('h.sweep',dt and {o['c'] for k in s.kin() for o in k.notes(U)}|{y[1] for k in s.kin() for y in k.coins(U)}<=us)
        bd=[s.devs[i].bid(P) if s.devs[i] else P.bid for i in sg]; ck=G('ck0',a.hk,P.bd,r0,BUILD,P.bid,bd,fr,q,pay,[o['o'] for o in ins],sg,lent,*blank); g=lambda *x,n=32:G('c0',ck,*x,n=n); mix=lambda k,y:[y[i] for i in sorted(range(len(y)),key=lambda i:g(k,i))]; p=Plan(); p.r0,p.lent,p.build,p.us=r0,lent,BUILD,us; p.ins=mix('i',ins+[None]*(n-len(ins))); p.fr=fr; p.bd=bd; p.q=q; p.a=a
        p.zs=zs=[g('z',i) for i in range(c)]; p.st=[(*s.key(sg[i]),a.pp[sg[i]]) if i<t and ins else(Fz(zs[i]) if i<q['R'] else bytes(48),Z,Z*4) for i in range(c)]
        if rg: p.a=s.cview()[2]; p.st[0]=(*s.cv[3],p.a.pp[0])
        elif not ins: p.a=Acct(1,[kleaf(*p.st[0][:2])],g('vr')); p.st[0]=p.st[0][:2]+(p.a.pp[0],)      # throwaway file
        q.update({'kd':None if ins and not rg else p.a.kd,'r':g('r',n=RB),'th':[g('th',i) for i in range(c)],'seat':[sg[i] if i<t else None for i in range(c)],'in':[o and o['o'] for o in p.ins],'out':mix('o',[[x,v,z(y,24)] for x,v,y in pay]+[[None,g('fo',i,n=64),g('f1',i,n=31)+KM.sim(g('f2',i))+g('f3',i,n=LB+3)] for i in range(n-1-len(pay))])})
        if blank: q['bk']=[j+1 for j,i in enumerate(mix('o',range(n-1))) if i in blank]
        p.k=[g('k',i,x[0]) for i,x in enumerate(p.st)]; p.f,p.I,p.ow,p.vo,p.G=build(a,q)[:5]; s.void.discard(p.f.m); s.made[p.f.m]=ds; p.sg=sg[:t]; p.ts=None if tin else []; p.ap={i:P.approve(G('tf',a.hk,P.tya,BUILD,p.f.m,i,p.k[i],zs[i]),zs[i],p.k[i],p.f.m,i) for i in range(t*bool(ins or rg),q['R'])}; return p
    req=lambda s,p,g:enc(dict(p.q,file=s.fx(p.sg[g]),g=g,k=p.k[g],bid=p.bd[g],br=BD[p.f.br-1]))
    def now(s,S,br,press=0): need('h.br',br==brat(S.t)[1]); need('h.tail',not press or br==brat(S.t+TAIL)[1])      # the next block's branch; no press while that block is one of its last TAIL
    def ask(s,p,gs=None,S=None):      # presses
        S and s.now(S,p.f.br,1); need('h.void',p.f.m not in s.void)
        for g in range(len(p.sg)) if gs is None else gs:
            s.link=x=[pad(s.req(p,g),plen(p.f.n,p.f.tp))]; x+=[s.devs[p.sg[g]].port(x[0])]; a,t=dec(unpad(x[1]))[0]; p.ts=s.evid(p,t); must(p.f.tp[:1]!=b'\2' or len(t)==SL and sver(s.cv[1],p.f.m,t),'reply')
            if a: must(lib(p.f.br).apcheck(p.f.m,g,a[0],Lk(p.k[g],p.st[g][0]),a[1]),'reply'); p.ap[g]=a
        return p
    def job(s,p,S,fr,l=None,fee=None,edit=None):      # statements and witnesses on anchor l; edit: scripts
        l=min(max(S.t-BACK,T0),2**60 if edit else p.q['lm']) if l is None else l; e,pp=ix(l),pb(l); f=p.f; need('h.void',f.m not in s.void); must(not p.r0 or l>=p.r0[0] and S.anchor(p.r0[0])[0]==p.r0[1],'h.root'); at={o['c']:o for o in s.notes(S,l,0)}; I,us=[],set()
        for x,i in enumerate(p.I):
            if i['re']: o=at.get(i['c']); must(o,'not on chain'); b=era(o['t']); i=dict(i,s=Z32,kx=o['kx'],b=b,pos=o['t']<<DB|o['i'],path=S.path(o['t'],o['i'],l),rd=[S.file(y).read(s.nf(o,y)) or IDLE[1] for y in range(b,e)])
            else:
                for tr in range(1<<31):
                    y=G('ds',s.a.hk,p.q['th'][x//2],f.m,x,p.fr,tr) if x<f.n else Z32; v=[name(yf(0,y,Z,e+d)) for d in range(pp+1)]
                    if x==f.n or not any(S.has(e+d,u) or u in us for d,u in enumerate(v)): break
                us|=set(v); i=dict(i,s=y,kx=y,b=e,pos=0,path=bytes(2560),rd=[])
            I.append(i)
        fee=fee or least(f.n,f.R,f.br,pp,p.q); f=f.but(l=l,fee=fee,cm=[cmf(p.ow[0],f.al[0],0,(p.q['w']-fee)%LIM)]+f.cm[1:],nf=[[name(yf(i['re'],i['kx'],i['c'],e+d)) for i in I[:f.n]] for d in range(pp+1)])
        W=[dict(x,Y=p.st[g][0],uw=p.st[g][1],pp=p.st[g][2],k=p.k[g],ow=p.ow[2*g:2*g+2],vo=[(x['w']-fee*(g<1))%2**64,p.vo[2*g+1]],rp=p.a.rp,hv=p.a.hv,tw=2**p.q['t']-1,thp=p.G[g-1]['th'],Dp=p.G[g-1]['D'],**{'in':I[2*g:2*g+2]}) for g,x in enumerate(p.G)]
        if edit: f=edit(f,W) or f
        P=lib(f.br,e); A=S.anchor(l); R=S.recs(e); need('h.tab',nrc(R)==(S.b[l-T0-1].B.nr if l>T0 else A[1])); hd=f.heads(A[0],A[1],A[2] if P.Q else b''); return f,hd,P.tab(A[1],lambda:R),W,G('ck1',s.a.hk,P.ty,BUILD,fr,hd,W)
    def prove(s,p,S,fr,any_=0,mp=map,**k):
        f,hd,tab,W,ck=s.job(p,S,fr,**k); any_ or(s.live(S,f),need('h.build',p.build==BUILD or len(p.ap)==f.R)); return leaves(f,hd,tab,W,ck,any_,mp)
    def live(s,S,f): s.now(S,f.br); a=tpp(f.tp)[0]; need('h.old',S.t<f.l+LA and S.t<=(f.exp or S.t)); need('h.live',not any(S.has(ix(f.l)+d,y) for d,x in enumerate(f.nf) for y in x) and all(map(S.coin,a))); need('h.deep',not any(q in d.mk for d in S.b[f.l-T0:] for q in a) and all((S.coin(q) or Z)[2]<=S.t for q in a))
    def lend(s,p,S,fr): need('h.lent',p.lent); f,_,_,W,_=s.job(p,S,fr); s.live(S,f); r=s.release(p,(f.but(stubs=[bytes(7*D)]*((f.C-1>>3)+1)),[b'']*f.C)); return enc([r.wire(),W])      # a loan: form, approvals, witnesses; no vr, hk, z
    def release(s,p,pr,S=None):
        need('h.void',p.f.m not in s.void); must(len(p.ap)==p.f.R and p.ts is not None,'approvals'); r=Rel(pr[0].but(aps=[p.ap[g][0] for g in range(p.f.R)],ts=p.ts),pr[1],[p.ap[g][1] for g in range(p.f.R)])
        if S: s.live(S,r.f); must(all(c.ok() for c in r.fill(S)),'check')
        e=(p.q['lm'] if p.lent else r.f.l)+LA; s.held.update((i['c'],e) for i in p.I if i['re']); s.out.append((p.f.br,e+BACK,{(fp(o[0]),o[1]) for o in p.q['out'] if o[0]}|set(tpp(p.f.tp)[1]),p.us,p.lent,p.f.m))
        return r
    def pay(s,S,pay,fr,first=1,**k):      # first: press, then prove; else prove, then press
        p=s.plan(S,pay,fr,**k); pr=s.prove(s.ask(p,S=S) if first else p,S,fr); return s.release(p if first else s.ask(p,S=S),pr,S),p
def leaves(f,hd,tab,W,ck,any_=0,mp=map): P=lib(f.br); u=1<<P.sd; r=list(mp(lambda i:P.sheaf(hd[i:i+u],tab,W[i:i+u],ck,any_,f.core),range(0,f.C,u))); must(all(r),'relation'); return f.but(stubs=[x[0] for x in r]),[y for x in r for y in x[1]]
def borrow(job,S,fr,l=None,fee=None):      # the borrower proves on its own chain, on its own coins; dummies stay
    r,W=dec(job)[0]; r=rrel(r); f=r.f; l=min(S.t-BACK,W[0]['lm']) if l is None else l; e=ix(l); I=[i for w in W for i in w['in']]; fee=fee or least(f.n,f.R,f.br,pb(l),dict(tp=f.tp,vbal=f.vbal,exp=f.exp)); W[0]['vo'][0]=W[0]['w']-fee
    for i in I: i.update(dict(path=S.path(i['pos']>>DB,i['pos']%2**DB,l),rd=[S.file(y).read(name(yf(1,i['kx'],i['c'],y))) or IDLE[1] for y in range(i['b'],e)]) if i['re'] else dict(b=e))
    f=f.but(l=l,fee=fee,cm=[cmf(W[0]['ow'][0],f.al[0],0,W[0]['vo'][0])]+f.cm[1:],nf=[[name(yf(i['re'],i['kx'],i['c'],e+d)) for i in I[:f.n]] for d in range(pb(l)+1)]); c=contents(S,f); hd=[x.hd for x in c]; return Rel(*leaves(f,hd,c[0].tab,W,G('ckb',BUILD,fr,hd,W)),r.ab)
def least(n,R,br,p,q,b=0): c=(n+1)//2; w=RU[br-1].PRC*max(size(n,R,br,p,extra(q))+128*c,1280*(2*c+num(q['tp'][1:2]))); return w-(-w*4**b//10)      # the least fee of band b
def found(nm,t,ds):      # Pair, Join; (R, devices by place, taus)
    ds=sorted(ds,key=lambda d:d.pair(nm)); R=[nm,t,[d.pair(nm) for d in ds]]; w=[d.join([R,p]) for p,d in enumerate(ds)]; must(len({x[0] for x in w})==1,'words'); return R,ds,[x[1] for x in w]
