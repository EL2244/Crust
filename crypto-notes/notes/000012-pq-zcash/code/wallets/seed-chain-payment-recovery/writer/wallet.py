# The wallet on bytes: stub ledger, host, Accept. The device is device.c. Test code.
import ctypes as ct, os, struct, hashlib
L=ct.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'libdevice.so')); U=2**64; Z=bytes(32); MAX=21*10**14
_o=ct.create_string_buffer(32); cnt=(ct.c_uint64*4).in_dll(L,'cnt')
class P: ledger=2; v0=40000; lgL=19; beta=24; lgE=12; lag=511; life=(0,56,1024,16384); chain=bytes(range(32))
def setup(**k):
    for a,b in k.items(): setattr(P,a,b)
    L.setup(P.chain,ct.c_uint64(P.v0),ct.c_uint64(P.lgL),ct.c_uint64(P.beta)); _kc.clear()
def N(*a): return b''.join((x%U).to_bytes(8,'little') for x in a).ljust(32,b'\0')
I=lambda x:int.from_bytes(x,'little'); B=lambda x,n:(x%2**(8*n)).to_bytes(n,'little'); Wd=lambda y:y.ljust(-(-len(y)//32)*32,b'\0'); xor=lambda a,b:bytes(x^y for x,y in zip(a,b))
def H(t,*x): y=b''.join(x); L.Hn(_o,t,y,len(y)); return _o.raw
def F(u,*x): return H(251,N(11|32<<8|P.lgL<<16|2<<24,u,P.v0),*map(Wd,x))
def pad(y,u,k,a): return xor(y,b''.join(F(u,k,a,N(i)) for i in range(-(-len(y)//32))))
lg=lambda n:max(n-1,0).bit_length()
def root(t,d,l): return Z if not l else l[0] if d==0 else H(t,root(t,d-1,l[:1<<d-1]),root(t,d-1,l[1<<d-1:]))
def tree(t,l): return root(t,lg(len(l)),l)
def path(t,d,l,i): return [root(t,v,l[((i>>v)^1)<<v:(((i>>v)^1)+1)<<v]) for v in range(d)]
def pb(i,s): return B(i,8)+B(sum((y!=Z)<<k for k,y in enumerate(s)),8)+b''.join(y for y in s if y!=Z)
key=lambda vr,a,J:H(31,vr,N(a),J); cmv=lambda rcm,pk,ps,v:H(5,H(4,rcm,pk),ps,N(v)); nf=lambda mk,e:H(7,mk,Z,N(e)); ep=lambda l:max(l-1-P.lag,0)>>P.lgE
def enc(ek,m): c=ct.create_string_buffer(1568); L.km_enc(c,_o,ek,m); return c.raw,_o.raw
def tagp(u,k,dt,x,w): return F(u,k,N(dt[0],dt[1]|x<<16,w))[:5]          # top 40 bits from a short cut
def tagl(u,k,dt,W): return F(u+1,k,N(dt[0],dt[1],W))[:3]
def tag(u,k,dt,x,A): W=I(A[:8]); return tagp(u,k,dt,x,W%2**P.beta)+tagl(u,k,dt,W)
def note(ch,pk,fp,ps,v,tx): k=F(15,ch,ps); r=H(36,F(17,k,fp,N(v),F(16,tx)),ps); return cmv(r,pk,ps,v),k,r
def hrof(s): return F(13,F(11,s[817:]),s[33:65],F(12,s[81:817]),s[65:81])
def lay(c,f): n=1+(c+7)//8; d=n+16*c; r=d+8*f; b=r+23; p=b+71*c; return n,d,r,b,p,-(-(p+1671*f)//32)
_kc={}; OWNER={}; SIG=set()   # (avk or lane owner, txid): ideal signatures
class Acct:
    def __init__(s,seed,i=0):
        sk=H(208,Wd(seed),N(0),N(i)); s.avk=H(192,sk); s.vr=key(sk,4,Z); s.re()
    def re(s): s.ik,s.ovk,s.chg=(F(u,s.vr) for u in(1,2,3))
    def own(s,J): ak,nk=H(1,s.avk,key(s.vr,1,J)),key(s.vr,2,J); return ak,nk,H(3,ak,H(2,nk))
    def addr(s,j,pk=None):   # host or ik holder; (string, fp, dk)
        if (s.ik,j,pk) not in _kc:
            J=N(j,0,0,1); p=pk or s.own(J)[2]; dk=ct.create_string_buffer(24640); ek=ct.create_string_buffer(1568); L.km_key(dk,ek,F(4,s.ik,J),F(5,s.ik,J)); sa=F(6,s.ik,J)
            us=[F(7,sa,N(i))[:8] for i in range(32)]; y=b'\x0b'+p+sa+F(10,s.ik,J,p)[:16]+b''.join(F(8,s.ik,u)[:16]+xor(F(9,s.ik,u)[:7],J) for u in us)+ek.raw
            _kc[s.ik,j,pk]=y,F(14,p,hrof(y)),dk,us
        return _kc[s.ik,j,pk]
    def show(s,j): a=ct.create_string_buffer(2385); r=L.show(a,_o,s.avk,s.vr,ct.c_uint64(j)); return None if r else (a.raw,_o.raw)
    def fee(s,z): y=F(23,s.chg,z); return N(I(y[:8]),I(y[8:16]),0,2),F(24,s.chg,z)
    def lane(s,i): return key(s.vr,7,N(i))
OFF='X PL EXP VER DUM PK V0 KEY I MEMO SEC MINT PAR CM NF ONE MINED CLIMB LX LIFE RHO NET TWO CLS OWNC FIRST HEAD LEN'.split()
_a=ct.create_string_buffer(8192); _m=ct.create_string_buffer(120000)
def check(a,rq,off=()):   # the device; returns refusal name, or dict
    c0=list(cnt); r=L.check(_a,_m,rq,len(rq),a.avk,a.vr,P.ledger,ct.c_uint64(sum(1<<OFF.index(o) for o in off))); c=[y-x for x,y in zip(c0,cnt)]
    if r: return OFF[r-1]
    o=_a.raw; n=o[86]; q=87+104*n
    return dict(txid=o[:32],memo=_m.raw[:32*I(o[64:66])],kept=I(o[66:74]),cap=I(o[74:82]),expiry=I(o[82:86]),lines=[(o[87+104*i:119+104*i],I(o[119+104*i:127+104*i]),o[127+104*i:191+104*i]) for i in range(n)],pay=[o[q+1+40*i:q+41+40*i] for i in range(o[q])],cnt=c)
class Body:
    def __init__(s,**k): s.__dict__.update(k)   # n vbal branch expiry x id lane A memo e pairs fee cmchg; pin = anchor word (ledger II, x > 0); sec = section bytes
    def bytes(s): return B(s.n,2)+B((s.expiry>0)|(s.id!=Z)<<1|(s.lane!=Z)<<2|s.x<<3,1)+B(s.vbal,8)+B(s.branch,4)+(B(s.expiry,4) if s.expiry else b'')+s.id*(s.id!=Z)+s.lane*(s.lane!=Z)+b''.join(s.A)+B(len(s.memo)//32,2)+s.memo+B(s.e,3)+b''.join(a+b for a,b in s.pairs)+B(s.fee,8)+s.cmchg
    @staticmethod
    def parse(y):
        p=[0]
        def T(n): p[0]+=n; assert p[0]<=len(y); return y[p[0]-n:p[0]]
        n=I(T(2)); f=T(1)[0]; vb=struct.unpack('<q',T(8))[0]; br=I(T(4)); ex=I(T(4)) if f&1 else 0; i=T(32) if f&2 else Z; ln=T(32) if f&4 else Z
        A=[T(32) for _ in range(-(-n//4))]; m=T(32*I(T(2))); e=I(T(3)); ps=[(T(32),T(32)) for _ in range(n)]
        return Body(n=n,vbal=vb,branch=br,expiry=ex,x=f>>3,id=i,lane=ln,A=A,memo=m,e=e,pairs=ps,fee=I(T(8)),cmchg=T(32),pin=None,sec=b'')
    def chunks(s): return [H(22,s.memo[i:i+256]) for i in range(0,len(s.memo),256)]
    def txid(s): return H(21,N(s.n,s.vbal,s.branch,s.expiry),N(len(s.A),len(s.memo)//32,s.x),s.id,s.lane,tree(38,s.chunks()),tree(37,s.A),*([s.pin] if s.x else []))
    def grp(s,r,i=None): q=s.pairs[4*r:4*r+4]; return b''.join(a+b for a,b in q) if i is None else b''.join(y[i] for y in q).ljust(128,b'\0')
    def prov(s,i=None): return [H(59,s.grp(r,i)) for r in range(len(s.A))]
    def wtxid(s): return H(63,N(s.e,s.fee),s.cmchg,Z,s.txid(),*([tree(60,s.prov())] if P.ledger==2 else [tree(60,s.prov(0)),tree(60,s.prov(1))]))
class View:   # one cell as Accept may see it; build one from a row with the same fields
    def __init__(s,b,r): s.n,s.c,s.r,s.branch,s.expiry,s.words,s.id,s.lane,s.e,s.fee,s.cmchg,s.A,s.pairs,s._m=b.n,len(b.A),r,b.branch,b.expiry,len(b.memo)//32,b.id,b.lane,b.e,b.fee,b.cmchg,b.A[r],b.pairs[4*r:4*r+4],b.memo
    def mem(s,o,n): return s._m[o:o+n]
def shape(v):   # None, or (fat, rank among fat, layout, dt)
    if v.n!=4*v.c or not v.expiry or v.branch!=1 or 32*v.words<1+(v.c+7)//8 or v.mem(0,1)!=b'\x0b': return
    t=I(v.mem(1,(v.c+7)//8))%2**v.c; l=lay(v.c,bin(t).count('1')); f=t>>v.r&1
    if l[5]==v.words: return f,bin(t%2**v.r).count('1'),l,(v.branch|(v.expiry>>6)<<32,lg(v.c)|f<<8)
def cut(v):   # (dt, fat, W, n, o, d)
    s=shape(v)
    if s: f,k,l,dt=s; y=v.mem(l[0]+16*v.r,16); return dt,f,I(v.A[:8]),y[:8],y[8:],v.mem(l[1]+8*k,8) if f else b''
def need(v):   # memo ranges that Accept reads
    f,k,l,_=shape(v); return [(0,l[0]),(l[0]+16*v.r,16),(l[3]+71*v.r,71)]+[(l[1]+8*k,8),(l[4]+1671*k,1671)]*f+[(l[2],23)]*(v.r==v.c-1)
def opens(v,l,ch,pk,fp,off=()):
    bx=v.mem(l[3]+71*v.r,71)
    for i,(cm,ps) in enumerate(v.pairs):
        y=pad(bx,18,F(15,ch,ps),cm); x=I(y[:7]); c,_,r=note(ch,pk,fp,ps,x,y[7:])
        if c==cm and (x>=P.v0 or 'v0' in off): return i,cm,ps,x,y[7:],r
class Rec:
    def __init__(s,a,off=()): s.a,s.off=a,off; s.notes={}; s.spent={}; s.keys={}; s.out={}; s.par={}; s.hist=[]; s.used={}; s.coins={}; s.seen=set(); s._nf={}
    def state(s): return sorted((c,n['v'],n['h'],n['text'],s.spent.get(c)) for c,n in s.notes.items()),sorted((k,v[0]) for k,v in s.keys.items()),s.hist,sorted((f,[(y['h'],y['cm']) for y in p]) for f,p in s.par.items()),sorted((i,c[:2],s.spent.get(i)) for i,c in s.coins.items())
    def listed(s,h): return [k for k,v in s.keys.items() if h-v[0]<=2**P.lgL]
    def credit(s,h,cm,J,v,ps,r,tx,ch): ak,nk,_=s.a.own(J); s.notes[cm]=dict(h=h,cm=cm,J=J,v=v,psi=ps,rcm=r,text=tx,ch=ch,mk=H(6,nk,ak,r,ps)); s._nf={}
    def nfs(s,e):
        if e not in s._nf: s._nf[e]={nf(n['mk'],e):c for c,n in s.notes.items()}
        return s._nf[e]
    def block(s,h,bundles,outs=()):   # bundles: [(place in block, [View..])], any cells; outs: public outputs (id, idx, owner, v, salt)
        a,of=s.a,s.off; ls=s.listed(h); new={}; cr=[]; no={}
        for bi,vs in bundles:
            ow={}
            for v in vs:
                q=shape(v)
                if not q: continue
                f,k,l,dt=q; _,_,_,n,o,d=cut(v); pt=l[4]+1671*k
                if f and d==tag(33,F(8,a.ik,n)[:16],dt,0,v.A):
                    j=I(xor(v.mem(pt,7),F(9,a.ik,n))); y,fp,dk,us=a.addr(j)
                    if n in us or 'label' in of:
                        c=v.mem(pt+103,1568); L.km_dec(_o,dk,c); K=_o.raw; ch=F(21,K,F(20,c)); ph=pad(v.mem(pt+39,64),28,ch,v.A)
                        if (F(14,ph[:32],ph[32:])==fp or 'fp' in of) and ('rej' in of or K!=hashlib.shake_256(F(5,a.ik,N(j,0,0,1))+c).digest(32)):
                            x=opens(v,l,ch,ph[:32],F(14,ph[:32],ph[32:]),of)
                            if x: cr.append((x,N(j,0,0,1),ch)); new[ch]=(h,N(j,0,0,1),ph[:32],fp)
                if not f:
                    for ch in ls:
                        if n==tag(29,ch,dt,0,v.A):
                            _,J,pk,fp=s.keys[ch]; x=opens(v,l,ch,pk,fp,of)
                            if x: cr.append((x,J,ch)); new[ch]=(h,J,pk,fp)
                if o==tag(31,a.chg,dt,n[0]<<8|n[1],v.A): ow[v.r]=v,q,n
            ins=[]; ent=[]; un=0
            for r,(v,(f,k,l,dt),n) in sorted(ow.items()):
                s.seen|={(dt,I(v.A[:8])%2**P.beta,n[:5]),(dt,I(v.A[:8])%2**P.beta,n[:2])}
                for i,(g,_) in enumerate(v.pairs):
                    c=s.nfs(v.e).get(g)
                    if c: s.spent[c]=h; ins.append((r,i,c))
                x=None; pt=l[4]+1671*k
                if f: ch=pad(v.mem(pt+7,32),27,a.ovk,v.A); ph=pad(v.mem(pt+39,64),28,ch,v.A); ks=[(ch,ph)]
                else: ks=[(ch,ph) for ch,ph in s.out.items() if n==tag(29,ch,dt,0,v.A)]
                for ch,ph in ks:
                    fp=F(14,ph[:32],ph[32:]); x=opens(v,l,ch,ph[:32],fp,of)
                    if x: no[ch]=ph; ent.append(dict(h=h,bi=bi,r=r,i=x[0],cm=x[1],psi=x[2],v=x[3],text=x[4],ch=ch,ph=ph,fp=fp,n=n if f else None)); break
                un+=not x and (f or n!=pad(bytes(8),25,a.chg,v.A))
            if ow and max(ow)==v.c-1:
                y=pad(v.mem(l[2],23),22,a.chg,v.A); J,rc=a.fee(y[7:]); w=I(y[:7])-v.fee
                if w>=0 and cmv(rc,a.own(J)[2],v.A,w)==v.cmchg:
                    cr.append(((0,v.cmchg,v.A,w,b'',rc),J,None)); oc=v.id in s.coins
                    if oc: s.spent[v.id]=h
                    s.hist.append((h,v.A,bool(v.lane!=Z or v.id!=Z or un or len(ow)<v.c or not ins),[(t['fp'],t['v'],t['text']) for t in ent]))
                    for t in ent:
                        if t['n'] and (ins or oc): s.used.setdefault(t['fp'],set()).add(t['n'])
                        if ins: t['in']=min(ins,key=lambda y:y[0]!=t['r']); s.par.setdefault(t['fp'],[]).append(t)
        for x,J,ch in cr: s.credit(h,x[1],J,x[3],x[2],x[5],x[4],ch)
        s.keys.update(new); s.out.update(no)
        for i,ix,w,v,salt in outs:
            if a.lane(ix)==w: s.coins[i]=(h,v,ix,salt)
    def scan(s,C,lo,hi):
        for h in range(lo,hi): b=C.bl[h]; s.block(h,[(i,[View(y,r) for r in range(len(y.A))]) for i,y in enumerate(b['bodies'])],b['outs'])
        return s
def ixdef(C,k): return H(46,N(k),tree(46,sorted(H(46,N(*c[0],c[2]),Wd(c[3]+c[4]+c[5])) for b in C.bl[8*k:8*k+8] for y in b['bodies'] for r in range(len(y.A)) for c in [cut(View(y,r))] if c)))
class Chain:
    ix=staticmethod(ixdef)   # replace: ix(chain, unit) -> word
    def __init__(s): s.bl=[]; s.full=[[] for _ in range(33)]; s.born={}; s.gone={}
    def fork(s,n):
        t=Chain(); t.bl=s.bl[:n]; t.full=[f[:n>>v] for v,f in enumerate(s.full)]; t.born={k:h for k,h in s.born.items() if h<n}; t.gone={k:h for k,h in s.gone.items() if h<n}; return t
    def node(s,v,k,n): return Z if k<<v>=n else s.full[v][k] if k+1<<v<=n else H(18,s.node(v-1,2*k,n),s.node(v-1,2*k+1,n))
    def rt(s,n): return s.node(32,0,n)
    def anc(s,n): return ep(n),s.rt(n),Z,H(19,N(n),Z)   # hist, span are stubs; span fixes the length
    def anchor(s,n): x=s.anc(n); return H(17,N(x[0]),*x[1:])
    def upper(s,h,n): return [s.node(v,(h>>v)^1,n) for v in range(32)]
    def base(s):
        b=max(len(s.bl)-10,0)//8*8; return b-(P.ledger==1 and b>0 and s.full[0][b-1]==Z)
    def valid(s,fm,words=None):   # fm = (body, witness, anchor length): V, S, node tests run natively; returns a reason or None
        y,w,al=fm; h=len(s.bl); c=len(y.A); tot=-y.vbal-w['vf']; gs=[H(23,y.id)] if y.id!=Z else []; new=[]
        if al>h or y.e!=ep(al) or h>>P.lgE>y.e+1 or y.expiry and h>y.expiry or c!=-(-y.n//4): return 'time'
        if not c or len(y.pairs)!=y.n or [len(q['acts']) for q in w['cells']]!=[min(4,y.n-4*r) for r in range(c)]: return 'count'   # the witness opens every pair and cell
        if y.x not in range(len(P.life)): return 'pin'
        if y.x:
            b=y.expiry-P.life[y.x]
            if P.ledger==1 or not 0<=b<=h or s.anchor(b)!=y.pin: return 'pin'
        tx=y.txid()
        if not 0<=y.fee<=w['cap']<=w['vf']<=MAX or y.cmchg!=H(5,w['kf'],y.A[-1],N(w['vf']-y.fee)): return 'fee'
        if (w['avk'],tx) not in SIG: return 'sig'
        for r,q in enumerate(w['cells']):
            for i,t in enumerate(q['acts']):
                cm=cmv(t['rcm'],t['pk'],t['psi'],t['v'])
                if not 0<=t['v']<=MAX or y.e>q['emax']: return 'rng'
                if t['sp']:
                    ak=H(1,w['avk'],t['beta']); mk=H(6,t['nk'],ak,t['rcm'],t['psi'])
                    if t['pk']!=H(3,ak,H(2,t['nk'])) or s.born.get(cm,U)>=al or y.pairs[4*r+i]!=(nf(mk,y.e),nf(mk,y.e+1)): return 'spend'
                    tot+=t['v']; gs.append(cm); new.append(mk)
                else:
                    if y.pairs[4*r+i]!=(cm,t['psi']) or t['psi']!=H(9,q['rho'],t['s']): return 'out'
                    tot-=t['v']; new.append(t['psi'])
            if y.A[r]!=cellA(w,q,c,r): return 'cell'
            if q['rho']!=H(34,H(44,w['tau'],w['X']) if P.ledger==1 else w['tau'],w['g']): return 'rho'
        if tot or w['g'] not in gs: return 'sum'
        if P.ledger==1 and w['X']!=Z and not any(s.rt(k)==w['X'] for k in w['hs'] if k<=al): return 'floor'
        if y.lane!=(H(217,N(len(y.sec)),Wd(y.sec)) if y.sec else Z): return 'lane'
        for i,ow in w.get('coins',()):
            if i not in s.born or (OWNER.get(i),tx) not in SIG: return 'coin'
            new.append(i)
        if len(set(new))<len(new) or any(k in s.gone or words is not None and k in words for k in new): return 'twice'
        if words is not None: words|=set(new)
    def add(s,forms=(),outs=(),mints=(),raw=(),rest=()):   # mines the valid forms (raw: bodies taken unchecked; rest: more words in the header's tree of ledger II); returns reasons
        h=len(s.bl); ws=set(); rs=[s.valid(f,ws) for f in forms]; bs=sorted([f[0] for f,r in zip(forms,rs) if not r]+list(raw),key=lambda y:I(y.txid())); outs=list(outs); mints=list(mints)
        for k in ws: s.gone[k]=h
        lv=[g for y in bs for g in [p[0] for p in y.pairs]+[y.cmchg]]+mints
        for g in lv+[o[0] for o in outs]: s.born.setdefault(g,h)
        W=[y.wtxid() for y in bs]; R=([H(57,N(len(bs)),N(h))] if bs else [])+mints+list(rest); b=dict(bodies=bs,outs=outs,W=W,R=R); s.bl.append(b)
        if P.ledger==1: b['lv']=[tree(61,mints),tree(61,W)] if lv else []; rt=root(18,14,b['lv']); b['head']=H(58,N(len(bs)>0,len(mints)),rt,tree(61,R[:1]))
        else:
            b['cw']=N(len(W),len(R),len(lv)+(h%8==7)); b['head']=H(58,b['cw'],tree(61,W+R))
            if h%8==7: b['ix']=s.ix(s,h//8); lv=lv+[H(45,b['ix'],*[x['head'] for x in s.bl[-8:]])]
            b['lv']=lv; rt=root(18,25,lv)
        s.full[0].append(rt); v=0
        while (h+1)>>v&1==0: s.full[v+1].append(H(18,*s.full[v][-2:])); v+=1
        return rs
    def evidence(s,t,nt,n,sd=Z):   # parent t (Rec.par entry), nt the input note, under rt_n
        h=t['h']; b=s.bl[h]; y=b['bodies'][t['bi']]; c1=P.ledger==1; k=0 if c1 else None; pv=y.prov(k); d=lg(len(pv)); r,i,_=t['in']; g=lambda r:y.grp(r,k)+B(d,1)+pb(r,path(60,d,pv,r))
        q=t['psi']+B(t['v'],8)+F(16,t['text'])+nt['J']+nt['rcm']+nt['psi']+B(y.e,4)+B(y.fee,8)+bytes([t['i']<<1-c1,i<<1-c1,r!=t['r']])+g(t['r'])+(g(r) if r!=t['r'] else b'')+y.cmchg+sd+y.txid()
        m=b['W']+b['R']*(1-c1); d=lg(len(m)); q+=(tree(60,y.prov(1)) if c1 else b'')+B(d,1)+pb(t['bi'],path(61,d,m,t['bi']))
        if c1: return q+pb(1|h<<14,path(18,14,b['lv'],1)+s.upper(h,n))
        u=h|7; x=s.bl[u]; j=len(x['lv'])-1
        return q+b['cw']+B(h%8,1)+x['ix']+b''.join(s.bl[m]['head'] for m in range(u-7,u+1) if m!=h)+pb(j|u<<25,path(18,25,x['lv'],j)+s.upper(u,n))
def cellA(w,q,c,r):
    al=[H(10 if t['sp'] else 11,t['th'],cmv(t['rcm'],t['pk'],t['psi'],t['v'])) for t in q['acts']]; al+=[Z]*(4-len(al))+[H(12,w['kf'],N(w['vf'],w['cap'])) if r==c-1 else Z]
    return H(16,H(13,H(30,q['zeta'],N(0,c)),*[H(1,w['avk'],x) for x in [t['beta'] for t in q['acts']]+q['xb']]),H(15,H(14,*al),q['rho'],N(q['sg'],q['ow'],q['emax'])))
class Plan: pass
def plan(a,C,b,ins,pays,coin,cap=40000,x=1,expiry=None,pub=(),outs=(),c=None,edit=None):
    """ins: notes (Rec.notes values); pays: dict(v, text, s=string, i=label) fat | dict(v, text, ph, ch, ev=evidence bytes) thin;
    pub: [(id, (h, v, idx, salt))]; outs: [(kind, v, dest)]; edit(stage, dict) edits the plan before it is sealed. The host builds the memo itself."""
    ck=H(8,key(a.vr,3,Z),Wd(coin),C.rt(b),tree(33,[n['cm'] for n in ins]+[i for i,_ in pub]+[H(33,N(y['v'],y.get('i',99),cap,x),Wd(y['text']+b'.'),y['s'][1:65] if 's' in y else y['ph']+y['ch']) for y in pays]+[H(33,N(t,v),d) for t,v,d in outs])); n_=[0]
    def co(): n_[0]+=1; return H(32,ck,N(n_[0]))
    sh=lambda l:sorted(l,key=lambda _:co()); c=c or max(1,len(pays),-(-len(ins)//3)); g8=b+(b&1)
    k=dict(ver=11,branch=1,expiry=g8+P.life[x] if expiry is None else expiry,x=x*(P.ledger==2),X=C.rt(b),anc=C.anc(b),tau=co(),z=co()[:16],hs=[b],places=4,emax=U-1,dum=(Z,0),two=0)
    sec=(B(len(pub),1)+b''.join(i+B(y[2],8)+B(y[1],8)+y[3] for i,y in pub)+B(len(outs),1)+b''.join(B(t,1)+B(v,8)+d for t,v,d in outs)) if pub or outs else b''
    idw=pub[0][0] if pub else Z; vb=sum(o[1] for o in outs)-sum(y[1] for _,y in pub); k['g']=ins[0]['cm'] if ins else H(23,idw)
    if edit: edit('head',k)
    rho=H(34,H(44,k['tau'],k.get('X2',k['X'])) if P.ledger==1 else k['tau'],k['g']); vf=sum(n['v'] for n in ins)-vb-sum(y['v'] for y in pays)-k['dum'][1]
    J,rc=a.fee(k['z']); w=dict(avk=a.avk,vf=vf,cap=cap,kf=H(4,rc,a.own(J)[2]),tau=k['tau'],g=k['g'],X=k.get('X2',k['X']),hs=k['hs'],cells=[],coins=[(i,a.lane(y[2])) for i,y in pub])
    slot=sh(list(pays[k['two']:])+[None]*(c-len(pays)+k['two'])); rest=sh(list(ins)+list(pays[:k['two']])+[None]*((k['places']-1)*c-len(ins)-k['two'])); ty=sum(1<<r for r,y in enumerate(slot) if y and 's' in y)
    l=lay(c,bin(ty).count('1')); m=bytearray(32*l[5]); m[0]=k['ver']; m[1:l[0]]=B(ty,l[0]-1); A=[]; sg=I(co()[:8])-vb; ow=1; fi=0; dv=[k['dum']]; p=Plan(); p.names=[]
    rq=B(k['ver'],1)+B(c,2)+B(vb,8)+B(k['branch'],4)+B(k['expiry'],4)+B(k['x'],1)+(B(k['anc'][0],8)+b''.join(k['anc'][1:]) if P.ledger==2 else k['tau']+k['g']+k['X'])+B(len(sec),2)+sec+B(vf,8)+B(cap,8)+k['z']+bytes(m[1:l[0]])
    for r in range(c):
        q=dict(zeta=co(),rho=rho,emax=k['emax'],acts=[],xb=[co() for _ in range(4-k['places'])]); ab=b''; E=None; np=k['places']-1
        for y in sh([slot[r]]+rest[np*r:np*r+np]):
            t=dict(th=co(),sp=bool(y and 'cm' in y))
            if t['sp']: ak,nk,pk=a.own(y['J']); t.update(beta=key(a.vr,1,y['J']),nk=nk,pk=pk,psi=y['psi'],rcm=y['rcm'],v=y['v']); ab+=b'\0'+t['th']+y['J']+y['psi']+y['rcm']+B(y['v'],8); sg+=y['v']; ow&=y['cm']!=k['g']
            else:
                t.update(beta=co(),s=co()); ps=t['psi']=H(9,rho,t['s'])
                if not y: pk,v=dv.pop() if dv else (Z,0); t.update(pk=pk,v=v,rcm=co()); ab+=b'\1'+t['th']+t['beta']+ps+B(v,8)+pk+t['rcm']
                else:
                    tx=y['text'].ljust(64,b'\0'); f='s' in y
                    if f: s=y['s']; ph=s[1:33]+hrof(s); fp=F(14,ph[:32],ph[32:]); cx,K=enc(s[817:],F(19,a.ovk,fp,ps)); ch=F(21,K,F(20,cx)); tl=s+B(y['i'],1)
                    else: ph,ch=y['ph'],y['ch']; fp=F(14,ph[:32],ph[32:]); tl=ph+ch+(b'\1'+y['ev'] if y.get('ev') else b'\0')
                    cm,kk,rm=note(ch,ph[:32],fp,ps,y['v'],tx); t.update(pk=ph[:32],v=y['v'],rcm=rm); ab+=B(2+f,1)+t['th']+t['beta']+ps+B(y['v'],8)+tx+tl; E=y,f,ch,ph,cm,kk,tx,cx if f else 0
                sg-=t['v']
            q['acts'].append(t)
        q.update(sg=(sg-vf*(r==c-1))%U,ow=int(ow and bool(ins))); w['cells'].append(q); A.append(cellA(w,q,c,r)); rq+=B(k['places'],1)+q['zeta']+rho+B(q['sg'],8)+B(q['ow'],1)+B(q['emax'],8)+ab+b''.join(q['xb'])
        f=ty>>r&1; dt=(k['branch']|(k['expiry']>>6)<<32,lg(c)|f<<8); Ar=A[r]
        if not E: n=pad(bytes(8),25,a.chg,Ar); bx=pad(bytes(71),26,a.chg,Ar)
        else:
            y,_,ch,ph,cm,kk,tx,cx=E; bx=pad(B(y['v'],7)+tx,18,kk,cm); n=F(7,y['s'][33:65],N(y['i']))[:8] if f else tag(29,ch,dt,0,Ar)
            if f: o=81+23*(y['i']%32); s=y['s']; m[l[1]+8*fi:l[1]+8*fi+8]=tag(33,s[o:o+16],dt,0,Ar); m[l[4]+1671*fi:l[4]+1671*fi+1671]=s[o+16:o+23]+pad(ch,27,a.ovk,Ar)+pad(ph,28,ch,Ar)+cx; fi+=1
        m[l[0]+16*r:l[0]+16*r+16]=n+tag(31,a.chg,dt,n[0]<<8|n[1],Ar); m[l[3]+71*r:l[3]+71*r+71]=bx; p.names.append((dt,I(Ar[:8])%2**P.beta,n[:2]))
    m[l[2]:l[3]]=pad(B(vf,7)+k['z'],22,a.chg,A[-1]); k['memo']=m; k['tail']=b''
    if edit: edit('memo',k)
    p.a,p.b,p.w,p.rq,p.ins,p.pays,p.expiry=a,b,w,rq+k['tail'],ins,pays,k['expiry']
    p.head=dict(n=k['places']*c,vbal=vb,branch=1,expiry=k['expiry'],x=k['x'],id=idw,lane=H(217,N(len(sec)),Wd(sec)) if sec else Z,A=A,memo=bytes(k['memo']),pin=H(17,N(k['anc'][0]),*k['anc'][1:]),sec=sec); return p
def form(p,al,fee=10000):   # any holder of the witness proves at any anchor length
    e=ep(al); w=p.w; ps=[]
    for q in w['cells']:
        for t in q['acts']:
            if t['sp']: mk=H(6,t['nk'],H(1,w['avk'],t['beta']),t['rcm'],t['psi']); ps.append((nf(mk,e),nf(mk,e+1)))
            else: ps.append((cmv(t['rcm'],t['pk'],t['psi'],t['v']),t['psi']))
    return Body(e=e,pairs=ps,fee=fee,cmchg=H(5,w['kf'],p.head['A'][-1],N(w['vf']-fee)),**p.head),w,al
def press(p,off=()):
    r=check(p.a,p.rq,off)
    if isinstance(r,dict): SIG.add((p.a.avk,r['txid'])); SIG.update((o,r['txid']) for _,o in p.w['coins'])
    return r
def sign(p): t=form(p,p.b)[0].txid(); SIG.add((p.a.avk,t)); SIG.update((o,t) for _,o in p.w['coins'])   # a signer with no Check
def pubout(a,ix,v,salt): w=a.lane(ix); i=H(216,w,N(v),Wd(salt)); OWNER[i]=w; return i,ix,w,v,Wd(salt)
class Host:   # honest host; advice = plans, shown; rec(C, n) may be replaced by a Sync
    def __init__(s,a,birth=0): s.a,s.birth,s.plans,s.shown,s.lost=a,birth,[],{},True
    def copy(s): t=Host(s.a,s.birth); t.plans=list(s.plans); t.shown={k:set(v) for k,v in s.shown.items()}; t.lost=s.lost; return t
    def rec(s,C,n): return Rec(s.a).scan(C,s.birth,n)
    def send(s,C,to,coin,outs=(),pub=None,cap=40000,R=None,x=1):   # to: [(string or short, v, text)]; a plan, or 'wait', 'funds', 'string'
        if pub and (to or outs): return 'deposit first'   # a deposit spends one coin, no note, pays nobody
        b=C.base(); R=R or s.rec(C,max((len(C.bl)-3)//8*8,b)); ex=b+(b&1)+P.life[x]; live=[p for p in s.plans if p.expiry>=b]; held={n['cm'] for p in live for n in p.ins}; pays=[]; first=set()
        for y,v,tx in to:
            if len(y) not in(64,2385): return 'string'
            ph=y if len(y)==64 else y[1:33]+hrof(y); fp=F(14,ph[:32],ph[32:]); ps=[t for t in R.par.get(fp,[]) if ex<=t['h']+2**P.lgL]; lo=[t for t in ps if t['h']<b]
            if v<P.v0: return 'floor'
            if lo: t=lo[-1]; pays.append(dict(v=v,text=tx,ph=ph,ch=t['ch'],ev=C.evidence(t,R.notes[t['in'][2]],b),fp=fp)); continue
            if ps or fp in first or any(p.ins and fp in [q['fp'] for q in p.pays] and not any(R.spent.get(n['cm'],U)<b for n in p.ins) for p in live): return 'wait'
            if len(y)==64: return 'string'
            us=R.used.get(fp,set())|s.shown.get(fp,set()); fr=[i for i in range(32) if F(7,y[33:65],N(i))[:8] not in us] or list(range(32)); first.add(fp)
            pays.append(dict(v=v,text=tx,s=y,i=fr[I(H(32,Wd(coin),fp,s.a.chg,C.rt(b),tree(33,[H(33,N(v),Wd(t+b'.'),y[:64]) for y,v,t in to]),N(sum(1<<i for i in fr))))%len(fr)],fp=fp))
        pb_=[(pub,R.coins[pub])] if pub else []; want=sum(y['v'] for y in pays)+sum(o[1] for o in outs)+cap-sum(y[1] for _,y in pb_)
        al=[n for c,n in R.notes.items() if c not in R.spent and n['v']]; fr=[n for n in al if n['h']<b and n['cm'] not in held and not pub]; big=sorted(fr,key=lambda n:(-n['v'],n['cm']))
        def take(l):
            l=list(l)
            for n in big:
                if sum(y['v'] for y in l)>=want and (l or pb_): break
                if n not in l: l.append(n)
            return l if sum(y['v'] for y in l)>=want and (l or pb_) else None
        cl=lambda l:max(1,len(pays),-(-len(l)//3)); ins=take([])
        if ins is None: return 'funds'
        old=sorted((n for n in fr if n['v']>=P.v0),key=lambda n:(n['h'],n['cm']))[:1]; i2=take(old)
        if s.lost or cl(i2)==cl(ins): ins=i2
        for n in big[::-1]:
            if len(ins)<3*cl(ins) and len(al)-len(ins)+1>8 and n not in ins: ins.append(n)
        kn=R.seen|{y for p in s.plans for y in p.names}; t=0
        while 1:
            p=plan(s.a,C,b,ins,pays,coin+B(t,2),cap,x,pub=pb_,outs=outs); t+=1
            if not kn&set(p.names) and len(set(p.names))==len(p.names): break
        p.redraw=t-1; s.plans.append(p)
        for y in pays:
            if 's' in y: s.shown.setdefault(y['fp'],set()).add(F(7,y['s'][33:65],N(y['i']))[:8])
        return p
setup()
