# ledger.py: forms, logs, blocks, the validator, unpruned and pruned state.
from primitives import *
import proofs as pf,collections,types
RN='E LAG LA MD RIPE PRC RS ROOM SUB BCAP GROUPS NSEAL SLOW XN TCAP NIT SCAP HCAP RCAP BURN ROUTES UG UA UB US DS UL UT UE DE DT UN UK DN USIG UID NC NZ'.split(); pkey=lambda b:G('tab',PID,b['stage'],b['K']).hex()[:16]; BR,RU,BD=[],[],[]
for b in NET['BR']:      # a branch is a record; its name digests all of it
    r=b['rules']; assert sorted(r)==sorted(RN) and[r[k] for k in RN[:4]]+[r['RS']]==[E,LAG,LA,MD,2] and min(map(r.get,'PRC DS DE DT DN'.split()))>0 and b['t0']>(BR or[[b['t0']-(not b['t0'])]])[-1][0] and sorted(set(b['K']))==b['K'] and b['K'][-1]<1023 and all(r[k]<=v for k,v in dict(ROOM=2**14,NIT=2**13,BCAP=2**28).items()); BR.append((b['t0'],len(BR)+1,b['stage'],b['K'][-1],*b['K'])); RU.append(types.SimpleNamespace(**r))      # (first height, number, stage, last K, K steps)
    'f0' in b or b.update(zip(('f0','n0'),pf.tables(b) or TABLES.get(pkey(b),['00'*32]*2))); BD.append(Gr('br',P0+(BD or[Z32])[-1]+le(b['t0'],4)+bytes([' QM'.index(b['stage']),len(b['K'])])+J(le(k,2) for k in b['K'])+J(le(r[k]) for k in RN)+bytes.fromhex(b['f0']+b['n0']))); b['bd']=BD[-1].hex()
globals().update((k,NET['BR'][0]['rules'][k]) for k in RN[5:21])      # for pools and suites; V reads RU
brat=lambda t:[b for b in BR if b[0]<=t][-1]; brof=lambda br:BR[br-1]; isQ=lambda t:brat(t)[2]=='Q'; ru=lambda t:RU[brat(t)[1]-1]
@functools.lru_cache(None)
def libk(br,k): b=NET['BR'][br-1]; return pf.Lib(br,b['stage'],k,tuple(b['K']),BD[br-1],int(b['f0'],16) and[bytes.fromhex(b[x]) for x in('f0','n0')],RU[br-1])
@functools.lru_cache(None)
def lib(br,e=None): b=brof(br); return libk(br,min([k for k in b[4:] if k>=(e or 0)] or b[3:4])) if e is not None or len(b)<6 else pf.Steps([lib(br,k) for k in b[4:]])      # the least step K >= e
cob=lambda o:J(le(v)+z(a,44) for a,v in o); tpb=lambda i,o,rt=2:bytes([rt*bool(i),len(i)])+J(i)+bytes([len(o)])+cob(o) if i or o else b''      # routes 0 none, 1 ring, 2 sig
def rco(r,n): o=[(r.u(8),r.get(44)) for _ in range(n)]; need('tr.v',all(0<v<LIM for v,_ in o)); return [(a,v) for v,a in o]
def rtp(r): x=r.u(1); i=[r.get(38) for _ in range(r.u(1))]; o=rco(r,r.u(1)); must((i or o) and x in(0,1,2) and bool(x)==bool(i)); return i,o
def tpp(b):
    if not b: return [],[]
    r=Rd(b); x=rtp(r); r.end(); return x
evl=lambda b:(0,164,64+SL)[b[0]]+64*b[1] if b else 0      # the evidence's length
leastR=lambda n:min((n+1)//2,2)
class Form:      # br n R vbal exp tp a cm[1:] parts | l fee cm[0] nf ts | stubs aps
    def __init__(s,**k): s.__dict__.update(k); s.C=(s.n+1)//2; s.c={}
    def but(s,**k): d=dict(s.__dict__); d.update(k); d.pop('c'); return Form(**d)
    def memo(f):
        def g(s):
            if f not in s.c: s.c[f]=f(s)
            return s.c[f]
        return property(g)
    lam=memo(lambda s:list(map(lam,s.parts)))
    m=memo(lambda s:(lambda d:hl('tx',d,len(d),32))(P0+BD[s.br-1]+le(s.n|s.R<<16,4)+le(s.vbal%2**64)+fm(le(s.exp)+s.tp,1,len(s.tp))+J(s.a)+J(s.cm[1:])+J(s.lam)))
    core=memo(lambda s:struct.pack('<3I32sqQH',s.n|s.R<<16,s.l,s.exp,BD[s.br-1],s.vbal,s.fee,len(s.tp))+s.tp+J(s.a)+J(s.cm[1:])+J(le(len(x),4)+y for x,y in zip(s.parts,s.lam))+s.cm[0]+J(map(J,s.nf)))
    idw=memo(lambda s:z(s.tp[2:40],63)+b'\1' if s.tp and s.tp[1] else Z); A=memo(lambda s:Af(s.a)); al=memo(lambda s:[alf(s.A,g) for g in range(s.C)]); wid=memo(lambda s:G('wid',s.core,s.stubs,s.aps,J(s.ts)))
    def cols(s):      # the six pieces of the packed form
        x=s.n>4 or s.R!=leastR(s.n); t=s.tp+J(s.ts)
        return [le(s.l%2**15|s.fee<<15|(3 if x else s.n-2)<<66|(s.exp>0)<<68|bool(t)<<69|(s.vbal!=0)<<70,9)+(le(s.n|s.R-1<<12,2) if x else b'')+(le(s.vbal%2**56,7) if s.vbal else b'')+(le(s.exp,4) if s.exp else b'')+(leb(len(t))+t if t else b'')+J(leb(len(p)) for p in s.parts),J(s.a),J(s.cm),J(map(J,s.nf)),J(s.parts),J(s.stubs)+J(s.aps)]
    def bc(s): c=s.cols; t=s.tp+J(s.ts); k=len(t)-SL*(t[:1]==b'\2'); b=len(c[0])-sum(len(leb(len(p))) for p in s.parts); return [c[0][:b-len(t)]+c[0][b:],*c[1:4],J(p[-20:] for p in s.parts),J(p[:-20] for p in s.parts),t[:k],c[5],t[k:]]      # the same bytes as block columns 1-8, 11
    cols=memo(cols); bc=memo(bc); pack=memo(lambda s:J(s.cols)); floor=memo(lambda s:RU[s.br-1].PRC*len(s.pack))
    def heads(s,rt,nr,zd):      # what V builds for the leaves
        P=lib(s.br,ix(s.l)); e,p=ix(s.l),len(s.nf)-1; nx=Gl('nx',s.core+rt+zd); o=[]; nf=[list(x) for x in s.nf]; cm=list(s.cm)
        if s.n&1: cm.append(cmf(Z,s.al[-1],1,0)); [x.append(name(yf(0,Z32,Z,e+d))) for d,x in enumerate(nf)]
        for g in range(s.C): f=g<1; o.append(struct.pack('<6I3Q',2,P.K,e,p,s.l,s.n|g<<12,s.fee*f,max(s.vbal,0)*f,max(-s.vbal,0)*f)+P0+s.m+s.a[g]+s.idw+s.al[g]+s.a[g-1]+P.ty+nx+nr+z(J(J(x[2*g:2*g+2]) for x in nf),128)+z(cm[2*g])+z(cm[2*g+1])+rt+z(zd,32)+z(le(s.R)))
        return o
def rform(R,br,t=None,l=None):      # nine readers, block columns 1-8, 11 (or one reader nine times)
    r=R[0]; x=r.u(9); must(x>>71==0); n=(x>>66&3)+2; Rn=leastR(n)
    if n>4: n=r.u(2); Rn=(n>>12)+1; n&=4095; must(n>1); need('canon',n>4 or Rn!=leastR(n))
    if l is None: l=t-(t-x)%2**15
    must(0<=l<2**32 and l%2**15==x%2**15 and 0<br<=len(BR)); vb=int.from_bytes(r.get(7*(x>>70&1)),'little',signed=True); ex=r.u(4*(x>>68&1)); k=r.leb(1<<20) if x>>69&1 else 0; need('canon',x>>68==(ex>0)|bool(k)<<1|(vb!=0)<<2); tp=b''
    if k: tp=R[6].get(1); y=SL*(tp==b'\2'); must(k>y); tp+=R[6].get(k-1-y); q=Rd(tp); rtp(q); need('canon.ts',k==q.o+evl(tp)); tp+=R[8].get(y); k=q.o
    ln=[r.leb(1<<19) for _ in range(n)]; c=(n+1)//2; g=lambda i,w,k:[R[i].get(w) for _ in range(k)]
    return Form(br=br,n=n,R=Rn,vbal=vb,exp=ex,tp=tp[:k],ts=[tp[k:]],l=l,fee=x>>15&LIM-1,a=g(1,32,c),cm=g(2,W0,n),nf=[g(3,32,n) for _ in range(1+pb(l))],parts=[R[5].get(max(y-20,0))+R[4].get(min(y,20)) for y in ln],stubs=g(7,7*D,(c-1>>lib(br).sd)+1),aps=g(7,3*D,Rn))
fwire=lambda f:BD[f.br-1][:4]+le(f.l,4)+f.pack; rwire=lambda r:rform([r]*9,{x[:4]:i+1 for i,x in enumerate(BD)}.get(r.get(4),0),l=r.u(4))      # off chain: branch and anchor in full
def contents(S,f):      # the contents of ONE form, under its anchor
    a=S.anchor(f.l) if f.l<=S.t else None; must(a,'anchor'); P=lib(f.br,ix(f.l)); tab=P.tab(a[1],lambda:S.recs(ix(f.l)))
    return [pf.Ct(P,f,g,x,tab,f.stubs[g>>P.sd],f.aps[g] if g<f.R and on('vcover.ap') else None) for g,x in enumerate(f.heads(a[0],a[1],a[2] if P.Q else b''))]
# ---- covers. Nd.s[c]: None void | Nd | ('D', list, pi, name, nv) | a key of a content
class Nd:
    def __init__(s,ty,om,r,sl,body=None,inf=None): s.ty,s.om,s.r,s.s,s.body,s.inf=ty,om,r,sl,body,inf      # r: (depth, root, place, nonce) a round; inf: what a cut keeps
    def live(s): return [k for x in s.s for k in(x.live() if type(x) is Nd else [] if x is None or x[0]=='D' else [x])]
    def cut(s,gone):      # no proof; None if nothing lives
        o=[]
        for x,i in zip(s.s,s.inf):
            y=x.cut(gone) if type(x) is Nd else x if x is None or x[0]=='D' or not gone(x) else None
            o.append(('D',)+i if x is not None and y is None else y)
        n=Nd(s.ty,s.om,s.r,o,s.body,s.inf); return n if n.live() else None
    def nodes(s): return [s]+[y for x in s.s if type(x) is Nd for y in x.nodes()]
def wlog(P,lists,idx,mv=()):      # lists: a seal's items, keys (full) or Nd (top); idx: key -> number; mv: heads moved to another seal
    rts,bt,ent,o,bits,order=dict(),dict(),[],[],[],[]
    def nd(x):
        q=tuple(r[:2] for r in x.r); one=len({(r[0],r[2]) for r in x.r})==1
        if one and q not in bt and len(set(q))==len(q) and not any(y in rts for y in q): bt[q]=len(bt); ent.append(bytes([q[0][0]|len(q)<<4])+J(y[1] for y in q)); [rts.setdefault(y,len(rts)) for y in q]
        one&=q in bt; o.append(bytes([x.ty|128*(not one),sum((2 if type(y) is Nd else 0 if y is None else 3 if y[0]=='D' else 1)<<2*c for c,y in enumerate(x.s))])+x.om)
        if one: o.append(leb(bt[q])+le(x.r[0][2],1))
        else:
            for r in x.r:
                if r[:2] not in rts: rts[r[:2]]=len(rts); ent.append(bytes([r[0]|16])+r[1])
                o.append(leb(rts[r[:2]])+le(r[2],1))
        for r,b in zip(x.r,P.nt[x.ty][1]): v=r[3]>>P.ns; b-=P.ns; bits.append('1'*(v>>b)+'0'+format(v%2**b,'0%db'%b))
        for y in x.s:
            if type(y) is Nd: nd(y)
            elif y and y[0]=='D': o.append(bytes([y[1]])+le(y[2],2)+y[3]+y[4])
            elif y: order.append(idx[y])
    for I in lists:
        k=[]; o.append(leb(len(I))); i=0
        while i<len(I):
            j=i
            while j<len(I) and type(I[j]) is not Nd: order.append(idx[I[j]]); j+=1
            o.append(leb(j-i))
            if j<len(I): nd(I[j])
            i=j+1
    b=''.join(bits); b+='0'*(-len(b)%8); pm=order!=list(range(len(order)))
    return leb(len(lists))+leb(len(ent))+J(ent)+leb(len(b)//8)+(int(b,2).to_bytes(len(b)//8,'big') if b else b'')+leb(len(order)*pm)+J(le(x,2) for x in order*pm)+leb(len(mv))+J(le(a,2)+le(c,1) for a,c in mv)+J(o)
def rlog(P,r,keys):
    a=r.o; nl=r.leb(256); rts,bt=[],[]
    for _ in range(r.leb()):
        d=r.u(1); q=[(d&15,r.get(64)) for _ in range(d>>4)]; rts+=q; need('vnode.dep',d&15<=P.ru.RCAP)
        if d>31: bt.append(q)
    b=r.get(r.leb()); b=format(int.from_bytes(b'\1'+b,'big'),'b')[1:]; pm=[r.u(2) for _ in range(r.leb())]; mv=[(r.u(2),r.u(1)) for _ in range(r.leb())]; st=[0,0]
    def key(): i=st[1]; st[1]+=1; must(i<len(pm or keys)); i=pm[i] if pm else i; must(i<len(keys)); return keys[i]
    def nd(dp):
        need('vnode.live',dp<=P.ru.HCAP); must(dp<99); t,m=r.get(2); must(t&127 in P.nt); f,gb=P.nt[t&127]; om=r.get(P.no); must(m>>2*f==0)
        if t>>7: q=[(r.leb(len(rts)),r.u(1)) for _ in gb]; q=[rts[i]+(p,) for i,p in q]; need('vnode.one',len({y[0] for y in q})==1)
        else: q=bt[r.leb(len(bt))]; p=r.u(1); q=[y+(p,) for y in q]; must(len(q)==len(gb))
        for i,g in enumerate(gb): g-=P.ns; e=b.find('0',st[0]); must(0<=e-st[0]<256 and e+g<len(b)); q[i]+=((e-st[0]<<g|int(b[e+1:e+1+g],2))<<P.ns,); st[0]=e+1+g; need('vnode.pl',q[i][2]>>q[i][0]==0)
        return Nd(t&127,om,q,[[lambda:None,key,lambda:nd(dp+1),lambda:('D',r.u(1),r.u(2),r.get(32),r.get(16))][m>>2*c&3]() for c in range(f)])
    Ls=[]
    for _ in range(nl):
        n=r.leb(1<<14); I=[]
        while len(I)<n:
            I+=[key() for _ in range(r.leb(n-len(I)+1))]
            if len(I)<n: I.append(nd(1))
        Ls.append(I)
    need('vlog',wlog(P,Ls,{k:i for i,k in enumerate(keys)},mv)==r.b[a:r.o] and mv==sorted(mv)); return Ls,mv
def derive(P,x,ct,seen):      # the node checks, leaves upward; returns (record, S); fills x.inf
    ch,S=[],0
    try:
        for y in x.s:
            if type(y) is Nd: q,w=derive(P,y,ct,seen); w+=-(-w//32)
            elif y is None: q,w=None,0
            elif y[0]=='D': q,w=None,y[2]; need('vnode.list',0<y[1]<=(x.ty|3)+1 and(y[1] in P.nt or y[1]%4<2 and y[1]>(x.ty|3)-7)); need('vnode.pid',w>=9 if y[1] in P.nt else w==8)
            else: q,w=P.leafrec(ct[y]),8; must(q,'vderive')
            ch.append((q,w)); S+=w
        need('vnode.S',8<=S<=P.ru.SCAP); need('vnode.below',any(q for q,_ in ch)); q=P.noderec(x,ch); must(q,'vnode'); k=enc([x.ty,[i and i[:3] for i in x.inf],x.r[0]]); need('vnode.twice',k not in seen); seen.add(k); return q,S
    finally: [P.free(q) for q,_ in ch if q]
def items(P,Ls,mv,ct):      # the items of each seal, with their node checks
    I=[[] for _ in Ls]; ks=list(ct); to={ks[a]:c for a,c in mv if a<len(ks)}; use=[]; seen=set(); must(len(to)==len(mv) and all(c<len(Ls) for c in to.values()),'vcover')
    try:
        for j,l in enumerate(Ls):
            for x in l:
                if type(x) is not Nd: I[j].append((0,ct[x])); use.append(x); continue
                need('q.full',not P.Q); I[j].append((2,derive(P,x,ct,seen)[0],x.body))
                for k in x.live():
                    use.append(k); must(to.get(k)!=j,'vlog')
                    if on('vcover.head'): I[to.pop(k,j)].append((1,ct[k]))
        need('vcover.all',set(use)==set(ks)); need('vcover.once',len(use)==len(set(use))); must(not to and all(I),'vcover'); need('vseal.n',all(len(x)<=P.ru.NIT for x in I)); return I,len(seen)
    except Bad: drop(P,I); raise
def drop(P,I): [P.free(x[1]) for l in I for x in l if x[0]==2]
sctx=lambda P,t,j:b'\0'      # the pay field, null; a seal reads no height or index
word=lambda t:b''      # what block t announces after its signatures: nothing, except under the rules of ../../validator-further-theorems
# ---- blocks: the block at place t has height t + 1
cbb=lambda o,m:leb(len(o))+cob(o)+leb(len(m))+J(a+r+le(v,7) for a,r,v in m)
class Blk:
    def __init__(s,raw,k=12):      # k = 8: a wallet's columns, then four digests
        r=Rd(raw); s.raw=raw; s.t=r.u(4)-1; must(s.t>=0); s.prev,s.rt,s.nr=r.get(32),r.get(64),r.get(32); s.br=brat(s.t)[1]; s.zid=r.get(32*isQ(s.t+1)); s.dg=r.get(32); s.hd=hc(13,BD[s.br-1]+raw[:r.o]); s.n=r.o; s.col=c=[r.get(r.leb()) for _ in range(k)]; need('vhead.col',s.dg==cdg(c,r.get(32*(12-k)))); r.end(); c=c+[b'']*4
        r=Rd(c[0]); s.out=rco(r,r.leb(1025)); s.mint=[(r.get(64),r.get(12),r.u(7)) for _ in range(r.leb(1025))]; r.end(); R=list(map(Rd,c[1:9]+c[11:12])); s.fs=[]
        if k<9: R[7].get=R[8].get=bytes
        while R[0].o<len(c[1]): s.fs.append(rform(R,s.br,s.t))
        must(k<9 or R[8].get(len(word(s.t)))==word(s.t),'vword'); [x.end() for x in R]; r=Rd(c[10]); s.seals=[]
        while r.o<len(c[10]): s.seals.append(r.get(r.leb()))
hc=lambda i,x:hl('hc',x,i<<40|len(x),32); cdg=lambda c,d=b'':hc(12,J(hc(i,x) for i,x in enumerate(c))+d)      # headers and columns under h
def mkblk(t,prev,a,out,mint,fs,log,seals): c=[cbb(out,mint)]+[J(f.bc[i] for f in fs) for i in range(8)]+[log,J(leb(len(x))+x for x in seals),J(f.bc[8] for f in fs)+word(t)]; return le(t+1,4)+prev+a[0]+a[1]+a[2]*isQ(t+1)+cdg(c)+J(leb(len(x))+x for x in c)
class Dl: pass
alive=lambda t:t+MD<2**DT and era(t+MD)<1023; ixc=lambda l:min(ix(l),1023); zt=lambda l,a,b:G1('zt',min(l,2**DT),a,b)[:32]; P4=z(P0,40)
def make(S,d,tx,o,date,ripe=0):      # the coins a form or a coinbase makes
    for i,c in enumerate(o): q=tx+le(i,2)+le(date,4); need('tr.new',q not in d.mk and not S.coin(q)); d.mk[q]=c+(ripe,)
def clear(S,d,t,f):      # the clear-side checks for one form
    a,b=tpp(f.tp); e=J(f.ts); v=f.vbal-sum(c[1] for c in b); o=164
    if f.tp: need('tr.route',ru(t).ROUTES>>f.tp[0]&1)
    if a and f.tp[0]==1: need('tr.a0',name(Bf(e[:32]+bytes(8)+e[32:36],e[36:100],e[100:164],f.n,0))==f.a[0]); aw=lambda x,y:tq(2,xR(x,e[100:164])+y)
    elif a: o=64; aw=lambda x,y:tq(2,y+xS(x,e[:64]))
    for q in a: need('tr.once',q not in d.sp); c=d.mk.get(q) or S.coin(q); must(c,'tr'); need('tr.ripe',c[2]<=t); need('tr.aw',c[0][12:]==aw(e[o:o+32],e[o+32:o+64])); d.sp[q]=c; v+=c[1]; o+=64
    need('tr.bal',v==0); need('tr.exp',f.tp[:1]!=b'\2' or f.exp); need('tr.sig',f.tp[:1]!=b'\2' or len(e)>=o+SL and sver(e[:64],f.m,e[-SL:])); make(S,d,f.m,b,(t+1)*(not a and on('tr.date')))
def native(S,fs,t=None):      # the form checks and the clear side, form by form, for block t
    t=S.t if t is None else t; y=era(t); r=ru(t); d=Dl(); d.lv=[wd(cmf(ow,alm(t-MD,i),i%256,v),y) for i,(ow,r,v) in enumerate(S.mints(t-MD))]; d.nm,d.sp,d.mk,d.ct,d.dp,d.fee,d.burn={},{},{},{},0,0,0
    for f in fs:
        need('vform.br',f.br==brat(t)[1]); need('vform.exp',not f.exp or t<=f.exp); need('vform.R',leastR(f.n)<=f.R); need('vform.R16',f.R<=min(f.C,16)); need('vform.floor',f.floor<=f.fee); need('vform.vb',abs(f.vbal)<LIM); e=ix(f.l); must(e<=brof(f.br)[3],'type'); need('vanchor.life',t<f.l+LA)
        for c in contents(S,f): must(c.key not in d.ct,'vname'); d.ct[c.key]=c
        for i in range(f.n):
            for k,x in enumerate(f.nf): need('vname.%d'%k,not S.has(e+k,x[i])); need('vname.blk',e+k!=y or x[i] not in d.nm)
            d.nm[f.nf[min(y-e,len(f.nf)-1) if on('vname.file') else 0][i]]=1
        d.lv+=[wd(c,y) for c in f.cm]; clear(S,d,t,f); d.dp-=f.vbal+f.fee; d.fee+=f.fee; d.burn+=f.floor
    need('vcap.room',len(d.lv)<r.ROOM); need('vcap.groups',len(d.ct)<=r.GROUPS); need('vcap.end',not fs or alive(t)); must(len(d.lv)<2**15,'vcap'); return d
def purse(br,d,nm): r=RU[br-1]; return r.SUB+d.fee-d.burn*on('vsum.burn')-r.PRC*r.BURN*max(nm-1,0)*on('vsum.mint')      # nm: coins and mints
TM={}; rof=lambda ct:next(iter(ct.values())).P.ru; ftm=lambda f:(lambda r:r.UG*f.C+r.UA*min(f.R,f.C)+r.USIG*(f.tp[:1]==b'\2')+r.UID*num(f.tp[1:2]))(RU[f.br-1])      # us a form
def ctm(S,t): r=ru(t); return -(-S.cnt(era(t)-1)*(r.NC+r.NZ*isQ(t))//(1000*LAG))*(t%E<LAG and era(t)<1024)      # us a block for the close of the last era
def stm(l,ct):      # us a seal and its items
    r=rof(ct); c=[ct[x] for x in l if x in ct]; k=lambda y:(y.P.st,bool(y.ap)); n=collections.Counter(map(k,c))
    return r.UL+r.US*(len(l)-len(c))+r.UT*sum(v>2 for v in n.values())+sum(r.UB if n[k(y)]>2 else r.US-(-y.tab.nt//r.DS) for y in c)+sum(-(-t.nt//r.DT) for t in{(k(y),len(y.tab.R)):y.tab for y in c if n[k(y)]>2}.values())+sum(r.UE-(-t.nt//r.DE) for t in{len(y.tab.R):y.tab for y in c}.values())
def ntm(x,ct): r=rof(ct); c=[ct[y] for y in x.s if y in ct]; return r.UN+r.UK*len({y.P.st for y in c})+sum(-(-t.nt//r.DN) for t in{len(y.tab.R):y.tab for y in c}.values())      # us a node
def lap(k,t): TM[k]=TM.get(k,0)+time.time()-t; return time.time()
def valid(S,raw):
    q=time.time(); u=ru(S.t); need('vcap.bytes',len(raw)<=u.BCAP); B=Blk(raw); must(B.t==S.t and B.prev==S.hd,'parent'); q=lap('parse',q); d=native(S,B.fs); P=lib(B.br); q=lap('native',q)
    need('vcap.end',not B.mint or alive(B.t)); need('vsum.mv',all(v<LIM for *_,v in B.mint)); need('vsum.cb',sum(x[-1] for x in B.out+B.mint)<=purse(B.br,d,len(B.out+B.mint))); d.dp+=sum(x[2] for x in B.mint); need('vsum.pool',S.pool+d.dp>=0); d.mint=B.mint
    make(S,d,tq(3,cob(B.out)),B.out,B.t+1,B.t+u.RIPE); d.a=S.peek(d); need('vhead.rt',B.rt==d.a[0]); need('vhead.nr',B.nr==d.a[1]); need('vhead.zid',B.zid==d.a[2]*isQ(B.t+1)); q=lap('state',q)
    if not B.fs: must(not B.col[9] and not B.seals); return B,d
    r=Rd(B.col[9]); Ls,mv=rlog(P,r,list(d.ct)); r.end(); must(len(Ls)==len(B.seals)); need('vcap.seals',len(Ls)<=u.NSEAL); need('vcap.tops',sum(P.thin(l,d.ct) for l in Ls)<=u.SLOW); N=[y for l in Ls for x in l if type(x) is Nd for y in x.nodes()]; need('vcap.nodes',len(N)<=len(d.ct)+u.XN)
    B.tm=sum(stm(l,d.ct) for l in Ls)+sum(map(ftm,B.fs))+ctm(S,B.t)+sum(ntm(x,d.ct) for x in N); need('vcap.time',B.tm<=u.TCAP); q=lap('log',q); I,_=items(P,Ls,mv,d.ct); q=lap('nodes',q)
    try:
        for j,(l,s) in enumerate(zip(I,B.seals)): need('vseal',P.verify(l,sctx(P,B.t,j),s,j))      # Derive runs inside: full items in the seal, merged contents at their slots
    finally: drop(P,I)
    lap('seals',q); B.Ls=Ls; return B,d
zlv=lambda w,t,lv:functools.reduce(lambda a,x:G1('zl',t<<DB|x[0],a,x[1]),enumerate(lv),w)
def zfl(w,f,nm): k=sorted(nm,key=num); w=G1('zn',f,w,le(len(k))); return functools.reduce(lambda a,i:G1('zf',f<<32|i,a,*k[i:i+2]),range(0,len(k),2),w)
PRE=list(map(bytes.fromhex,NET['pre'])) if 'pre' in NET else[mkrec(f,G('pre',f,n=64*NET['LIVE'])) for f in range(era(T0))]; Q0=BR[0][2]=='Q'      # T0 > 0: a run skips to place T0, with made-up records for the eras skipped
broot=lambda lv:levels('nd',J(lv),EN,DB) if lv else None
class Full:      # keeps all; a function of the list of blocks
    def __init__(s,b=()):
        s.b,s.F,s.ut,s.pool,s.ne=[],{},{},0,[0]
        for x in b: s.put(x)
    t=property(lambda s:T0+len(s.b)); hd=property(lambda s:s.b[-1].B.hd if s.b else Z32); G0={}
    def put(s,d):
        s.F.setdefault(era(s.t),set()).update(d.nm); s.ut.update(d.mk); [s.ut.pop(q) for q in d.sp]; s.pool+=d.dp; s.b.append(d); s.ne.append(s.ne[-1]+bool(d.lv))
    def add(s,raw): B,d=valid(s,raw); d.B=B; d.ct=None; s.put(d); return B
    def upto(s,t): return Full(s.b[:t-T0])
    def mem(s,l,k,f):      # memo at the state after l blocks
        m=s.b[l-T0-1].m if l>T0 else s.G0
        if k not in m: m[k]=f()
        return m[k]
    def node(s,k,i,l):
        a,b=max(i<<k,T0),min(i+1<<k,l)
        if a>=b or s.ne[b-T0]==s.ne[a-T0]: return EN[DB+k]
        return s.mem(b,(k,i),lambda:h('nd',s.node(k-1,2*i,l),s.node(k-1,2*i+1,l),DB+k)) if k else s.b[i-T0].T[-1]
    def path(s,t,i,l): return sibs(s.b[t-T0].T,EN,i)+J(s.node(k,t>>k^1,l) for k in range(DT))
    def file(s,f): return s.mem(f*E+E,'f',lambda:File([v for x in s.b[max(f*E-T0,0):f*E+E-T0] for v in x.nm],f))
    def recs(s,e): return PRE[:e]+[s.file(f).rec for f in range(len(PRE),e)]
    def nr(s,e): return s.mem(e*E,('n',e),lambda:lnk(s.nr(e-1),e-1,s.recs(e)[-1]) if e>len(PRE) else nrc(PRE[:e]))
    def fw(s,e): return s.mem(e*E,('w',e),lambda:zfl(s.fw(e-1),e-1,s.F.get(e-1,())) if e>len(PRE) else P4)
    def anc(s,l): return s.node(DT,0,l),s.nr(ixc(l)),zt(l,s.b[l-T0-1].lw if l>T0 else P4,s.fw(ixc(l))) if isQ(l) else b''
    def anchor(s,l): return s.mem(l,'a',lambda:s.anc(l)) if l>=T0 else None
    def peek(s,d):
        d.m={}; d.T=broot(d.lv); d.lw=zlv(s.b[-1].lw if s.b else P4,s.t,d.lv) if isQ(s.t+1) else 0; s.b.append(d); s.ne.append(s.ne[-1]+bool(d.lv))
        try: return s.anc(s.t)
        finally: s.b.pop(); s.ne.pop()
    has=lambda s,f,v:v in s.F.get(f,()); cnt=lambda s,f:len(s.F.get(f,())); coin=lambda s,q:s.ut.get(q); mints=lambda s,t:s.b[t-T0].mint if t>=T0 else []
class Cols(Full):      # a wallet that reads the columns: no stub, log or seal
    serve=lambda B:B.raw[:B.n]+J(leb(len(x))+x for x in B.col[:8])+J(hc(i,B.col[i]) for i in range(8,12))
    def add(s,raw):
        B=Blk(raw,8); must(B.t==s.t and B.prev==s.hd,'parent'); d=native(s,[]); y=era(s.t); d.B,d.mint=B,B.mint
        for f in B.fs: must(s.t<f.l+LA,'life'); d.lv+=[wd(c,y) for c in f.cm]; d.nm.update(dict.fromkeys(f.nf[y-ix(f.l)])); a,b=tpp(f.tp); must(all(q in d.mk or s.coin(q) for q in a),'tr'); d.sp.update(dict.fromkeys(a)); make(s,d,f.m,b,(s.t+1)*(not a))
        make(s,d,tq(3,cob(B.out)),B.out,s.t+1,s.t+ru(s.t).RIPE)
        a=s.peek(d); must((B.rt,B.nr,B.zid)==a,'root'); s.put(d); return B
class Pruned:      # frontier, windows, records, undo data
    def __init__(s):
        s.t=s.hi=T0; s.hd=Z32; s.job=None; s.fr=EN[DB:DB+DT]; s.F,s.R,s.ut,s.pool,s.un,s.mi,s.lw,s.peak={},list(PRE),{},0,[],{},P4,[0,0,0]; s.N=[nrc(PRE[:e]) if e>=len(PRE)-1 else 0 for e in range(len(PRE)+1)]; s.W=[P4]*(len(PRE)+1); s.A={T0:(EN[-1],s.N[ix(T0)],zt(T0,P4,P4) if Q0 else b'')}
    anchor=lambda s,l:s.A.get(l); has,cnt=Full.has,Full.cnt; coin=lambda s,q:s.ut.get(q); recs=lambda s,e:s.R[:e]; mints=lambda s,t:s.mi.get(t,[])
    def peek(s,d):
        x=broot(d.lv)[-1] if d.lv else EN[DB]; d.fr=fr=list(s.fr); up=1
        for k in range(DT):
            if s.t>>k&1: x=h('nd',fr[k],x,DB+k+1)
            else:
                if up: fr[k]=x; up=0
                x=h('nd',x,EN[DB+k],DB+k+1)
        e=ixc(s.t+1)
        if e==len(s.N): r,w=s.job.out(); s.job=None; s.R.append(r); s.N.append(lnk(s.N[-1],e-1,r)); s.W.append(w)      # first read of the closed file
        d.lw=zlc(s.lw,s.t,d.lv) if isQ(s.t+1) else 0; return x if s.t<2**DT else s.A[s.t][0],s.N[e],zt(s.t+1,d.lw,s.W[e]) if d.lw else b''
    def add(s,raw):
        B,d=valid(s,raw); y=era(s.t); F=s.F[y]=s.F[y] if y in s.F else NS(); s.un=s.un[1-DL:]+[(s.hd,s.fr,s.lw,F.add(list(d.nm)),d.sp,list(d.mk),d.dp)]; s.job and s.job.step(s.cnt(y-1)//LAG+1); s.ut.update(d.mk); [s.ut.pop(q) for q in d.sp]
        s.mi[s.t]=d.mint; s.fr,s.lw,s.hd=d.fr,d.lw,B.hd; s.pool+=d.dp; s.t+=1; s.A[s.t]=d.a; s.hi=max(s.hi,s.t)
        if s.t%E==0 and y<1023: s.job=Close(F,y,d.lw and s.W[-1])      # spread over the next LAG blocks
        if s.t==s.hi:
            s.A.pop(s.hi-DL-LA+(not on('k.A')),0); s.mi.pop(s.hi-DL-MD-on('k.M'),0)
            for f in [f for f in s.F if s.hi>=(f+1)*E+LAG+LA-1+DL-(not on('k.F'))]: del s.F[f]
        s.peak=list(map(max,s.peak,(len(s.A),len(s.F),len(s.mi)))); return B
    def undo(s):
        must(s.t>s.hi-DL and s.un,'depth'); s.hd,s.fr,s.lw,nm,sp,mk,dp=s.un.pop(); del s.A[s.t]
        if s.t%E==0 and s.t<1024*E: s.job=None; y=era(s.t); del s.R[y-1:],s.N[y:],s.W[y:]
        s.t-=1; s.F[era(s.t)].pop(nm); s.pool-=dp; s.ut.update(sp); [s.ut.pop(q) for q in mk]; del s.mi[s.t]
assert LAG>0 and 'MQ' not in ''.join(b[2] for b in BR)      # Q > M is one way
