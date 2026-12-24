# The wallet of Section C. Ideal proofs, signatures and KEM; a name in MUT removes or alters one rule.
import hashlib, random, copy, sys
MUT=set(); R=random.Random(1); RULES=[]; PADS={}; SIG=set(); XSIG=set(); TRUTH={}; DKOF={}; CTS={}
def rb(n=32): return R.randbytes(n)
def flat(a):
    for x in a:
        if isinstance(x,(tuple,list)): yield '('; yield from flat(x); yield ')'
        else: yield x
def h0(tag,*a,n=32): return hashlib.shake_256(repr((tag,)+tuple(flat(a))).encode()).digest(n)
def H(tag,*a,n=32):
    o=h0(tag,*a,n=n); RULES.append((o,[x for x in flat(a) if isinstance(x,bytes)])); return o
def xor(a,b): return bytes(i^j for i,j in zip(a,b))
def mask(pad,p,atoms=()):
    c=xor(pad,p); PADS.setdefault(pad,set()).add(p);
    if c!=pad: RULES.append((c,[pad]+list(atoms)))   # all-zero plaintext: no self-loop
    for t in atoms: RULES.append((t,[pad,c]))
    return c
def siv(k,ad,p,atoms=()):
    t=h0('mac',k,ad,p,n=16); c=t+xor(p,h0('sp',k,t,n=len(p))); ins=[k]+[x for x in flat([ad]) if isinstance(x,bytes)]
    RULES.append((c,ins+list(atoms)))
    for a in atoms: RULES.append((a,ins+[c]))
    return c
def unsiv(k,ad,c):
    p=xor(c[16:],h0('sp',k,c[:16],n=len(c)-16)); return p if h0('mac',k,ad,p,n=16)==c[:16] else None
I=lambda b:int.from_bytes(b,'little'); B=lambda x,n=16:x.to_bytes(n,'little')
def closure(K):
    K=set(K); rec=set(); ch=True; rs=RULES
    while ch:
        ch=False; rest=[]
        for o,i in rs:
            if all(x in K for x in i):
                rec.add(o)
                if o not in K: K.add(o); ch=True
            else: rest.append((o,i))
        rs=rest
    return K,rec
ZC=b'\0'*32; G=8; M=48; LIFE=6; BR=[1]; U=lambda m,x:() if m in MUT else x
did=lambda br:h0('did',br)
# ideal KEM: a table maps each ciphertext to its key and coin, and any other key gets a rejection value
def encaps(ek,th): ct=h0('ct',ek,th,n=16); CTS[ct]=(ek,th); return h0('K',ek,th),ct
def decaps(dk,ct): x=CTS.get(ct); return h0('K',*x) if x and x[0]==h0('ek',dk,n=16) else h0('rej',dk,ct)
cls=lambda sd,d:h0('cls',sd,d)[0]%G
def Addr(sd,d): dk=H('key',sd,cls(sd,d)); ek=H('ek',dk,n=16); DKOF[ek]=dk; return ek
def Lab(mu,c,ad): return xor(c[48:],h0('mask',mu,U('coins_no_ad',ad),n=16))
def Enc(d,sg,ek,mu,ad,dp=None):   # dp: a hostile payer masks another diversifier
    a=U('coins_no_ad',ad); K,ct=encaps(ek,h0('coin',mu,a,d,sg)); c=ct+xor(mu,h0('wrap',K,a))+xor(dp or d,h0('mask',mu,a,n=16))
    RULES.append((c,[d,sg,ek,mu,ad])); RULES.append((d,[mu,c,ad]))
    if ek in DKOF: RULES.append((mu,[c,DKOF[ek],ad]))
    return c
def passing(D,dt,c,ad):
    sd=h0('kem',dt,D); a=U('coins_no_ad',ad)
    for y in range(G):
        dk=h0('key',sd,y); K=decaps(dk,c[:16]); mu=xor(c[16:48],h0('wrap',K,a)); d=Lab(mu,c,ad); th=h0('coin',mu,a,d,h0('sg',dt,D,d)); ek=h0('ek',dk,n=16)
        if('no_class' in MUT or cls(sd,d)==y) and('no_reenc' in MUT or(h0('K',ek,th),h0('ct',ek,th,n=16))==(K,c[:16])): yield d,mu
def Dec(D,dt,c,ad): return next(passing(D,dt,c,ad),None)
akof=lambda seed,k,idx:H('ak',H('sk',seed,k,idx))
def mkZ(seeds,k,idx=0):
    ak=lambda x:akof(x,k,idx); seeds=sorted(seeds,key=ak); ks=[ak(x) for x in seeds]; t=2 if k=='shared' else 1
    return seeds,(k,t,idx,[(ak(x),H('view',x,k,idx,t,U('c_unbound',ks))) for x in seeds])
class Ivk:
    def __init__(s,ow,iv): s.ow,s.iv=ow,iv; o=U('dk_no_ow',ow); s.dk=H('dk',iv,o); s.dt=H('dt',iv,o); s.issued=[]
    def pk(s,D,d,f=H): bl=d if 'bl_public' in MUT else f('bl',f('bk',s.dk,D,d),s.ow); return bl,f('pk',s.ow,bl)
    def addr(s,d=None):
        d=d or rb(16); D=did(BR[0]); sg=H('sg',s.dt,D,d); s.issued.append(d); return (s.pk(D,d)[1],D,d,sg,Addr(H('kem',s.dt,D),d))
def fp(a): u=H('au',a[0],U('no_did',a[1]),a[2:]); return u[:3]+bytes(29) if 'fp_short' in MUT else u
def au(a): u=fp(a); RULES.append((u[:16],[u])); return u[:16]
def owof(nk,pol,f=H): return pol if 'pk_no_nk' in MUT else f('ow',nk,pol)
class Acct:
    def __init__(s,Z,seed=None):
        s.Z=Z; s.t=Z[1]; s.acc=H('acc',Z); vs=s.vs=H('vs',Z); s.ak=[m[0] for m in Z[3]]; s.fill=[H('fill',vs,i) for i in range(len(s.ak),16)]
        s.lv=[H('pl',a) for a in s.ak]+[H('plf',x) for x in s.fill]; s.pol=H('pol',s.t,s.lv)
        s.nk=H('nk',vs,s.pol); s.ow=owof(s.nk,s.pol); s.iv=H('iv',s.ow if 'iv_from_ow' in MUT else vs)
        s.chg,s.ovk=H('chg',vs),H('ovk',vs); s.ivk=Ivk(s.ow,s.iv)
        s.hk=H('hk',vs) if seed is None or 'hk_from_vs' in MUT else H('hk',seed,Z[::2] if 'no_acc' in MUT else s.acc)
def lamof(n,pk,f=H): return f('leaf',f('cm',n['v'],U('no_rho',n['rho']),n['rcm'],pk),n['mode'],n['amt'],n['w'])
def nfof(nk,pol,n,f=H):
    pk=f('pk',owof(nk,pol,f),n['bl']); l=lamof(dict(n,amt=0) if 'nf_no_amt' in MUT else n,pk,f)
    return f('nf',U('pk_no_nk',nk),n['rcm'],U('nf_no_lam',l),U('nf_no_bl',n['bl']))
val=lambda n:n['amt'] if n['mode'] else n['v']-n['amt']
def dummy(A,N,j,f=H): return dict(v=0,amt=0,mode=0,w=0,**{x:f('dum',A.chg,A.ow,N,j,x) for x in('rho','rcm','bl')})
def AD(nf,N,j,f=H): return f('ad',U('ad_no_nf',nf),U('ad_no_N',N),j)
def Note(k,pk,v,rho,ad,text):
    rcm=H('rcm',k,pk,v,U('no_rho',rho)); cm=H('cm',v,U('no_rho',rho),rcm,pk)
    return dict(rcm=rcm,cm=cm,hdr=mask(H('pad',k,U('pad_no_cm',cm),n=8),B(v,8)),mem=siv(H('mem',k),(ad,cm),text.encode().ljust(M,b'\0')),pk=pk,v=v,k=k)
def Open(k,pk,bl,l):
    v=0 if l['mode'] else I(xor(l['hdr'],h0('pad',k,U('pad_no_cm',l['cm']),n=8))); rcm=h0('rcm',k,pk,v,U('no_rho',l['rho']))
    if v>>51 or h0('cm',v,U('no_rho',l['rho']),rcm,pk)!=l['cm'] or (not l['mode'] and l['amt']>v): return None
    n=dict(v=v,rho=l['rho'],rcm=rcm,bl=bl,pk=pk,mode=l['mode'],amt=l['amt'],w=l['w'],lam=l['lam'],lf=l,k=k); n['val']=val(n); return n
kpay=lambda mu,ad,d,pk,f=H:f('note',mu,U('k_no_ad',ad),d,U('k_no_pk',pk))
def own(A,ad,rho,v):
    k=H('own',A.chg,ad); return Note(k,H('pk',A.ow,H('bl',k,A.ow)),v,rho,ad,'')
def pay(ovk,br,ad,rho,a,v,text,fs):
    D=did(br); assert a[1]==D or 'no_did' in MUT,'did'; u=au(a)
    mr=fs and 'mu_from_r' in MUT; mu=H('mu',fs) if mr else H('mu',ovk,D,ad,a[0],U('mu_no_au',u),fs); o=Note(kpay(mu,ad,a[2],a[0]),a[0],v,rho,ad,text)
    return dict(o,mu=mu,c=Enc(*a[2:],mu,ad),out=H('ff',fs,n=48) if mr else mask(H('out',ovk,ad,U('pad_no_cm',o['cm']),fs,n=48),a[0]+u,(a[0],u)))
CF=('nf','cm','N','hdr','c','out','mem')
def sh(t): return H('sh',t['br'],t['xin'],t['xout'],[[c[f] for f in(CF[:5] if 'rest_by_cs' in MUT else CF)] for c in t['cells']])   # under the mutant, the record and the memo are not signed
nX=lambda t:2*len(t['cells'])+len(t['xin'])+len(t['xout'])
def Build(A,C,ins,pays,xin=(),xout=(),z=None,m=None,N=None,host=None,D=None,tamper=None,truth=True,lo=0,tot=None,gift=0):
    z=z or rb(); h=len(C.b)-1; m=m or max(1,len(pays),(len(ins)+1)//2); D=D or h+9; br=BR[0]; cap=0 if lo else 2*(2*(tot or m)+len(xin)+len(xout)); sc=(lo,lo+2*m-1,D,cap)
    ch=sum(map(val,ins))+sum(C.utxo[x] for x in xin)-sum(x[1] for x in xout)-sum(p[1] for p in pays)+gift; assert ch>=cap
    V=H('V',br,U('V_no_h',C.b[h]['h']),U('no_acc',A.Z),tot or m,sc,ch,U('V_no_in',sorted(nfof(A.nk,A.pol,n) for n in ins)),U('V_no_X',list(xin)),
        [x[1] if 'V_no_Xout' in MUT else x for x in xout],[(U('V_no_adr',fp(p[0])),p[1],U('V_no_text',p[2]),p[3]) for p in pays])
    if 'counter_z' in MUT and host: host.D['ctr']+=1; r=H('r',A.hk,host.D['ctr'])
    else: r=H('r',z,U('r_no_hk',A.hk),V)
    rr=random.Random(h0('ord',N or r)); sl=list(ins)+[None]*(2*m-len(ins)); rr.shuffle(sl); ps=list(pays)+[None]*(m-len(pays))
    if 'payees_first' not in MUT: rr.shuffle(ps)
    cells=[];W=[];op=[]
    for i in range(m):
        c=dict(N=N or H('N',r,i,n=24),nf=[],cm=[],hdr=[])
        for j in(0,1):
            n=sl[2*i+j] or dummy(A,c['N'],j); nf=nfof(A.nk,A.pol,n); ad=AD(nf,c['N'],j); p=j and ps[i]
            if p: fs=0 if p[3] else H('fs',r,2*i+1); o=pay(A.ovk,br,ad,nf,p[0],p[1],p[2],fs); op.append(['pay',p[0],p[1],p[2],fs,fp(p[0])]); w=p[4]
            else: o=own(A,ad,nf,0 if i or j else ch); o.update(c=H('pack',r,2*i+j,0,n=64),out=H('pack',r,2*i+j,1,n=48)); op.append(['own',o['v']]); w=A
            if tamper: tamper(j,ad,nf,o,op)
            if truth: TRUTH[o['cm']]=(w,o['v'])
            c['nf'].append(nf); c['cm'].append(o['cm']); c['hdr'].append(o['hdr']); W.append(dict(n=n,o=o,nk=A.nk,pol=A.pol,lv=A.lv,t=A.t,ak=A.ak,real=bool(sl[2*i+j])))
        c.update({f:o[f] for f in('c','out','mem')}); cells.append(c)
    return dict(br=br,cells=cells,xin=list(xin),xout=list(xout),h=h,hb=C.b[h]['h'],W=W,op=op,sc=[sc],r=r)
def join(a,b): return dict(a,cells=a['cells']+b['cells'],W=a['W']+b['W'],op=a['op']+b['op'],sc=a['sc']+b['sc'])
def leaf(t,a,amt=0):
    c=t['cells'][a//2]; j=a%2; l=dict(br=t['br'],cm=c['cm'][j],hdr=c['hdr'][j],rho=c['nf'][j],N=c['N'],j=j,ad=AD(c['nf'][j],c['N'],j),mode=0,amt=amt,w=0,tx=t)
    if j: l.update({f:c[f] for f in('c','out','mem')})
    l['lam']=H('leaf',l['cm'],0,amt,0); return l
def lists(Z,seed):   # rule D0: the descriptor is well formed and has this seed's (ak, vb) as one member
    k,t,idx,ms=Z; ks=[m[0] for m in ms]; me=akof(seed,k,idx)
    return ks==sorted(set(ks)) and 1<=t<=len(ks)<=(15 if k=='shared' else 1) and(me in ks if 'dev_ak_only' in MUT else(me,H('view',seed,k,idx,t,U('c_unbound',ks))) in ms)
def Approve(seed,Z,t,si=0,claim=None,more=()):   # more: further references
    Zs=[Z,*more]; assert all(lists(x,seed) for x in Zs) and(not more or len(Zs)<=4 and all(x[0]=='single' for x in Zs)),'refs'
    As=[Acct(x) for x in Zs]; lo,hi,D,cap=sc=t['sc'][si]; inn=[0]*len(As); kept=[0]*len(As); named=[]
    for a in range(lo,hi+1):
        l=leaf(t,a); n=(claim or {}).get(a,t['W'][a]['n']); p=t['op'][a]; ref=max(range(len(As)),key=lambda i:nfof(As[i].nk,As[i].pol,n)==l['rho']); A=As[ref]
        if val(n) or 'dev_skip_dummy' not in MUT:
            assert nfof(A.nk,A.pol,n)==l['rho'],'nf'
            assert val(n) or 'dev_any_dummy' in MUT or nfof(A.nk,A.pol,dummy(A,l['N'],l['j']))==l['rho'],'dummy'
        inn[ref]+=val(n); assert a or (p[0]=='own' and p[1]>=cap)
        if p[0]=='own':
            o=own(A,l['ad'],l['rho'],p[1]); assert 'dev_skip_own' in MUT or(o['cm'],o['hdr'])==(l['cm'],l['hdr']); kept[ref]+=p[1]-(0 if a else cap)
        elif p[0]=='pay':
            assert l['j']==1
            o=pay(A.ovk,t['br'],l['ad'],l['rho'],*p[1:5])
            for f in('cm','hdr','c','out','mem'): assert o[f]==l[f] or 'dev_skip_'+f in MUT,f
            named.append((p[5] if 'dev_skip_fp' in MUT else fp(p[1]),p[2],p[3],not p[4]))
        else: assert 'skip_free' in MUT,'neither own nor pay'
    assert not more or 'no_kept_bound' in MUT or all(k<=i for k,i in zip(kept,inn)),'kept'
    s=sh(t); SIG.update((akof(seed,x[0],x[2]),s,sc) for x in Zs)
    if not lo: XSIG.update((x,s) for x in t['xin'])
    return named,sum(kept),sum(inn)
class Chain:
    def __init__(s): s.b=[dict(h=rb(),tx=[],lv=[])]; s.nf=set(); s.lam={}; s.utxo={}; s.pins=set(); s.snap=[]
    def fork(s,k):
        c=Chain(); c.b=s.b[:len(s.b)-k]; c.snap=s.snap[:len(s.snap)-k]
        c.nf,c.lam,c.utxo,c.pins=[copy.copy(x) for x in(s.snap[len(s.snap)-k] if k else(s.nf,s.lam,s.utxo,s.pins))]; return c
    def phi(s,t): return nX(t)*(1+t['h']%2)
    def vals(s,t): return [x for c in t['cells'] for x in c['nf']]
    def valid(s,t):
        S=sh(t); h=t['h']; v=s.vals(t)
        if t['br']!=BR[0] or not 0<=h<len(s.b) or s.b[h]['h']!=t['hb'] or len(s.b)-h>LIFE or len(set(v))<len(v) or any(x in s.nf for x in v): return False
        if any(x not in s.utxo or(x,S) not in XSIG for x in t['xin']) or len(set(t['xin']))<len(t['xin']) or any(x[1]<0 for x in t['xout']): return False
        if t.get('forged'): return True
        u=sum(s.utxo[x] for x in t['xin'])-sum(x[1] for x in t['xout']); nx=0
        for sc in t['sc']:
            lo,hi,D,cap=sc
            if lo!=nx or not lo<=hi<min(len(t['W']),2*len(t['cells'])) or h+LIFE>D or(lo==0 and not s.phi(t)<=cap<=t['W'][0]['o']['v']): return False
            nx=hi+1
            for a in range(lo,hi+1):
                w=t['W'][a]; n,o=w['n'],w['o']; c=t['cells'][a//2]; nf=c['nf'][a%2]; l=lamof(n,h0('pk',owof(w['nk'],w['pol'],h0),n['bl']),h0)
                if nfof(w['nk'],w['pol'],n,h0)!=nf or val(n)<0 or o['v']>>51 or(n['mode'] and n['v']) or h0('cm',o['v'],U('no_rho',nf),o['rcm'],o['pk'])!=c['cm'][a%2]: return False
                if val(n) and not(l in s.lam and s.lam[l]['pos']<=h): return False
                if h0('pol',w['t'],w['lv'])!=w['pol']: return False
                if sum(h0('pl',k) in w['lv'] and(k,S,sc) in SIG for k in set(w['ak']))<w['t'] and not('dummy_unsigned' in MUT and not val(n)): return False
                u+=val(n)-o['v']
        return nx==2*len(t['cells']) and u==0
    def mad(s,i,mu,N): return H('mad',len(s.b),s.b[-1]['h'],i,mu,N)
    def mine(s,txs=(),mints=()):
        s.snap.append(tuple(copy.copy(x) for x in(s.nf,s.lam,s.utxo,s.pins))); ok=[];lv=[]
        for t in txs:
            if not s.valid(t): continue
            ok.append(t); s.nf|=set(s.vals(t)); lv+=[leaf(t,a,0 if a else s.phi(t)) for a in range(2*len(t['cells']))]
            for x in t['xin']: del s.utxo[x]
            if not t.get('forged'): s.pins|={w['n']['lam'] for w in t['W'] if w['real']}
        for i,o in enumerate(mints):
            ad=s.mad(i,o['amt'],o['N']); w=(len(s.b),i); lv.append(dict({f:o[f] for f in('cm','N','c','out','mem','amt')},br=BR[0],ad=ad,rho=ad,mode=1,w=w,lam=H('leaf',o['cm'],1,o['amt'],w)))
        for l in lv: l['pos']=len(s.b); s.lam.setdefault(l['lam'],l)
        s.b.append(dict(h=rb(),tx=ok,lv=lv)); return ok
    def mk(s,A,ps,z=None):
        V=H('Vm',BR[0],A.Z,U('Vm_no_h',(len(s.b),s.b[-1]['h'])),[(fp(p[0]),*p[1:4]) for p in ps]); r=H('r',z or rb(),A.hk,V); o=[]
        for i,p in enumerate(ps):
            N=r if 'salt_is_r' in MUT else H('N',r,i,n=24); ad=s.mad(i,p[1],N); d=pay(A.ovk,BR[0],ad,ad,p[0],0,p[2],0 if p[3] else H('fs',r,i)); TRUTH[d['cm']]=(p[4],0); o.append(dict(d,N=N,amt=p[1]))
        return o
    def x(s,v):   # a transparent output of value v
        o=rb(); s.utxo[o]=v
        for sn in s.snap: sn[2][o]=v
        return o
def In(iv,l):
    D=did(l['br']); rs=list(passing(D,iv.dt,l['c'],l['ad'])) if 'c' in l else[]
    for d,mu in[(d,r[1]) for r in(rs if 'no_reenc' in MUT else rs[:1]) for d in(iv.issued if 'pk_not_from_d' in MUT else[r[0]])]:
        bl,pk=iv.pk(D,d,h0); n=Open(kpay(mu,l['ad'],d,pk,h0),pk,bl,l)
        if n and('credit_needs_mem' not in MUT or memo(n['k'],l) is not None): return n
def memo(k,l): p=unsiv(h0('mem',k),(l['ad'],l['cm']),l.get('mem') or ZC); return p and p.rstrip(b'\0').decode('latin1')
def Own(A,l):
    if l['mode']: return None
    k=h0('own',A.chg,l['ad']); bl=h0('bl',k,A.ow); return Open(k,h0('pk',A.ow,bl),bl,l)
def Out(ovk,l):
    if 'out' not in l: return None
    a=xor(l['out'],h0('out',ovk,l['ad'],U('pad_no_cm',l['cm']),0,n=48)); mu=h0('mu',ovk,did(l['br']),l['ad'],a[:32],U('mu_no_au',a[32:]),0); k=kpay(mu,l['ad'],Lab(mu,l['c'],l['ad']),a[:32],h0)
    n=Open(k,a[:32],None,l); return n and(a[32:],n['v'],memo(k,l),k,mu)
def sblock(A,b): return [n for n in(Own(A,l) or In(A.ivk,l) for l in b['lv']) if n]
def uniq(ns): return ns if 'scan_list' in MUT else list({(n['lam'] if 'set_by_lam' in MUT else(n['lf']['cm'],n['mode'],n['w'])):n for n in sorted(ns,key=lambda n:-n['lf']['pos'])}.values())[::-1]  # earliest leaf per (cm, mode, w)
def scan(A,C,shuf=False): return uniq([n for b in(R.sample(C.b,len(C.b)) if shuf else C.b) for n in sblock(A,b)])
def unspent(A,C,ns): s={l['rho'] for b in C.b for l in b['lv']}; return [n for n in ns if n['val'] and nfof(A.nk,A.pol,n,h0) not in s]
def Auth(A,C,l): return l['rho'] in {nfof(A.nk,A.pol,n,h0) for n in scan(A,C)+[dummy(A,l['N'],l['j'],h0)]}
def believe(A,C,l,xs=()): return Out(A.ovk,l) if(Auth(A,C,l) or 'believe_X' in MUT and set(xs)&set(l['tx']['xin'])) else None
def truth(A,C): return sum(val(dict(l,v=TRUTH[l['cm']][1])) for x,l in C.lam.items() if l['cm'] in TRUTH and TRUTH[l['cm']][0] is A and x not in C.pins)
bal=lambda ns:sum(n['val'] for n in ns)
class User:
    def __init__(s,sh_=False,seeds=None):
        s.seeds,s.Z=mkZ(seeds or[rb() for _ in range(3 if sh_ else 1)],'shared' if sh_ else 'single'); s.A=Acct(s.Z,(seeds or s.seeds)[0]); s.ad=[s.A.ivk.addr() for _ in(0,1)]
    def sign(s,t,**k):
        for x in s.seeds[:2]: r=Approve(x,s.Z,t,**k)
        return r
    def force(s,t,si=0): SIG.update((a,sh(t),t['sc'][si]) for a in s.A.ak); XSIG.update((x,sh(t)) for x in t['xin']); return t
    def notes(s,C): return unspent(s.A,C,scan(s.A,C))
def reads(adv,C): return [i for i,b in enumerate(C.b) if b['h'] not in adv]   # keyless: the messages of the diskless wallet
class Host:
    def __init__(s,u): s.u=u; s.D=dict(cache={},locks=set(),ctr=0); s.past=[]
    def view(s,C):
        ns=[];msg=[];exp=reads(set(s.D['cache']),C)
        for i,b in enumerate(C.b):
            k=i if 'cache_height' in MUT else b['h']
            if k not in s.D['cache']:
                msg.append(i); x=sblock(s.u.A,b)
                if x or 'cache_hits_only' not in MUT: s.D['cache'][k]=x
            ns+=s.D['cache'].get(k,[])
        assert 'cache_height' in MUT or(msg==exp and not reads(set(s.D['cache']),C)),'reads'
        return unspent(s.u.A,C,uniq(ns))
    def disk(s): return dict(cache=dict(s.D['cache']),locks=set(s.D['locks']),ctr=s.D['ctr'])
def fields(t): return [x for c in t['cells'] for x in c['nf']+c['cm']+c['hdr']+[c['N'],c['c'][:16],c['c'][16:48],c['c'][48:],c['out'],c['mem']]]
def norep(ts): f=[x for t in ts for x in fields(t)]; return len(f)==len(set(f))
def to(u,v,text='hi',keep=1,i=0): return (u.ad[i],v,text,keep,u.A)
def setup(k=3,shared=False,z=None):
    us=[User(shared and i==0) for i in range(3)]; C=Chain()
    for i in range(k): C.mine((),C.mk(us[2].A,[to(u,1000,keep=i%2) for u in us],z))
    return us,C
def send(u,C,ins,pays,**k): t=Build(u.A,C,ins,pays,**k); u.sign(t); return t
def reset(mut,seed):
    MUT.clear(); MUT.update(mut); R.seed(seed); BR[0]=1
    for g in(RULES,PADS,SIG,XSIG,TRUTH,DKOF,CTS): g.clear()
