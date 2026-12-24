# public.py: public side of the ledger model. Calls, relation, compiled proofs (ideal IOP boxes), covers, validator (full and pruned). on(c) is False when clause c is deleted.
import hashlib,functools
M=set()
def on(s): USED.add(s);return s not in M
USED=set()
# Toy parameters. E, LAG, LA: epoch, lag, life; DEL: deepest undo; HM, HN: first heights of branches 1 and 2; KS: steps; NMB: bits of a name; PID: the parameter id.
# Variants, off by default: RB (branch 2 moves timing), SG (signature inside the group proof).
P=dict(E=4,LAG=1,LA=3,DEL=2,DT=6,DI=4,DF=4,CUT=3,RM=12,NX=8,CB=4,W0=8,WD=32,SC=64,HB=3,RS=2,RX=3,DK=2,HM=3,HN=9,NMB=256,LISTS=3,FL=2,PR=2,GR=9,SR=20,KS=(1,3,5,7),EP=9,PL=400,RN=3,SG=0,NL=2,TM=(35,15,31,85,2,50,80,7,3,5,37,29,4,9999),TP=5,ZB=dict(L=(1,2,1),A=(0,0,0),N4=(2,1,2),N1=(1,1,2)),SD=1,SUB=9,MAT=2,MN=3,RB=0)
MAXV=256;MOD=2048;LMX=1024;PID=b'pid';Z=b'\0'
def hi(t,*a): return hashlib.blake2b(repr((t,a)).encode(),digest_size=32).digest()      # boxes, wallets
def _fl(a,o):
    for x in a:
        if isinstance(x,bytes): o.append(x.rstrip(b'\0'))
        elif isinstance(x,int): o.append(x.to_bytes((x.bit_length()+7)//8,'little') if x>=0 else b'-%d'%x)
        elif isinstance(x,str): o.append(x.encode())
        elif x is None: o.append(b'')
        else: _fl(x,o)
    return o
def h(t,*a):      # hash calls: fields flat, zero fill and trailing zero fields ignored
    o=_fl(a,[t.encode()])
    while not o[-1]: o.pop()
    return hashlib.blake2b(b''.join(len(x).to_bytes(2,'little')+x for x in o)).digest()
G=lambda *a:hi('@G',*a)
GG=lambda r,*a:h('G.'+r,*a)[:32]
G1=lambda *a:hi('@G1',*a)
def X(*a):
    r=0
    for y in a: r^=int.from_bytes(y[:32],'little')
    return r.to_bytes(32,'little')
MX=2**256-1
def name(y):
    v=int.from_bytes(h('nm',y)[:32],'little')&(2**P['NMB']-1)
    return (v&~1)|(1^((v>>1)&1)) if on('nm.bit') else v
rule=lambda br:P['RB'] if br==2 and P['RB'] else(P['LAG'],P['LA'],P['E'])      # (lag, life, epoch length); RB: branch 2 moves them
def era(t,br=2):
    E=P['E'];f0=(P['HN']-1)//E
    return t//E if t<f0*E or br<2 else f0+(t-f0*E)//rule(2)[2]
ix=lambda l,br:era(max(l-rule(br)[0],0),br)
pb=lambda l,br:int(era(l+rule(br)[1]-1,br)>ix(l,br))
fe=lambda f:ix(f['l'],f['br'])
fp=lambda f:pb(f['l'],f['br'])
def cites(l,t):      # block t may cite anchor l
    br=branch(t);t0=P['HN'];f0=era(t0-1)
    return (t<l+rule(br)[1] or not on('v.life')) and(br<2 or not P['RB'] or(l>t0-P['LA'] or not on('b.old')) and(ix(l,1)>=f0 or not on('b.ix1')) and(ix(l,2)>=f0 or not on('b.ix2')))
branch=lambda t:0 if t<P['HM'] else 1 if t<P['HN'] else 2      # 0 = direct stage; 1, 2 = merged stage
Kof=lambda l,br:min([k for k in P['KS'] if k>=ix(l,br)] or[P['KS'][-1]])
lty=lambda br,l:('L',br,Kof(l,br))
aty=lambda br:('A',br)
sdep=lambda br:P['SD']
nty=lambda br,t,cb=0:('N',br,Kof(t,br),cb or P['CB'])
size=lambda n,p,R:1+(n*(1+p)+R)//8
floor=lambda f,p=None:P['PR']*(size(f['n'],fp(f) if p is None else p,f['R'])+bool(f.get('tp',(0,))[0]))      # signatures at their fixed length
COIN={};SK={}      # COIN: values of coins of the ideal transparent side, which grants a coin of any value on request and so covers whatever coinbases and withdrawals pay out; SK: tests skipped by the freezing game's guard: f = its form, old = number of seals that are still tested
tsg=lambda i,m:hi('ts',i,m)
sgs=lambda f:f['sg'] if 'sg' in f else(tsg(f['tp'][0],mf(f)),)*bool(f['tp'][0])
sgfmt=lambda f:len(sgs(f))==bool(f['tp'][0]) and all(len(x)==32 for x in sgs(f))
# ---- calls
kdf=lambda vk,uw:h('kd',h('vk',1,vk),uw)      # uw: the upgrade word, zero for honest keys
akf=lambda bl,kd:h('ak',bl,kd)
pkf=lambda kd,bl,nk:h('pk',akf(bl,kd if on('f.kd') else Z),h('nk',nk if on('f.nk') else Z,PID))
owf=lambda rcm,pk:h('ow',rcm,pk)
cmf=lambda ow,a,j,v:h('cm',ow,a if on('f.cma') else 0,j if on('f.cmj') else 0,PID,v%MAXV if on('f.cmv') else 0)[:62]      # v, b and lm have fields of fixed width, in which they wrap
wd=lambda w,b:w[:62].ljust(62,Z)+(b%65536).to_bytes(2,'little')
leaf=lambda w,b:wd(w,(b if on('f.leafb') else 0)+4096)
cw=lambda c:wd(c,4096) if c!=Z else Z
kxf=lambda nk,rcm,c:X(h('k1',nk,cw(c)),h('k2',rcm,cw(c)))
ynf=lambda kx,c,f:h('nf',kx,PID,cw(c),f)
ydm=lambda s,f,c=Z:h('dm',s,PID,Z,f) if on('f.dm') else h('nf',s,PID,cw(c),f)
ocm=lambda o:cmf(owf(o['rcm'],pkf(o['kd'],o['bl'],o['nk'])),o['a'],o['j'],o['v'])
oy=lambda o,f,c=None:(lambda c:ynf(kxf(o['nk'],o['rcm'],c),c,f))(c or ocm(o))
def Df(o0,w,cap,lm,idw,cs):
    D=h('fe',h('fe',o0 if on('B.ow') else Z,w if on('B.w') else 0,cap if on('B.cap') else 0,lm%65536 if on('B.lm') else 0,0),idw if on('B.id') else 0,1)
    for i,c in enumerate(cs): D=h('D',D,cw(c) if on('B.c') else Z,i+1)
    return D
Dk=lambda D,kd,k=0:h('D',D,kd if on('B.kd') else Z,3) if not P['SG'] else h('D',D,h('ap',k if on('w.klink') else 0,kd if on('B.kd') else Z),4)      # SG: the variant that checks a signature inside the group proof
wrf=lambda k,kx,bl,nu,i:X(k,h('w1',kx,nu,i),h('w2',bl,nu,i))
nap=lambda f:0 if P['SG'] else f['R']
Bf=lambda th,sm,st,D,n,g:h('B',th,sm if on('B.sm') else 0,tuple(v if on('B.'+k) else 0 for k,v in zip(('acc','rem'),st)),D,n*on('B.n')+4096*g*on('B.g'))
alf=lambda f,g:h('psi',h('list',f['a'],len(f['a'])) if on('f.A') else f['a'][g%len(f['a'])],g if on('f.alg') else 0)[:32]
alm=lambda t,i:(h('mint',t if on('f.mt') else 0,i//2 if on('f.mi') else 0)[:32],i%2)
ng=lambda f:(f['n']+1)//2
pby=lambda x:x if isinstance(x,bytes) else repr(x).encode()
lam=lambda f,j:h('fm',pby(f['parts'][j]))[:32]
SIGNED=('br','n','vbal','exp','tp','cm','parts','a','R')
def mf(f): g=lambda k:f[k] if on('m.'+k) else 0;return h('tx',PID,g('br'),g('n'),g('R'),g('vbal'),h('fm',g('exp'),g('tp'))[:32],g('a'),g('cm'),[lam(f,j) for j in range(len(f['parts'])) if on('m.parts' if j else 'm.part0')])[:32]
pcf=lambda k,vk:h('rk',k,vk)
pub=lambda z:h('pub',z)
quo=lambda rt,hv,t:h('po',rt,hv,t if on('q.th') else 0)
# ---- trees
@functools.lru_cache(None)
def emp(t,d,l0,pad):
    return pad if d==0 else h(t,emp(t,d-1,l0,pad),emp(t,d-1,l0,pad),l0+d)
def tree(t,l,d,pad,l0=0,pads=None):
    L=[list(l)]
    for k in range(d):
        a=L[-1];e=pads(k) if pads else emp(t,k,l0,pad)
        L.append([h(t,a[i],a[i+1] if i+1<len(a) else e,l0+k+1) for i in range(0,len(a),2)])
    e=pads or(lambda k:emp(t,k,l0,pad))
    return L,e
def root(T): L,e=T;return L[-1][0] if L[-1] else e(len(L)-1)
def path(T,i): L,e=T;return tuple(((i>>k)&1,L[k][(i>>k)^1] if (i>>k)^1<len(L[k]) else e(k)) for k in range(len(L)-1))
def climb(t,x,p,l0=0):
    for k,(b,s) in enumerate(p): x=h(t,s,x,l0+k+1) if b else h(t,x,s,l0+k+1)
    return x
btree=lambda lv:tree('node',lv,P['DI'],0)
ttree=lambda br:tree('node',br,P['DT'],0,P['DI'],lambda k:emp('node',P['DI']+k,0,0))
_FC={}
def filef(S):
    k=(tuple(sorted(S)),P['DF'],on('f.pad'))
    if k not in _FC:
        if len(_FC)>20000: _FC.clear()
        z=[0,*k[0]]+[MX]*3;Q=[tuple(z[i:i+4]) for i in range(0,len(k[0])//3*3+1,3)];pad=(MX,)*4 if k[2] else(0,MX,MX,MX)
        _FC[k]=Q,tree('file',[h('leaf',q) for q in Q[:2**P['DF']]],P['DF'],h('leaf',pad)),pad
    return _FC[k]
def tops(S): Q,T,pd=filef(S);return root(T),tuple(T[0][P['CUT']])
# ---- ideal boxes
SIG={};TSIG=set();ORC=[]
def orc(x): ORC.append(x);return len(ORC)-1
ver=lambda vk,m,s:SIG.get((vk,m))==s and s is not None
# ---- relation of group g. x = dict(f, rt, R, zid)
def auth(w,f,ip,pt=None):      # ring and seat conditions: one seat a group, spread along a range
    acc,rem=w['st'];th=w['tb'];a0,r0=w['st2'];g=f['g']
    if g==0:
        if on('q.end') and r0: return False
        a0,r0=0 if on('q.a0') else w.get('a0',0),th if on('q.r0') else w.get('r0',th)
    if on('q.kdlink') and w['D2']!=Dk(w['Ds'],w['kd'],w['k']): return False
    if on('q.po') and w['kd']!=quo(w['rq'],w['hv'],th) or on('q.on1') and not th&1 or on('q.tm') and th>=16 or on('q.R') and w['on'] and g>=f['R']: return False
    if P['SG']:
        if on('w.ver') and(w['on'] or on('w.ver0')) and not ver(w['vk'],f['m'],w['sig']) or on('w.ct') and pt['ct']!=(X(w['sig'] or Z,h('st',w['k'],pt['nu'],256)) if g<f['R'] else Z): return False
        if on('w.climb0') and not w['on'] and climb('pn',kdf(w['vk'],w['uw']),w['path'])!=w['rq']: return False
    elif on('r.pc') and ip!=pcf(w['k'],w['vk']): return False
    if w['on']:
        if on('q.climb') and climb('pn',kdf(w['vk'],w['uw']),w['path'])!=w['rq'] or len(w['path'])!=2: return False
        e=1<<sum(b<<i for i,(b,_) in enumerate(w['path']))
        if on('q.dist') and a0&e or on('q.acc') and acc!=a0|e or on('q.rem') and rem!=r0>>1: return False
    elif on('q.acc0') and acc!=a0 or on('q.rem0') and rem!=r0: return False
    return True
swf=lambda w:hi('sw',fz({k:w[k] for k in('kd','th','sm','th2','sm2','D2','w','cap','lm','ow','v1')}),[(o['re'],o['v'],o.get('rcm'),o.get('s')) for o in w['in']])
ewf=lambda w,nu:(h('st',w['ke'],nu,1)[:32],X(swf(w),h('st',w['ke'],nu,1)[32:]))
def pubf(x,g):      # what rows and Tie read; the validator computes it
    if 'm' in x: return dict(m=x['m'],g=x['s'])
    f=x['f'];e=fe(f);p=fp(f);al=alf(f,g);cm=(f['cm0'],)+f['cm']+(cmf(Z,al,1,0) if on('v.offcm') else f.get('oc'),);nf=f['nf']+(tuple(name(ydm(Z,e+d)) for d in range(p+1)) if on('v.offnf') else f.get('on'),)
    return dict(g=g,n=f['n'],R=f['R'],l=f['l'],e=e,p=p,fee=f['fee']*(g==0),vbal=f['vbal']*(g==0),id=f['tp'][0],al=al,cm=cm[2*g:2*g+2],nf=nf[2*g:2*g+2],a=f['a'][g%ng(f)],a2=f['a'][(g-1)%ng(f)],rt=x['rt'],tops=tuple(t for _,t in x['R']),**({'m':mf(f)} if P['SG'] else{}))
def rel(ty,x,pt,w,ip):
    if ty[0]=='A': return not on('a.rel') or ip==pcf(w['k'],pub(w['z']))
    l,e,p,n,g,fee,vb,al,cm=(x[k] for k in('l','e','p','n','g','fee','vbal','al','cm'));cs=[];tot=0
    if not auth(w,x,ip,pt) or len(cm)<2 or any(len(z)!=2 for z in(w['in'],w['ow'],pt['y'],pt.get('wr',cm))): return False
    for i,o in enumerate(w['in']):
        if on('r.b') and not 0<=o.get('b',0)<4096: return False
        if o['re']:
            if on('r.vin') and not 0<=o['v']<MAXV: return False
            c=ocm(dict(o,kd=w['kd'] if on('r.kd') else o['kd'])) if on('r.cm') else o['c']
            if on('r.path') and climb('node',leaf(c,o['b']),o['path'])!=x['rt']: return False
            if on('r.plen') and len(o['path'])!=P['DI']+P['DT']: return False
            kx=kxf(o['nk'],o['rcm'],c);y=lambda q:ynf(kx,c,q)
            for q_ in range(o['b']+(not on('r.fb')),min(e-(not on('r.fe')),ty[2])):
                q,k,pa=o['rd'].get(q_,((0,)*4,0,()));v=name(y(q_))
                if not on('r.read'): break
                if k not in range(3) or len(q)!=4: return False
                if not(q[k]<v or q[k]==v and not on('r.lo')) or not(v<q[k+1] or v==q[k+1] and not on('r.hi')): return False
                if on('r.fpath') and(len(pa)!=P['CUT'] or climb('file',h('leaf',q),pa) not in x['tops'][q_ if on('r.fown') else o.get('fo',q_)]): return False
            if P['SG'] and on('w.wr%d'%i) and pt['wr'][i]!=wrf(w['k'],kx,o['bl'],pt['nu'],i): return False
        else:
            if on('r.dv') and o['v'] or ty[1]==0 and on('r.be') and o.get('b')!=e: return False
            c=Z if on('r.dc') else o.get('c',Z);y=lambda q:ydm(o['s'],q,o.get('c',Z))
        tot+=o['v'];cs.append(c)
        if on('r.y0') and pt['y'][i][0]!=y(e) or p and on('r.y1') and pt['y'][i][1]!=y(e+1): return False
    if on('r.c0') and cm[0]!=cmf(w['ow'][0],al,0,w['w']-fee): return False
    if on('r.c1') and cm[1]!=cmf(w['ow'][1],al,1,w['v1']): return False
    if on('r.v1') and not 0<=w['v1']<MAXV: return False
    if on('r.fee') and fee>w['cap'] or on('r.cap') and w['cap']>w['w'] or on('r.w') and w['w']>=MAXV or on('r.lm') and l>w['lm'] or on('r.lmhi') and w['lm']>=LMX: return False
    if on('r.bal') and(w['sm2']+tot-w['v1']-w['w']-vb-w['sm'])%MOD or not 0<=w['sm']<MOD or on('r.wid') and not(0<=w['sm2']<MOD and max(w['st']+w['st2'])<16 and w['lm']<65536 and all(0<=o.get('b',0)+4096<65536 for o in w['in']) and all(o['j']<256 and all(b in(0,1) for b,_ in o['path']) for o in w['in'] if o['re'])): return False
    if on('r.pbit') and any(b not in(0,1) for b,_ in w['path']): return False
    if on('r.B') and pt['B']!=Bf(w['th'],w['sm'],w['st'],Dk(Df(w['ow'][0] if g==0 else Z,w['w'],w['cap'],w['lm'],x['id'],cs),w['kd'],w['k']),n,g): return False
    if on('r.B2') and pt['B2']!=Bf(w['th2'],w['sm2'],w['st2'],w['D2'],n,(g-1)%ng(x)): return False
    return ty[1]>0 or not on('r.ew') or pt.get('ew')==ewf(w,pt.get('nu'))
def tie(r,b):
    x=r['pub'];pt=b['pt']
    for i,q in enumerate(x['nf']):
        for d in(0,1):
            if d<=x['p']:
                if on('t.y%d'%d) and q[d:d+1]!=(name(pt['y'][i][d]),): return False
            elif on('t.zero') and pt['y'][i][d]!=Z: return False
    return not(on('t.a') and x['a']!=name(pt['B']) or on('t.a2') and x['a2']!=name(pt['B2']))
# ---- compiled proofs
fz=lambda d:tuple((k,fz(v)) for k,v in sorted(d.items())) if isinstance(d,dict) else tuple(fz(v) for v in d) if isinstance(d,(list,tuple)) else d
CORE=SIGNED+('l','fee','cm0','nf')
KN=dict(br='branch',exp='expiry',l='anchor',cm0='change',parts='mu')
core_=lambda **k:h('core',[(a,k[a],'|') for a in sorted(k)])
def nxf(x):
    if 'm' in x: return x['m'] if on('a.m') else 0
    if '_n' not in x: f=x['f'];x['_n']=GG('nx',core_(lens=[len(pby(y)) for y in f['parts']],**{KN.get(k,k):f[k] if k!='parts' else[lam(f,j) for j in range(len(f[k]))] for k in CORE if on('x.'+k)}),x['rt'] if on('x.rt') else 0,x['zid'] if on('x.zid') else 0)
    return x['_n']
@functools.lru_cache(4096)
def nrf(R):
    n=GG('hist0',PID)
    for f,(r,t) in enumerate(R): n=GG('hist',f,n,GG('rec',f,0,P['CUT'],len(t),0,r,t))
    return n
PF=('y','B','B2','nu','ew','wr','ct')
def pch(pt): return [(list(zip(*pt[k])) if k=='y' and isinstance(pt[k],tuple) else pt[k]) if on('p.'+k) else 0 for k in PF[:3] if k in pt],[pt[k] if on('p.'+k) else 0 for k in PF[3:] if k in pt]
rtf=lambda o,ip=0,k='L':h('cr',ip if on('c.pc'+k) else 0,o+1)
cut=lambda u:u[:60]
sd=lambda r:sdep(r['ty'][1]) if r['ty'][0]=='L' else 0
def cs_(r,b,Rt,k):      # c_1..c_k; at depth 0 the nonce stands here
    nx=r['nx'] if on('c.nx') else 0;z=not sd(r);a,q=pch(b['pt']);u=[h('dg',b['key'],nx,a,q,Rt if on('c.rt') else 0,1,b['n'][0]*z)]
    for i in range(1,k): u.append(h('dg',u[-1] if on('c.chain') else 0,h('ms',nx,b['ms'][i],i+1),i+1,b['n'][i]*z))
    return u
def top(r,b,i,u):      # climb the sheaf from the record's place
    pl=r['gi'] if on('c.place') else b.get('pl',r['gi']);sb=b['sib'][i]
    if len(sb)!=sd(r): return None
    for k,s in enumerate(sb): u=h('oct',*((s,u) if pl>>k&1 else(u,s)),i+1,k+1,b['n'][i]*(k==len(sb)-1))
    return cut(u)
opens=lambda r,hd:top(r,hd,0,cs_(r,hd,hd['Rt'],1)[0])==r['stub'][0]
def coin(*q): a=h('query',q);return a[0],a[1:33],a[33:]
zb=lambda g,t,i:g%2**P['ZB'][t[0]+(str(t[3]) if t[0]=='N' else'')][i]
def dleaf(ty,x,stub,gi,k=None):      # Derive
    A='m' in x;nx=nxf(x);hs=() if A else nrf(x['R']);lk=0;g=[];rho=[]
    for i in range(k or P['RN']):
        z=i==0 or on('g.x2');a,lk,c=coin(ty if on('g.ty') else 0,nx if on('g.nx') and z else 0,hs if on('g.nr') and z else 0,lk if on('g.lk') else 0,[(d if on('g.d%d'%(j+1)) else 0,(x['s']*on('a.s') if A else gi>>sdep(ty[1]) if on('g.u') else 0)*z,j+1) for j,d in enumerate(stub[:i+1]) if z or j==i]);g.append(zb(a,ty,i));rho.append(c)
    return dict(ty=ty,x=x,gi=x['s'] if A else gi,nx=nx,hist=hs,pub=k or pubf(x,gi),stub=tuple(stub),g=tuple(g),rho=tuple(rho),lk=lk,nv=())
HF=('tys','nm','pi')
def dq(d): return tuple(v if on('n.'+k) else 0 for k,v in zip(('kap','dep','j'),d))
hdq=lambda hd,o=lambda k:1:[((a or'void') if o('n.tys') else 0,b if o('n.pi') else 0,c if o('n.nm') else 0) for a,b,c in zip(hd['tys'],hd['pi'],hd['nm'])]
def dnode(ty,hd,stub,cl,nv,k=None,low=0):      # cl: nonces, then the evaluation
    t=ty if on('n.id') else'N';g=[];rho=[];L=[]
    cl=list(cl)
    for i in range(k or P['RN']):
        for x in range(cl[i]>>low<<low,(cl[i]>>low)+1<<low):      # logs drop the low bits; the validator takes the least that grinds
            a,lk,c=coin((L[-1] if on('n.lk') else 0) if i else t,i+1,t,() if i else hdq(hd,on),[cl[-1]]*(i==2 and on('n.om')),dq(stub[i]),x)
            if not zb(a,ty,i): break
        cl[i]=x;g.append(zb(a,ty,i));rho.append(c);L.append(lk)
    return dict(ty=ty,hd=hd,stub=tuple(stub),cl=tuple(cl),g=tuple(g),rho=tuple(rho),lk=lk,q1=L[0],nv=tuple(nv))
def rederive(r): return dleaf(r['ty'],r['x'],r['stub'],r['gi']) if r['ty'][0]!='N' else dnode(r['ty'],r['hd'],r['stub'],r['cl'],r['nv'])
cz=lambda d:[(k,cz(d[k]),'|') for k in sorted(d)] if isinstance(d,dict) else d
SF=('ty','nx','hist','pub','gi','stub','cl','rho','lk','hd','nv')
PN=dict(l='anchor',al='psi',a2='a_prev',m='txid',tops='subroots')
def rcan(r,o=lambda k:1): return h('record',[(q,hdq(r[q]) if q=='hd' else cz({PN.get(a,a):b for a,b in r[q].items()}) if q=='pub' else r[q],'|') for q in SF if q in r and o(q)])
def rid(r):
    if 'id' not in r: r['id']=rcan(r)
    return r['id']
def nmf(R):
    r=R[0];o=lambda c,v:v if on('n.nm'+c) else 0;z=lambda t:t if on('n.nmrole') else'label'
    if 'hd' in r: return GG(z('labelN'),o('lk',r['lk']),o('ty',r['ty']),o('nv',r['nv']))
    x=GG(z('label1'),o('lk',r['lk']),o('g',r['gi']));return GG(z('label2'),x,o('ap',R[1]['lk']),o('g',r['gi'])) if R[1:] else x
nat=lambda hd,c,R,rho:h('nat',hdq(hd),c,[rid(r) for r in R],rho)[:16]
junk=lambda o,c,rho:hi('junk',o,c,rho)[:16]
msg=lambda o,rho,i:hi('msg',o,rho[:i])
def es_(b): return[h('e',rtf(b['o']))]+[h('e',m,i) for i,m in enumerate(b['ms']) if i]
def digs(r,b):      # the hash tests of Check
    if r['ty'][0]!='N':
        return all(top(r,b,i,u)==r['stub'][i] or not on('c.d%d'%(i+1)) for i,u in enumerate(cs_(r,b,rtf(b['o'],b['ip'],r['ty'][0]),P['RN'])))
    for u,(k,d,j),pa in zip(es_(b),r['stub'],b['pa']):
        if on('c.plen') and len(pa)!=d or on('c.pj') and sum(x<<i for i,(x,_) in enumerate(pa))!=j: return False
        for x,s in pa: u=h('ck',s,u) if x else h('ck',u,s)
        if on('c.kap') and u!=k: return False
    return True
def pref(r,b,i):      # two openings differ only in what the relation reads
    a=(r['ty'],r['pub'].get('m') if 'm' in r['x'] else fz(r['pub']),fz(b['pt']),b['ip'],b['o']) if r['ty'][0]!='N' else(r['ty'],fz(r['hd']),b['o'])
    return a+(tuple(b['ms'][:i+1]),r['rho'][:i],r.get('cl',(0,))[-1] if i==2 else 0)
def loose(r,b):      # the ideal proofs promise nothing if a coin is not the oracle's, or if its query is open to two prefixes
    q=rederive(r)
    if any(q[k]!=r[k] for k in('rho','pub') if k in r): return True
    if b.get('alt'):
        r2,b2=b['alt'];r2=rederive(r2)
        if q.get('nx')!=r.get('nx'): r2['nx']=r['nx']      # a record that names another nx does so in both openings
        if 'gi' in r and(r['gi']^r2['gi'])%2**sd(r): return False      # places of one sheaf share coins by design
        return digs(r2,b2) and any(r2['rho'][i]==r['rho'][i] and pref(r,b,i)!=pref(r2,b2,i) for i in range(P['RN']))
def cont(R,B,t): return all(check(x,y) or i and not on(t+'.apchk') for i,(x,y) in enumerate(zip(R,B))) and(len(R)!=2 or not on(t+'.phi') or B[0].get('ip')==B[1].get('ip'))
_CK={}
def check(r,b):
    k=(rid(r),id(b),id(r.get('x')))
    if k not in _CK: _CK[k]=(_check(r,b),b,r)
    return _CK[k][0]
def _check(r,b):
    if b is None or (r['ty'][0]!='N')!=('pt' in b) or not digs(r,b): return False
    if loose(r,b): return True
    if any(b['ms'][i]!=msg(b['o'],r['rho'],i) for i in range(1,P['RN'])): return False
    w=ORC[b['o']]
    if r['ty'][0]!='N': return w is not None and(r['ty'][0]=='A')==('z' in w) and rel(r['ty'],r['pub'],b['pt'],w,b['ip'])
    for c,nv in enumerate(r['nv']):
        if nv==junk(b['o'],c,r['rho']): continue
        R,B=w[c] if w else((),())
        if nv==nat(r['hd'],c,R,r['rho']) and cont(R,B,'n') and(on('s.headall') or not R or R[0]['ty'][0]=='N' or tie(R[0],B[0])): continue
        R,R2=b.get('late',{}).get(c,(None,None))      # content fixed after the coins
        if R is None or nv!=nat(r['hd'],c,R,r['rho']): return False
        if tuple(x['ty'] for x in R)!=r['hd']['tys'][c] or not adm(r['ty'],r['hd']['tys'][c]) or nmf(R)!=r['hd']['nm'][c]: continue
        if R2 and nmf([dict(rederive(x)) for x in R2])==nmf(R) and[rid(x) for x in R2]!=[rid(x) for x in R]: continue
        return False
    return True
def sst(I):      # what the seal hashes; item = (kind, records)
    hx=lambda r:(rcan(r,lambda q:q in('ty','nx','pub','gi') and on('s.h'+q)),r['stub'][0] if on('s.h1') else 0)
    wh=lambda r:rcan(r,lambda q:on('s.'+q))
    return G1(tuple((k,hx(R[0])) if k=='head' else('head',hx(R[0])) if k=='full' and not on('s.kind') else(k,tuple(wh(r) for r in(R if on('s.ap') else R[:1]))) for k,R in I if on('s.has'+k)))
def sealok(s,I):      # ideal: true for the list it was made on
    I2,Bs=ORC[s]
    if sst(I2)!=sst(I): return False
    for(k,R),B in zip(I2,Bs):
        if k=='head':
            if on('s.headall') and(on('s.open') and not opens(R[0],B[0]) or on('s.tie') and not tie(R[0],B[0])): return False
        elif on('s.'+k) and not cont(R,B,'s') or k=='full' and on('s.ftie') and not tie(R[0],B[0]): return False
    return True
class Bad(Exception): pass
def need(c,ok):
    if not ok and on(c): raise Bad(c)
def must(ok,why):
    if not ok: raise Bad(why)
wup=lambda S:S-(-S//P['WD'])
wt=lambda R:wup(sum(R[0]['hd']['pi'])) if 'hd' in R[0] else P['W0']
adm=lambda ty,y:y==() or y[0][1]==ty[1] and y[0][0]!='A' and y[0][2] in P['KS'] and(y[0][0]=='L' or y[0][3] in(1,P['CB'])) and 0<=P['KS'].index(ty[2])-P['KS'].index(y[0][2])<=(1 if y[0][0]=='L' else 9) and y[1:] in((),((aty(ty[1]),),())[y[0][0]=='N'])
sig=lambda x:(x['pub']['e'],sum(map(len,x['pub']['tops'])))
def walk(oc,cx,up=0):      # the validator rebuilds records from the leaves up
    if oc[0]=='L':
        if oc[1] is None: need('v.applied',False);r=[dleaf(*y) for y in oc[2]]      # a live record of no form of this block
        else: must(oc[1] in cx['X'],'ptr');r=cx['X'][oc[1]][:2 if on('v.pairN') else len(oc[2])]
        cx['lv'].append((oc[1],up));return r
    _,ty,hd,ptr,cl,slots=oc;br=cx['br']
    need('v.nodeM',br>=1);need('v.nty',ty[1]==br);must(ty[2] in P['KS'] and len(ptr)==P['RN']==len(cl)-1 and ty[3] in(1,P['CB']) and len(slots)==ty[3]==len(hd['tys'])==len(hd['pi']),'fmt')
    must(all(0<=i<len(cx['roots']) for i,j in ptr),'ptr');stub=[cx['roots'][i]+(j,) for i,j in ptr];cx['used']|={i for i,j in ptr}
    need('v.dep',all(d<=P['DK'] for _,d,j in stub));need('v.place',all(0<=j<2**d for _,d,j in stub))
    need('v.nonce',all(x<2**(b+8) for x,b in zip(cl,P['ZB']['N%d'%ty[3]])))
    need('v.onedep',len({d for _,d,_ in stub})==1)
    need('v.scap',sum(hd['pi'])<=P['SC']);need('v.depth',up<P['HB'])
    for y,z,s in zip(hd['tys'],hd['pi'],slots): need('v.pivoid',y or z==0);need('v.pigrp',not y or y[0][0]!='L' or z==P['W0']);need('v.pidead',not y or y[0][0]=='L' or z>P['W0']);need('v.list',adm(ty,y))
    C=[];nm=[];n0=len(cx['lv'])
    for c,s in enumerate(slots):
        if not hd['tys'][c] and s[0]=='D' and on('v.void'): C.append([]);nm.append(Z);continue
        if s[0]=='D': C.append(None);nm.append(s[1]);continue
        R=walk(s[1],cx,up+1);C.append(R)
        need('v.adm',tuple(r['ty'] for r in R)==hd['tys'][c])
        need('v.pi',hd['pi'][c]==wt(R))
        nm.append(nmf(R) if on('v.nm') else s[2])
    need('v.below',len(cx['lv'])>n0)
    H=dict(hd,nm=tuple(nm));r=dnode(ty,H,stub,cl,(),low=P['NL']);Lv=[x[0] for x in C if x and 'gi' in x[0]];cx['tm']+=P['TM'][10]+P['TM'][11]*len({x['ty'] for x in Lv})+sum(-(-k//P['TM'][12]) for e,k in{sig(x) for x in Lv})
    r['nv']=tuple(s[2] if C[c] is None else nat(H,c,C[c],r['rho']) if on('v.nv') or not C[c] else s[3] for c,s in enumerate(slots))
    need('v.gN',not any(r['g']));need('v.twice',r['q1'] not in cx['nodes']);cx['nodes'].append(r['q1']);return[r]
def xmk(f,A): e=fe(f);return dict(f=f,rt=A[0],R=A[1][:e]+((0,()),)*(e-len(A[1])),zid=A[2] if f['br']==0 else 0)
def apply(S,blk):      # S: t, pool, mints, anchor, has, file, taken, take
    t=S.t;br=branch(t);y=era(t);X_={};new=[];fees=0;dp=0;D=2**P['DI'];mi=blk['mints']
    t0=t-P['MAT'];due=S.mints(t0);must(due is not None,'list gone');need('v.mn',len(mi)<=P['MN']);bu=P['FL']*max(0,len(mi)-1)*on('v.mburn');nil=not blk['fs'] and not mi;need('v.end',nil or t+P['MAT']<2**P['DT']);need('v.eras',nil or era(t+P['MAT'])<P['EP'])
    for i,(ow,v,pa) in enumerate(due): al,j=alm(t0,i);new.append(leaf(cmf(ow,al,j,v),y))
    used=sum(f['n'] for f,_,_ in blk['fs'])+len(due)*on('v.roomm');need('v.room',used<P['RM']);need('v.lists',len(blk['seals'])<=P['LISTS'])
    for k,(f,st,ast) in enumerate(blk['fs']):
        n=f['n'];l=f['l'];c=ng(f);must(n>=2 and len(f['cm'])==n-1 and len(f['parts'])==n and len(f['nf'])==n and len(f['a'])==c and 0<=l<=t and len(ast)==nap(f) and len(st)==(c-1>>sdep(br))+1,'fmt')
        e=fe(f);p=fp(f);must(cites(l,t),'v.life');must(all(len(q)==p+1 for q in f['nf']),'fmt');need('v.K',e<=P['KS'][-1]);need('v.part',all(len(pby(q))<P['PL'] for q in f['parts']));must(all(len(q)==P['RN'] for q in st+ast),'fmt');need('v.n',n<P['NX']);must(0<=f['R']<=c,'fmt');need('v.Rlo',f['R']>=min(c,P['RS']));need('v.Rhi',f['R']<=P['RX'])
        need('v.exp',not f['exp'] or t<=f['exp']);need('v.br',f['br']==br);need('v.fee0',f['fee']>0);need('v.floor',f['fee']>=floor(f) or f['fee']<=0);bu+=floor(f)*on('v.burn');need('v.feehi',f['fee']<MAXV);need('v.vb',abs(f['vbal'])<MAXV)
        m=mf(f);i0,val=f['tp'][:2];need('v.sgfmt',sgfmt(f));need('date',f['tp'][2]!=9);need('tr.val',COIN.get(i0,val)==val);need('tr.pay',val+f['vbal']==f['tp'][3]>=0)      # 'date': transparent inputs are correctly dated; games.py marks a falsely dated coin by 9
        if i0: need('tr.once',not S.taken(i0));need('tr.auth',(i0,m) in TSIG);need('tr.sig',sgs(f)==(tsg(i0,m),));S.take(i0)
        else: need('tr.id0',val==0)
        A=S.anchor(l);must(A,'anchor gone');A=A if on('v.anc') else f.get('A2',A);fl=[]
        for q in f['nf']:
            if SK.get('f') is f: continue
            need('v.nf0',not S.has(e,q[0]))
            if p: need('v.nf1',not S.has(e+1,q[1]))
            w=q[min(y-e,p) if on('v.which') else 0];fl.append(w)
            if on('v.step'): S.file(y,w)
        for w in fl: S.file(y,w)
        for w in(f['cm0'],)+f['cm']: new.append(leaf(w,y))
        ty=lty(br,l) if on('v.ty') else f.get('ty',lty(br,l));x=xmk(f,A)
        for g in range(c): X_[(k,g)]=[dleaf(ty,x,st[g>>sdep(br)],g)]+[dleaf(aty(br),dict(m=m,s=g),a,0) for a in ast[g:g+1]]
        fees+=f['fee'];dp-=f['vbal']+f['fee']
    need('v.gL',all(not any(r['g']) for k,R in X_.items() for r in R if blk['fs'][k[0]][0] is not SK.get('f')))
    if blk.get('join'): J=blk['join'];J['X'].update({(J['ix'][id(blk['fs'][k][0])],g):v for(k,g),v in X_.items()});X_=J['X'] if blk['seals'] else{}
    cx=dict(X=X_,br=br,roots=blk['roots'],used=set(),nodes=[],lv=[],tm=0);T=[walk(oc,cx) for oc in blk['log']];it=[];heads=[];slow=0
    for s in blk['seals']:
        must(all(ref in(range(len(T)) if k=='top' else X_) for k,ref in s['items']),'ptr');new_=SK and blk['seals'].index(s)>=SK['old'];need('v.empty',new_ or s['items'])
        need('v.seal',new_ or sealok(s['o'],[(k,T[ref] if k=='top' else X_[ref][:2 if on('v.pairF') else s.get('one',2)]) for k,ref in s['items']]))
        kk=[tuple(r['ty'] for r in X_[ref]) for k,ref in s['items'] if k=='full'];slow+=sum(kk.count(q)<=2 for q in kk)+sum(k=='top' for k,_ in s['items']);q=P['TM'];Fu=[X_[ref][0] for k,ref in s['items'] if k=='full'];cx['tm']+=q[5]+q[6]*len({z for z in kk if kk.count(z)>2})+sum(q[7]-(-k//q[8]) for e,k in{sig(x) for x in Fu})+sum(-(-y[1]//q[9]) for z,y in{(z,sig(x)) for x,z in zip(Fu,kk) if kk.count(z)>2})+sum(-(-sig(x)[1]//q[4]) for x,z in zip(Fu,kk) if kk.count(z)<=2);need('v.recs',len(s['items'])<=P['SR'])
        it+=s['items']
        heads+=[(r[0],b[0]) for(k,r),b in zip(*ORC[s['o']]) if k!='top' and(k=='full' or on('s.headall'))]
    lv=[ref for ref,_ in cx['lv'] if ref]
    for ref in X_:
        a,b,c=it.count(('full',ref)),it.count(('head',ref)),lv.count(ref)
        need('v.itemg' if ref[1] else 'v.item',a+b>=1);need('v.once',a+b<=1);need('v.hlive',c>=1 or not b or a);need('v.slot1',c<=1);need('v.fdead',not(a and c))
    need('v.top',all(('top',i) in it for i in range(len(T))));need('v.tops',slow<=P['TP']);q=P['TM'];cx['tm']+=(sum(q[0]+q[1]*(len(R)-1) for R in X_.values())+q[2]*(sum(k!='head' for k,_ in it)-slow)+q[3]*slow);need('v.time',cx['tm']<=q[13]);need('v.groups',len(X_)<=P['GR']);need('v.top1',all(it.count(('top',i))<=1 for i in range(len(T))))
    need('v.rootonce',len(set(blk['roots']))==len(blk['roots']));need('v.rootused',len(cx['used'])==len(blk['roots']))
    need('v.mv',all(0<=v<MAXV for _,v,_ in mi));need('v.fees',0<=blk['out'] and blk['out']+sum(v for _,v,_ in mi)<=P['SUB']+fees-bu);need('v.nodes',len(cx['nodes'])<=len(X_)+3)
    dp+=sum(v for _,v,_ in mi)*on('v.mpool')
    need('v.pool',SK or S.pool+dp>=0)
    return dict(lv=new[:D],out=new,cx=cx,heads=heads,dp=dp,fees=fees)
def zl(z,lv,t):
    for i,x in enumerate(lv): z=GG('zleaf',z,t*2**P['DI']+i,x)
    return z
zf=lambda z,F:GG('zset',z,sorted(F))
hdf=lambda A,t:(A[0],nrf(A[1][:min(P['EP'],ix(t,branch(t)))]),A[2] if branch(t)==0 else 0)
class Ch:      # keeps all
    def __init__(s,par=None,blk=None):
        s.par=par;s.blk=blk;s._a=None
        if par is None: s.t=0;s.F={};s.ids=set();s.anc=[s];s.pool=0;s.br=[];s.zl=0;s.o=dict(heads=[],out=[]);return
        s.t=par.t;s.F={k:set(v) for k,v in par.F.items()};s.ids=set(par.ids);s.anc=par.anc;s.pool=par.pool
        o=s.o=apply(s,blk);s.lv=o['lv'];s.pool+=o['dp'];s.T=btree(s.lv);s.br=par.br+[root(s.T)];s.zl=zl(par.zl,s.lv,s.t);s.t+=1;s.anc=par.anc+[s]
        need('v.hdr',blk.get('hdr') in(None,s.hdr()))
    mints=lambda s,t:s.anc[t+1].blk['mints'] if t>=0 else()
    hdr=lambda s:hdf(s.anchor(s.t),s.t)
    def anchor(s,l):
        a=s.anc[l]
        if a._a is None: a.TT=ttree(a.br[:2**P['DT']]);a._a=(root(a.TT),tuple(tops(a.F.get(f,())) for f in range(era(l))),GG('zid',a.zl,functools.reduce(zf,[a.F.get(f,()) for f in range(min(P['EP'],ix(min(l,2**P['DT']),0)))],0)))
        return a._a
    has=lambda s,f,v:v in s.F.get(f,())
    def file(s,f,v): s.F.setdefault(f,set()).add(v)
    taken=lambda s,i:i in s.ids
    def take(s,i): s.ids.add(i)
    def forms(s):
        for b in s.anc[1:]:
            for k,(f,_,_) in enumerate(b.blk['fs']): yield b,k,f
def post(par,blk):
    try: return Ch(par,blk),None
    except Bad as e: return None,str(e)
def keepF(f):
    E=P['E'];t0=P['HN'];f0=era(t0-1)
    if f<f0 or not P['RB']: x=(f+1)*E+P['LAG']+P['LA']-1;return min(x,t0) if P['RB'] else x
    return f0*E+(f+1-f0)*P['RB'][2]+sum(P['RB'][:2])-1
keepA=lambda l:l+P['LA'] if not P['RB'] or l<=P['HN']-P['LA'] else max(l+P['RB'][1],P['HN'])
class Pr:      # pruned: windows of F and anchors, roots, frontier, undo
    def __init__(s): s.t=0;s.hi=0;s.F={};s.ids=set();s.fr=[None]*P['DT'];s.R=();s.A={0:(emp('node',P['DI']+P['DT'],0,0),(),GG('zid',0,0))};s.undo=[];s.ml={};s.pool=s.zl=0;s.zf=(0,)
    anchor=lambda s,l:s.A.get(l)
    mints=lambda s,t:s.ml.get(t) if t>=0 else()
    has=lambda s,f,v:v in s.F.get(f,())
    def file(s,f,v):
        if v not in s.F.setdefault(f,set()): s.F[f].add(v);s.j.append((f,v))
    taken=lambda s,i:i in s.ids
    def take(s,i):
        if i not in s.ids: s.ids.add(i);s.j.append((None,i))
    def back(s,j):
        for f,v in j: (s.ids if f is None else s.F.get(f,set())).discard(v)
    def push(s,blk):
        s.j=[]
        try: o=apply(s,blk);lv=o['lv']
        except Bad: s.back(s.j);return False
        s.undo.append((s.j,list(s.fr),s.R,s.pool,s.zl,s.zf));s.pool+=o['dp'];s.zl=zl(s.zl,lv,s.t);x=root(btree(lv));i=s.t;D=P['DI']
        for k in range(P['DT']):
            if i>>k&1: x=h('node',s.fr[k],x,D+k+1)
            else:
                s.fr[k]=x;x=h('node',x,emp('node',D+k,0,0),D+k+1)
        if i>>P['DT']: x=s.A[i][0];s.fr=list(s.undo[-1][1])
        s.ml[s.t]=blk['mints'];s.t+=1
        while len(s.R)<era(s.t): s.zf+=(zf(s.zf[-1],s.F.get(len(s.R),())),);s.R+=(tops(s.F.get(len(s.R),())),)
        s.A[s.t]=(x,s.R,GG('zid',s.zl,s.zf[min(ix(min(s.t,2**P['DT']),0),len(s.R),P['EP'])]))
        if blk.get('hdr') not in(None,hdf(s.A[s.t],s.t)) and on('v.hdr'): s.pop();return False
        s.hi=max(s.hi,s.t);d=P['DEL']
        for f in[f for f in s.F if s.hi>=keepF(f)+d-(not on('k.F'))]: del s.F[f]
        for l in[l for l in s.A if keepA(l)<=s.hi-d+(not on('k.A'))]: del s.A[l]
        for l in[l for l in s.ml if l+P['MAT']<s.hi-d+(not on('k.M'))]: del s.ml[l]
        s.undo=s.undo[-d-(not on('k.depth')):];return True
    def pop(s): j,s.fr,s.R,s.pool,s.zl,s.zf=s.undo.pop();s.back(j);s.A.pop(s.t,None);s.t-=1
    def can(s,k): return s.t-k>=s.hi-P['DEL']-(not on('k.depth')) and k<=len(s.undo)
