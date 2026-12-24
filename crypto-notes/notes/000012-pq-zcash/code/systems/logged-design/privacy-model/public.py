# Public side, symbolic: keys, notes, parts, the relation, the validator, releases and merge carriers.
# STAGES=merged: every block is in stage 2; STAGES=switch: stage 1 below height HB, stage 2 from it.
# PM names mutants of these rules; UNS makes proofs unsound and names halting tests to leave out.
import os
from terms import *
PM=set();UNS=set();STAGES=os.environ.get('STAGES','merged')
E,LAG,LIFE,MAXV,J,HB,MAT,RST=4,1,3,16,4,7,2,2
ln=lambda par:C(('len',par//2))      # par names a wallet text; pars 0, 1 share a length
KI=(0,1,0,0)
O=lambda:C(0)
ix=lambda l:max(l-LAG,0)//E
pb=lambda l:int((l+LIFE-1)//E>ix(l))
branch=lambda t:int(t>=HB)
direct=lambda br:STAGES=='switch' and br==0
ng=lambda n:(n+1)//2
floor=lambda n,p,R:1+(n*(1+p)+R)//8
idw=lambda tp:tp[0] and tp
BD=[1]      # the build named in the move: under PM 'short', build 0 lists par 0, 1 only
lst=lambda par,b=None:par<2 or(BD[0] if b is None else b)>0 or 'short' not in PM
name=lambda y:H('nm',y)
kdl=lambda Y,uw:H('kd',H('vk',Y),uw)      # uw: the upgrade word, 0 for honest keys
def tree(lv): lv=list(lv);lv+=[H('pp',C(i)) for i in range(len(lv),4)];m=[H('pn',lv[0],lv[1]),H('pn',lv[2],lv[3])];return H('pn',*m),[(lv[i^1],m[1-i//2]) for i in range(4)]
def climb(x,pi,sb):
    for k,s in enumerate(sb): x=H('pn',s,x) if pi>>k&1 else H('pn',x,s)
    return x
po=lambda rt,hv,t:H('po',rt,hv,C(t))
ak=lambda bl,k:H('ak',bl,k)
pk=lambda a,nk:H('pk',a,H('nk',nk))
ow=lambda r,p:H('ow',r,p)
cm=lambda o,a,j,v:H('cm',o,a,C(j),C(v))
kx=lambda nk,r,c:X(H('k1',nk,c),H('k2',r if 'kx.nor' not in PM else O(),c))
ynf=lambda k,c,f:H('nf',k,c,C(f))
ydm=lambda s,f:H('dm',s,C(f))
alg=lambda As,g:H('al',H('bn',*As),C(g*('noalg' not in PM)))
alm=lambda t,i:H('mint',C((t*('mintnot' not in PM),i//2)))
pcf=pin
am=lambda m,g:H('ms',m if 'am.nom' not in PM else O(),C(g))
mka=lambda z,k,m,g,tp:apv(z,k,am(m,g),tp)
def Bs(w,n,vbal,idn,cs):      # w: th, ow, w, cap, lm, vo, vi, kd, t, seat
    V=[w['w']]+w['vo']+[0];vi=w['vi']+[0];cs=cs+[O()];sm=-vbal;acc=();B=[]
    for g in range(ng(n)):
        sm+=sum(vi[2*g:2*g+2])-sum(V[2*g:2*g+2]);s=w['seat'][g];acc+=(s['pi'],)*s['on']
        B.append(H('B',w['th'][g],C((sm,tuple(sorted(acc)),max(0,w['t']-len(acc)),n,g)),H('D',w['ow'][0] if not g else O(),C((V[2*g],w['cap']*(not g),w['lm'],idn)),cs[2*g],cs[2*g+1],w['kd'])))
    return B
# string = (pk, ek, b, lb, sa, par); ek and b are the bytes of the KEM key. To be conservative, the model lets keys that differ in b alone share dk; honest b is 0, devices refuse b > 1
# part = (x1, x2, ct, h1, h2, length word)
he=lambda s:H('he',s[1],C(s[2])) if 'nohe' not in PM else O()
fp=lambda s:H('fp',s[4],s[0],s[1],C((s[2],s[5])),s[3])
hd=lambda K1,e,a,j,n,par:H('hd%d'%n,K1,e,C(par),a if 'hd.noa' not in PM else O(),C(j*('hd.noj' not in PM)))
def key(s,ct,K1): return H('ss',K1,H('dg',s[4],ct,he(s),s[0],s[3]),C(s[5]))      # addresses share KEM keys; the digest binds the key to one address string
pad=lambda K,a,j,n:H('pd%d'%n,K,a if 'pad.noa' not in PM else O(),C(j*('pad.noj' not in PM)))
lam=lambda p:H('fm',*p)
rc=lambda K,a,j,p:H('ch',K,a if 'rc.noa' not in PM else O(),lam(p) if 'nolam' not in PM else O(),C(j*('rc.noj' not in PM)))
def part(s,co,a,j,v,tx,ck=None,bad=None): ct,K1=ck or encaps(s[1],co);K=key(s,ct,K1);p=(X(C(v),pad(K,a,j,1)),X(tx,pad(K,a,j,2)),ct,X(s[3],hd(K1,he(s),a,j,1,s[5])),hd(K1,he(s),a,j,2,s[5]),ln(s[5]));p=p if not bad else p[:bad[0]]+(bad[1],)+p[bad[0]+1:];return p,rc(K,a,j,p)
def trial(s,dk,p,a,j,c):
    K1=decaps(dk,p[2])
    if p[5]!=ln(s[5]) and 'nolen' not in PM or p[4]!=hd(K1,he(s),a,j,2,s[5]) and 'nozero' not in PM or p[3]!=X(s[3],hd(K1,he(s),a,j,1,s[5])) and 'nolb' not in PM: return
    K=key(s,p[2],K1);v=num(X(p[0],pad(K,a,j,1)));r=rc(K,a,j,p)
    if v is not None and 0<=v<MAXV and cm(ow(r,s[0]),a,j%2,v)==c: return v,r,X(p[1],pad(K,a,j,2))
def txid(f): return H('tx',C((f['br'],f['n'],f['R'],f['vbal'],f['exp'],f['tp'])),*f['as'],*f['cm'],lam(f['p0']),*[lam(p) for p in f['pa']])
class Ch:
    def __init__(s,par=None,forms=(),mints=()):
        s.par=par;s.forms=list(forms);s.mints=list(mints);s._r=None
        if par is None: s.t=0;s.lv=[];s.F={};s.ids=set();s.anc=[s]
        else: s.t=par.t+1;s.lv=list(par.lv);s.F={k:set(v) for k,v in par.F.items()};s.ids=set(par.ids);s.anc=par.anc+[s]
    def roots(s,l):
        a=s.anc[l]
        if a._r is None: a._r=(H('rt',*[H('lf',x[0],C(x[1])) for x in a.lv]),)+tuple(H('file',*sorted(a.F.get(f,()))) for f in range(ix(l)))
        return a._r
    def born(s,c,l): return next((x[1]//E for x in s.anc[l].lv if x[0]==c),None)
stm=lambda f,ro:(txid(f),f['l'],f['fee'],f['cm0'],tuple(f['nf0']),tuple(f['nf1']),ro)
def incm(x,k): return cm(ow(x['rcm'],pk(ak(x['bl'],k),x['nk'])),x['a'],x['j'],x['v'])
def rel(ch,f,w):
    l=f['l'];e=ix(l);p=pb(l);A=ch.anc[l];n=f['n'];cs=[]
    if len(w['in'])!=n or len(w['seat'])!=ng(n) or len(w['th'])!=ng(n) or len(w['ow'])!=n or len(w['vo'])!=n-1: return False
    for i,x in enumerate(w['in']):
        if x['re']:
            c=incm(x,w['kd']);b=ch.born(c,l);q=kx(x['nk'],x['rcm'],c);y=lambda g:ynf(q,c,g)
            if b is None or any(name(y(g)) in A.F.get(g,()) for g in range(b,e)): return False
        else: c=O();y=lambda g:ydm(x['s'],g)
        cs.append(c)
        if f['nf0'][i]!=name(y(e)) or p and f['nf1'][i]!=name(y(e+1)): return False
    vi=[x.get('v',0) for x in w['in']];on=[(g,s) for g,s in enumerate(w['seat']) if s['on']]
    if not(f['fee']<=w['cap']<=w['w']<MAXV and l<=w['lm'] and all(0<=v<MAXV for v in w['vo']) and sum(vi)==sum(w['vo'])+w['w']+f['vbal']): return False
    if w['kd']!=po(w['rt'],w['hv'],w['t']) or not 1<=w['t']<=len(on)==len({s['pi'] for g,s in on}) or any(g>=f['R'] or s['pi'] not in range(4) or len(s['sib'])!=2 or climb(kdl(s['vk'],s['uw']),s['pi'],s['sib'])!=w['rt'] for g,s in on): return False
    if f['as']!=[name(b) for b in Bs(dict(w,vi=vi),n,f['vbal'],idw(f['tp']),cs)]: return False
    return [f['cm0']]+f['cm']==[cm(w['ow'][q],alg(f['as'],q//2),q%2,v) for q,v in enumerate([w['w']-f['fee']]+w['vo'])]
def form_ok(c,f):      # tests of form at a tip, one form alone
    t=c.t;l=f['l'];n=f['n'];p=pb(l)
    return 0<=l<=t<l+LIFE and 2<=n<8 and f['br']==branch(t) and(not f['exp'] or t<=f['exp']) and floor(n,p,f['R'])<=f['fee']<MAXV and min(ng(n),RST)<=f['R']<=ng(n) and len(f['nf0'])==n and len(f['nf1'])==n*p and(f['vbal']>=0 or f['tp'][0]>0)
def post(par,it,mints,box):      # it: (form, witness or None, approvals)
    c=Ch(par,[x[0] for x in it],mints);t=par.t
    if t>=MAT: c.lv+=[(cm(o,alm(t-MAT,i),i%2,v),t,(o,r,v,alm(t-MAT,i),i%2),None) for i,(o,r,v) in enumerate(par.anc[t-MAT+1].mints)]
    for f,w,ap in it:
        if not form_ok(par,f) or not len(f['cm'])==len(f['pa'])==f['n']-1 or len(f['as'])!=ng(f['n']) or f['tp'][0] in c.ids: return
        if f['tp'][0]: c.ids.add(f['tp'][0])
        e=ix(f['l']);pc=UNS or box.get(stm(f,par.roots(f['l']))) if w is None else UNS or rel(par,f,w) and[pcf(s['k'],s['vk']) for s in w['seat']]
        if not UNS and not(pc and len(ap)==f['R'] and all(aver(pc[g],am(txid(f),g),a) for g,a in enumerate(ap))): return
        for i,x in enumerate(f['nf0']):
            if x in c.F.get(e,()) or f['nf1'] and f['nf1'][i] in c.F.get(e+1,()): return
            c.F.setdefault(t//E,set()).add(x if t//E==e else f['nf1'][i])
        c.lv+=[(x,t,f,q) for q,x in enumerate([f['cm0']]+f['cm'])]
    return c
def valid(I,vs,t,R):
    n=I['n'];return 2<=n<8 and len(vs)<=n and len(I['out'])<n and floor(n,1,R)<=I['cap']<=I['w']<MAXV and sum(vs)==sum(o[1] for o in I['out'])+I['w']+I['vbal'] and(I['vbal']>=0 or I['tp'][0]>0) and ng(n)>=t and(t==1 or vs and not I['tp'][0]) and(vs or not I['lent'])
def wire(f,ro,Y,B,pc,ap,co,enc):      # the bytes of a release; co(name, g) gives coins
    n=f['n'];e=ix(f['l']);p=pb(f['l']);Y=Y+[[ydm(O(),e+d) for d in range(p+1)]];nx=H('nx',*[x if i in(0,3) else C(x) for i,x in enumerate(stm(f,0)[:4])],*f['nf0'],*f['nf1'],*ro);c1=[];c2=[]
    for g in range(ng(n)): c1.append(H('d1',co('key',g),nx,*Y[2*g],*Y[2*g+1],B[g],B[g-1],*(enc[g] if enc else()),H('cr',pc[g],co('tops',g))));c2.append(H('d2',c1[-1],co('msg',g)))
    return dict(f=f,y=Y[:n],B=B,pc=pc,ap=ap,ce=enc or[],pf=[co(x,g) for x in('key','tops','msg') for g in range(ng(n))],d=[H('oct',*c[u:u+2]) for c in(c1,c2) for u in range(0,ng(n),2)])
def enc_witness(w,g,ke,nu):      # condition 6: the witness under the prover's own key ke
    s=w['seat'][g];sw=[w['th'][g],w['th'][g-1],s['vk'],s['uw'],s['k'],w['hv'],C(s['on'])]+(w['ow']+[O()])[2*g:2*g+2]
    for x in(w['in']+[{}])[2*g:2*g+2]: sw+=[x.get(k,O()) for k in('bl','nk','rcm','a','s')]+[C(x.get('v',0))]
    return [nu,H('tg',ke,nu)]+[X(y,H('kp',ke,nu,C(i))) for i,y in enumerate(sw)]
class Car:      # carriers. Handles: ('L'|'T', n, g) a content; ('N', batch, place, cut slots)
    def kids(s,x): return s.bt[x[1]][x[2]]
    def lives(s,x): return [x] if x[0]!='N' else[y for i,k in enumerate(s.kids(x)) if i not in x[3] for y in s.lives(k)]
    wt=lambda s,x:8 if x[0]!='N' else 1+sum(map(s.wt,s.kids(x)))
    def Merge(s,n,lists,tip):
        c=s.ch[tip]
        for L in lists:
            lv=[y for k in L for y in s.lives(k)];fs=[s.pubs(y) for y in{s.idf(y):y for y in lv}.values()];lv=[(s.idf(y),y[2]) for y in lv];ns=[y for f,ro in fs for y in f['nf0']+f['nf1']+[f['tp'][0]]*(f['tp'][0]>0)]
            if len(set(lv))<len(lv) or len(set(ns))<len(ns) or sum(map(s.wt,L))>70: return False
            if not all(form_ok(c,f) and f['tp'][0] not in c.ids and ro==c.roots(f['l']) and not any(y in c.F.get(ix(f['l'])+d,()) for d in(0,1) for y in f['nf%d'%d]) for f,ro in fs): return False
        s.bt[n]=lists;return True
    def rec(s,x,dp):
        if x[0]!='N': o=s.leaf(x,dp);return H('lab',C(x[2]),*o['d'],*o['ap'][x[2]:x[2]+1],H('om',*o['pf']))
        return H('lab',s.tau(x,dp),s.kr.get(x[1]) or H('root',*[s.tau(('N',x[1],i,x[3] if i==x[2] else()),dp+'b'*(i!=x[2])) for i in range(len(s.bt[x[1]]))]),C(x[2]))
    def tau(s,x,dp): return H('tau',*[s.rec(k,dp+('c' if i in x[3] else'l')) for i,k in enumerate(s.kids(x))])
    def sig(s,x): return (s.idf(x),x[2]) if x[0]!='N' else(x[2],s.kr.get(x[1]),tuple(tuple(map(s.sig,L)) for i,L in enumerate(s.bt[x[1]]) if i==x[2] or x[1] not in s.kr and not s.nob))
    nob=0
    def Keep(s,x,z): s.kr[x[1]]=z;return dict(tg=s.tau(x,'k'))
    def Publish(s,x):
        o=dict(rel=[s.leaf(y,'') for y in sorted({y[:2] for y in s.lives(x)})])
        if x[0]=='N': o['tg']=[s.rec(x,'')]+[s.rec(k,'c' if i in x[3] else'l') for i,k in enumerate(s.kids(x))]+[s.tau(('N',x[1],i,()),'b') for i in range(len(s.bt[x[1]])) if x[1] not in s.kr and i!=x[2]]
        return o
