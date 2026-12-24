# Public functions, chain, validator, relation, ideal proof box
from term import C,H,X,num,ver
E,LAG,LIFE,MAXV,J,HB=4,1,3,16,3,7
ix=lambda l:max(l-LAG,0)//E
pb=lambda l:int((l+LIFE-1)//E>ix(l))
branch=lambda t:int(t>=HB)
name=lambda y:H('nm',y)
kd=lambda vk,uw:H('kd',H('vk',vk),uw)      # uw: the upgrade word, reserved for a later change of signature scheme; 0 in honest accounts, free in the relation
ak=lambda bl,k:H('ak',bl,k)
pk=lambda a,nk:H('pk',a,H('nk',nk))
ow=lambda rcm,p:H('ow',rcm,p)
cm=lambda o,a,j,v:H('cm',o,a,C(j),C(v))
kx=lambda nk,rcm,c:X(H('k1',nk,c),H('k2',rcm,c))
ynf=lambda k,c,f:H('nf',k,c,C(f))
ydm=lambda s,f:H('dm',s,C(f))
def Bof(th,o0,w,cap,lm,idn,cs):
    D=H('fe',H('fe',o0,C(w),C(cap),C(lm)),C(idn))
    for i,c in enumerate(cs): D=H('D',D,c,C(i+1))
    return H('B',th,D,C(len(cs)))
def txid(f): return H('tx',C(f['br']),C(f['n']),C(('z',f['vbal'])),C(f['exp']),C(f['tp']),*f['cm'],*[t for e in f['ent'] for t in e],f['pe'],f['a'])
eta=lambda f:H('en',f['ent'][0][1])
wrap=lambda k,kxx,bl,nu,i:X(k,H('w1',kxx,nu,C(i)),H('w2',bl,nu,C(i)))
ekok=lambda ek:ek[1] in(0,1)      # public parse test; ek=(core,bit), Enc ignores the bit
class Ch:
    def __init__(s,par=None,forms=()):
        s.par=par;s.forms=list(forms)
        if par is None: s.t=0;s.lv=[];s.F={};s.ids=set();s.ms=set();s.anc=[s]
        else: s.t=par.t+1;s.lv=list(par.lv);s.F={k:set(v) for k,v in par.F.items()};s.ids=set(par.ids);s.ms=set(par.ms);s.anc=par.anc+[s]
        s._r=None
    def roots(s,l):
        a=s.anc[l]
        if a._r is None: a._r=(H('rt',*[H('lf',c,C(b)) for c,b in a.lv]),)+tuple(H('file',*sorted(a.F.get(f,()))) for f in range(ix(l)))
        return a._r
    def allforms(s):
        i=0
        for b in s.anc[1:]:
            for f in b.forms: yield b.t-1,i,f;i+=f['n']     # leaves: cm'_1.., then cm'_0
def stm(ch,f): return (txid(f),f['l'],f['fee'],f['cm0'],tuple(f['nf0']),tuple(f['nf1']),ch.roots(f['l']))
def rel(ch,f,w):
    l=f['l'];e=ix(l);p=pb(l);A=ch.anc[l];n=f['n'];k=kd(w['vk'],w['uw']);cs=[];tot=0
    if len(w['in'])!=n or len(w['ow'])!=n or len(w['vo'])!=n-1: return False
    for i,x in enumerate(w['in']):
        if x['re']:
            if not 0<=x['v']<MAXV: return False
            c=cm(ow(x['rcm'],pk(ak(x['bl'],k),x['nk'])),x['a'],x['j'],x['v'])
            if (c,x['b']) not in A.lv: return False
            q=kx(x['nk'],x['rcm'],c);y=lambda g:ynf(q,c,g)
            if any(name(y(g)) in A.F.get(g,()) for g in range(x['b'],e)): return False
            tot+=x['v']
        else: c=C(0);y=lambda g:ydm(x['s'],g)
        cs.append(c)
        if f['nf0'][i]!=name(y(e)) or (p and f['nf1'][i]!=name(y(e+1))): return False
    if not(f['fee']<=w['cap']<=w['w']<MAXV and l<=w['lm']): return False
    if any(not 0<=v<MAXV for v in w['vo']) or tot!=sum(w['vo'])+w['w']+f['vbal']: return False
    if f['a']!=name(Bof(w['th'],w['ow'][0],w['w'],w['cap'],w['lm'],f['tp'][0],cs)): return False
    if f['cm0']!=cm(w['ow'][0],f['a'],0,w['w']-f['fee']): return False
    if any(f['cm'][j-1]!=cm(w['ow'][j],f['a'],j,w['vo'][j-1]) for j in range(1,n)): return False
    return ver(w['vk'],txid(f),w['sig'])
UNS=set()
class Box:      # ideal proofs: a released statement, or a witness
    def __init__(s): s.rel=set()
    def ok(s,ch,f,ev): return True if UNS else stm(ch,f) in s.rel if ev is None else rel(ch,f,ev)
def post(par,forms,evs,box):
    if len(evs)!=len(forms): return None
    c=Ch(par,forms);t=par.t
    for f,ev in zip(forms,evs):
        l=f['l'];n=f['n']
        if not(0<=l<=t<l+LIFE and n in(2,4) and f['br']==branch(t) and(f['exp']==0 or t<=f['exp']) and 0<f['fee']<MAXV): return None
        e=ix(l);p=pb(l)
        if len(f['nf0'])!=n or len(f['nf1'])!=n*p or len(f['cm'])!=n-1 or len(f['ent'])!=n-1: return None
        i0=f['tp'][0]
        if f['vbal']<0 and not i0: return None
        if i0:
            if i0 in c.ids: return None
            c.ids.add(i0)
        if not box.ok(par,f,ev): return None
        for i in range(n):
            if f['nf0'][i] in c.F.get(e,()) or(p and f['nf1'][i] in c.F.get(e+1,())): return None
            c.F.setdefault(t//E,set()).add(f['nf0'][i] if t//E==e else f['nf1'][i])
        c.lv+=[(x,t//E) for x in f['cm']+[f['cm0']]];c.ms.add(txid(f))
    return c
def firsts(ch,l,dum,S,real):   # first coins whose names are unfiled and distinct
    e=ix(l);p=pb(l);seen=set(real);out={}
    for i in dum:
        t=0
        while True:
            s=S(i,t);ns=[name(ydm(s,e+d)) for d in range(p+1)]
            if all(x not in ch.F.get(e+d,()) and x not in seen for d,x in enumerate(ns)): break
            t+=1
        seen|=set(ns);out[i]=s
    return out
def valid(I,vs):   # intent test on numbers; vs = input values
    n=I['n']
    return n in(2,4) and len(vs)<=n and len(I['out'])<n and 0<=I['cap']<=I['w']<MAXV and all(0<=o[1]<MAXV for o in I['out']) and sum(vs)==sum(o[1] for o in I['out'])+I['w']+I['vbal'] and(I['vbal']>=0 or I['tp'][0]!=0)
