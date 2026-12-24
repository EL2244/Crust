#!/usr/bin/env python3
"""parabola.py BLOCKS P ENTRY CURVE SECONDS [OPTIONS]: as chords.py with a longer list, in which a window may end by
2 R + T in one step. BLOCKS: tK (K doublings in all, the last one inside that step) or aK (K doublings and a chord),
several separated by commas. ENTRY: mixed (affine) | full (own denominator). CURVE: true (a = -3) | geu (a = -3 c^2) |
gen, none (any a). OPTIONS: feas (any solution), w=threads, sl=slots a round, sq (squarings for multiplications), wd (more ways
to bring in the entry's denominator). Times lie in -P .. 2P. Needs ortools."""
import sys,itertools,time
from ortools.sat.python import cp_model
blocks=[(b[0],int(b[1:])) for b in sys.argv[1].split(',')];P=int(sys.argv[2]);entry=sys.argv[3];frame=sys.argv[4];TL=float(sys.argv[5]);opts=set(sys.argv[6:])
def ov(k,d):
    for o in opts:
        if o.startswith(k+'='): return int(o[len(k)+1:])
    return d
GE=frame in('gen','geu');TR=frame in('true','geu');W_=frame=='gen'
SL=ov('sl',4);MP=ov('MP',288);SP=ov('SP',202);NW=ov('w',4)
full=entry=='full'
prod={};lin={}
def p(n,*alts):
    q=prod.setdefault(n,[])
    for a in alts:
        if a not in q: q.append(a)
def l(n,*alts): lin.setdefault(n,[]).extend([list(a) for a in alts])
# dims
B=len(blocks);Ks=[m-1 if t=='t' else m for t,m in blocks]
dims=[];pos={}
def add(nm_): pos[nm_]=len(dims)+3;dims.append(nm_)
for b in range(B):
    for i in range(Ks[b]): add('n%d_%d'%(b,i))
    if full: add('d%d'%b)
    add('e%d'%b)
ND=len(dims)
def mk(c=0,ent=0,z=0,**kw):
    v=[c,ent,z]+[0]*ND
    for k,x in kw.items(): v[pos[k]]=x
    return tuple(v)
atoms={mk(z=1):'Z0'}
if GE: atoms[mk(c=1)]='c'
for b in range(B):
    for i in range(Ks[b]):
        for e,nm_ in ((1,'N'),(2,'g'),(4,'gg')): atoms[mk(**{'n%d_%d'%(b,i):e})]='%s%d_%d'%(nm_,b,i)
    hn='E' if blocks[b][0]=='t' else 'H'
    for e in (1,2,3): atoms[mk(**{'e%d'%b:e})]='%s%d^%d'%(hn,b,e)
    if full:
        for e in (1,2,3): atoms[mk(**{'d%d'%b:e})]='d%d^%d'%(b,e)
    atoms[mk(ent=2*b+1)]='xT%d'%b;atoms[mk(ent=2*b+2)]='nT%d'%b
mons=set(atoms)
# position before block b's entry is added: dims up to before d_b/e_b
def upto(b): return [dims.index('e%d'%b) - (1 if full else 0)][0]   # number of dims before d_b
wide='wide' in opts
for z in (1,2,3):
    for t in itertools.product(range(z+1),repeat=ND):
        if not all(t[i]>=t[i+1] for i in range(ND-1)): continue
        if sum(1 for x in t if 0<x<z)>(2 if wide else 1): continue
        mons.add((0,0,z)+t)
        if GE and z==2: mons.add((1,0,z)+t)
        for b in range(B):
            u=upto(b)+(0 if full or blocks[b][0]!='t' else 1)
            if all(x==0 for x in t[u:]):
                mons.add((0,2*b+2,z)+t)
                if z<=2: mons.add((0,2*b+1,z)+t)
if full and 'wd' in opts:
    for z in (1,2,3):
        base_=[x for x in mons if x[0]==0 and x[1]==0 and x[2]==z]
        for x in base_:
            for b in range(B):
                if x[pos['d%d'%b]]==0 and x[pos['e%d'%b]]==0:
                    y=list(x);y[pos['d%d'%b]]=z;mons.add(tuple(y))
# partial pure windows
for i0 in range(ND):
    for ln in (1,2,3):
        if i0+ln>ND: continue
        for t in itertools.product((1,2,3),repeat=ln):
            if len(set(t))>1 and sum(t)>5: continue
            if sum(t)>6: continue
            v=[0]*ND;v[i0:i0+ln]=t;mons.add((0,0,0)+tuple(v))
            for b in range(B):
                if i0+ln<=upto(b):
                    if sum(t)<=3: mons.add((0,2*b+2,0)+tuple(v))
                    if sum(t)<=2: mons.add((0,2*b+1,0)+tuple(v))
mons={x for x in mons if any(x[2:]) or x in atoms}
if GE: mons.add(mk(c=1,z=1));mons.add(mk(c=1,z=2))
states={}
def nm(x): return atoms.get(x) or 'm'+'.'.join(map(str,x))
for k in (1,2,3):
    a=mk(z=k);b_=(0,0,k)+tuple([k]*ND);mons.add(a);mons.add(b_);states[nm(a)]=nm(b_)
if GE: a=mk(c=1,z=2);b_=(1,0,2)+tuple([2]*ND);mons.add(a);mons.add(b_);states[nm(a)]=nm(b_)
ml=sorted(mons)
for x in ml:
    if x in atoms and (x[1] or x[0] or sum(x[2:])==1 or (full and sum(x[2:])==x[2:][max(range(len(x)-2),key=lambda i:x[2+i])] and dims and (lambda i: i>=1 and dims[i-1][0]=='d')(max(range(len(x)-2),key=lambda i:x[2+i])))): 
        continue
    al=[]
    for u in ml:
        if x[1]==0 and u[1]: continue
        if x[1] and u[1] not in(0,x[1]): continue
        w=[a-b for a,b in zip(x,u)]
        if any(v<0 for i,v in enumerate(w) if i!=1): continue
        w[1]=0 if u[1]==x[1] else x[1];w=tuple(w)
        if w not in mons or u==x or w==x: continue
        if not any(w) or not any(u): continue
        if nm(u)<=nm(w): al.append((nm(u),nm(w)))
    if al: p(nm(x),*al)
def prefix(b,i,k,c=0,d=False,e=0):
    # z^k times all dims before block b's doubling i to the k; d: the block's d too
    v=[c,0,k]+[0]*ND
    for bb in range(b):
        for q,dn in enumerate(dims):
            if int(dn[1:].split('_')[0])==bb: v[3+q]=k
    for j in range(i): v[pos['n%d_%d'%(b,j)]]=k
    if d and full: v[pos['d%d'%b]]=k
    if e: v[pos['e%d'%b]]=k
    return tuple(v)
def dbl(b,i):
    s='%d_%d'%(b,i);j='%d_%d'%(b,i+1)
    N,L,X,g='N'+s,'L'+s,'X'+s,'g'+s
    p(g,(N,N));p('A'+s,(L,L));p('q'+s,(L,X));p('b'+s,(g,X));p('gg'+s,(g,g));p('D2_'+s,('D'+s,'D'+s))
    l('D'+s,['A'+s,'b'+s]);l('X'+j,['A'+s,'b'+s]);p('LD'+s,(L,'D'+s));p('LA'+s,(L,'A'+s));p('gqp'+s,(g,'q'+s),('b'+s,L))
    l('gq'+s,[g,'q'+s]);p('hh'+s,(g,'gq'+s));l('Pp'+s,[L,'D'+s,g]);l('Pm'+s,[L,'D'+s,g]);p('P'+s,('Pp'+s,'Pm'+s))
    l('LDl'+s,['LD'+s],['LA'+s,'gqp'+s],['N'+j,'gg'+s]);l('N'+j,['gg'+s,'LDl'+s],['hh'+s,'LA'+s],['A'+s,'D2_'+s,'P'+s])
    l('n9a'+s,['D'+s,'N'+j,L]);l('n9b'+s,['D'+s,'N'+j]);p('n9_'+s,('n9a'+s,'n9b'+s));p('g'+j,('N'+j,'N'+j))
    p('LN'+s,(L,'N'+j));l('DA'+s,['A'+s,'D'+s]);p('T1_'+s,('D'+s,'DA'+s));p('LG'+s,(L,'gg'+s))
    l('L'+j,['D2_'+s,'LN'+s],['T1_'+s,'LG'+s],['n9_'+s,'LDl'+s,'g'+j])
    l('ye'+s,['N'+j,L]);l('yp'+s,['D'+s,'ye'+s]);l('ym'+s,['D'+s,'ye'+s]);p('yy'+s,('yp'+s,'ym'+s));l('L'+j,['yy'+s,'g'+j,'A'+s])
    zz=prefix(b,i+1,2);cz=zz if frame=='true' else prefix(b,i+1,2,c=1)
    if TR and zz in mons and cz in mons: l('XC-'+j,['X'+j,nm(cz)]);l('XC+'+j,['X'+j,nm(cz)]);p('XC'+j,('XC-'+j,'XC+'+j));l('L'+j,['XC'+j])
    if W_ and zz in mons and cz in mons: p('XX'+j,('X'+j,'X'+j));p('W'+j,(nm(zz),nm(cz)));l('L'+j,['XX'+j,'W'+j])
def endb(b):
    t,m_=blocks[b];K=Ks[b];s='%d_%d'%(b,K);o='%d_0'%(b+1);B_='%d'%b
    N,X,L='N'+s,'X'+s,'L'+s;hasL=b>0 or K>0
    p('g'+s,(N,N))
    U=list(prefix(b,K,2));U[1]=2*b+1;S=list(prefix(b,K,3));S[1]=2*b+2;U=tuple(U);S=tuple(S)
    assert U in mons and S in mons
    l('U'+B_,[nm(U)]);l('S'+B_,[nm(S)])
    Xf,Nf='Xf'+B_,'Nf'+B_
    if full:
        d1,d2,d3=['d%d^%d'%(b,e) for e in (1,2,3)]
        p('Xfp'+B_,(X,d2));p('Nfp'+B_,(N,d3));l(Xf,['Xfp'+B_]);l(Nf,['Nfp'+B_])
        if K>0:
            k1='%d_%d'%(b,K-1);LL,g,XX='L'+k1,'g'+k1,'X'+k1
            p('Ld'+k1,(LL,d1));p('Ldd'+k1,(LL,d2),('Ld'+k1,d1));p('Xdd'+k1,(XX,d2));p('gd3'+k1,(g,d3));p('Lddd'+k1,(LL,d3),('Ldd'+k1,d1))
            p('Add'+B_,('A'+k1,d2),(LL,'Ldd'+k1),('Ld'+k1,'Ld'+k1));p('bdd'+B_,('b'+k1,d2),(g,'Xdd'+k1));l(Xf,['Add'+B_,'bdd'+B_])
            l('Dfl'+B_,['Add'+B_,'bdd'+B_],['Dfp'+B_]);p('Dfp'+B_,('D'+k1,d2))
            # h, r direct: h = g (x zz_ + 2 X dd) - A dd ; r = g (n zt_ - g ddd) - 2 L D ddd
            GU=list(U);GU[pos['n'+k1]]=0;GS=list(S);GS[pos['n'+k1]]=1;GU=tuple(GU);GS=tuple(GS)
            if GU in mons: l('UX'+B_,[nm(GU),'Xdd'+k1]);p('w'+B_,(g,'UX'+B_));l('h'+B_,['w'+B_,'Add'+B_])
            if GS in mons:
                l('sg'+B_,[nm(GS),'gd3'+k1]);p('M1'+B_,(g,'sg'+B_));l('r'+B_,['M1'+B_,'LD3'+B_])
                p('gqd'+B_,('gq'+k1,d3));l('sgq'+B_,[nm(GS),'gqd'+B_]);p('M1f'+B_,(g,'sgq'+B_));p('LAd'+B_,('Add'+B_,'Ld'+k1),('LA'+k1,d3));l('r'+B_,['M1f'+B_,'LAd'+B_])
                p('hhd'+B_,(g,'gqd'+B_),('hh'+k1,d3));l(Nf,['hhd'+B_,'LAd'+B_])
            p('LD3'+B_,('LDl'+k1,d3),('Ld'+k1,'Dfl'+B_),('Lddd'+k1,'D'+k1));p('gg3'+B_,('gg'+k1,d3),(g,'gd3'+k1));l(Nf,['LD3'+B_,'gg3'+B_])
    else: l(Xf,[X]);l(Nf,[N])
    h,r='h'+B_,'r'+B_
    if K>0 and not full:
        k1='%d_%d'%(b,K-1)
        GU=list(U);GU[pos['n'+k1]]=0;GS=list(S);GS[pos['n'+k1]]=1;GU=tuple(GU);GS=tuple(GS)
        if GU in mons: l('UX'+B_,[nm(GU),'X'+k1]);p('w'+B_,('g'+k1,'UX'+B_));l(h,['w'+B_,'A'+k1])
        if GS in mons: l('sg'+B_,[nm(GS),'g'+k1]);p('M1'+B_,('g'+k1,'sg'+B_));l(r,['M1'+B_,'LDl'+k1]);l('sgq'+B_,[nm(GS),'g'+k1,'q'+k1]);p('M1f'+B_,('g'+k1,'sgq'+B_));l(r,['M1f'+B_,'LA'+k1])
    # after a tri block: h, r directly from E2: U' = x zz E^2 : h' = E2 (x zz - U_old) - 4 e k  etc.
    if b>0 and K==0 and not full and blocks[b-1][0]=='t':
        q=b-1;Q='%d'%q
        G=list(U);G[pos['e%d'%q]]=0;G=tuple(G)
        if G in mons: l('UXt'+B_,[nm(G),'Ul'+Q]);p('wt'+B_,('E%d^2'%q,'UXt'+B_));l(h,['wt'+B_,'ek'+Q]);l('UXt2'+B_,[nm(G),'Xf'+Q]);p('wt2'+B_,('E%d^2'%q,'UXt2'+B_));l(h,['wt2'+B_,'hl2'+Q])
        G=list(S);G[pos['e%d'%q]]=0;G=tuple(G)
        if G in mons:
            l('SXt'+B_,[nm(G),'Sl'+Q]);p('SXtE'+B_,('SXt'+B_,'E%d^1'%q));p('st'+B_,('E%d^3'%q,'SXt'+B_),('SXtE'+B_,'E%d^2'%q));l(r,['st'+B_,'kl'+Q])
            l('SXt2'+B_,[nm(G),'Nf'+Q]);p('SXt2E'+B_,('SXt2'+B_,'E%d^1'%q));p('st2'+B_,('E%d^3'%q,'SXt2'+B_),('SXt2E'+B_,'E%d^2'%q));l(r,['st2'+B_,'nl'+Q])
    if b>0 and K==0 and full and blocks[b-1][0]=='t':
        q=b-1;Q='%d'%q
        G=list(U);G[pos['e%d'%q]]=0;G=tuple(G)
        if G in mons:
            p('Udn'+Q,('Ul'+Q,d2));p('Xdn'+Q,('Xf'+Q,d2));p('edn'+Q,('e'+Q,d2));p('hdn'+Q,('h'+Q,d2));p('l2d2'+Q,('l2'+Q,d2));p('ekdn'+Q,('edn'+Q,'k'+Q),('ek'+Q,d2));p('hl2dn'+Q,('hdn'+Q,'l2'+Q),('h'+Q,'l2d2'+Q),('hl2'+Q,d2))
            l('UXt'+B_,[nm(G),'Udn'+Q]);p('wt'+B_,('E%d^2'%q,'UXt'+B_));l(h,['wt'+B_,'ekdn'+Q]);l('UXt2'+B_,[nm(G),'Xdn'+Q]);p('wt2'+B_,('E%d^2'%q,'UXt2'+B_));l(h,['wt2'+B_,'hl2dn'+Q])
        G=list(S);G[pos['e%d'%q]]=0;G=tuple(G)
        if G in mons:
            p('Sdn'+Q,('Sl'+Q,d3));p('Ndn'+Q,('Nf'+Q,d3));p('kd3'+Q,('k'+Q,d3));p('nd3'+Q,('n'+Q,d3));p('l1d3'+Q,('l1'+Q,d3));p('l2d3'+Q,('l2'+Q,d3));p('kld3'+Q,('kd3'+Q,'l1'+Q),('k'+Q,'l1d3'+Q),('kl'+Q,d3));p('nld3'+Q,('nd3'+Q,'l2'+Q),('n'+Q,'l2d3'+Q),('nl'+Q,d3))
            l('SXt'+B_,[nm(G),'Sdn'+Q]);p('SXtE'+B_,('SXt'+B_,'E%d^1'%q));p('st'+B_,('E%d^3'%q,'SXt'+B_),('SXtE'+B_,'E%d^2'%q));l(r,['st'+B_,'kld3'+Q])
            l('SXt2'+B_,[nm(G),'Ndn'+Q]);p('SXt2E'+B_,('SXt2'+B_,'E%d^1'%q));p('st2'+B_,('E%d^3'%q,'SXt2'+B_),('SXt2E'+B_,'E%d^2'%q));l(r,['st2'+B_,'nld3'+Q])
    l(Xf,['U'+B_,h]);l(Nf,['S'+B_,r])
    l(h,['U'+B_,Xf]);l(r,['S'+B_,Nf]);Ul,Sl='Ul'+B_,'Sl'+B_
    l(Ul,['U'+B_],[h,Xf]);l(Sl,['S'+B_],[r,Nf])
    f=lambda n:n+B_
    if t=='t':
        E,E2,E3=['E%d^%d'%(b,e) for e in (1,2,3)]
        p(f('I'),(h,h));p(f('RR'),(r,r));l(f('hX'),[h,Xf]);p(f('IX'),(f('I'),f('hX')));p(f('hhX'),(h,f('hX')));p(f('IX2'),(h,f('hhX')));p(f('J'),(h,f('I')));p(f('V'),(Xf,f('I')))
        l(E,[f('RR'),f('IX')],[f('RR'),f('IX2')],[f('RR'),f('J'),f('V')])
        p(f('Nr'),(Nf,r))
        if hasL and not full: p(f('hL'),(h,L));l(E,[f('hL'),f('Nr')])
        if hasL and full and 'L4' in opts: p(f('Lq1'),(L,'d%d^1'%b));p(f('Lq2'),(L,'d%d^2'%b),(f('Lq1'),'d%d^1'%b));p(f('Lq4'),(f('Lq2'),'d%d^2'%b));p(f('hL'),(h,f('Lf')));l(E,[f('hL'),f('Nr')])
        if hasL and full and 'L4' in opts:
            l(f('Lf'),[f('Lq4')])
            cz_=prefix(b,K,2,c=(0 if frame=='true' else 1),d=True)
            if TR and cz_ in mons: l(f('Lf-'),[Xf,nm(cz_)]);l(f('Lf+'),[Xf,nm(cz_)]);p(f('XCf'),(f('Lf-'),f('Lf+')));l(f('Lf'),[f('XCf')])
            p(f('LE2'),(f('Lf'),E2));p(f('LE4'),(f('LE2'),E2));l(f('dx'),[f('hl2')],['X'+o,f('XE2')]);l(f('sx'),['X'+o,f('XE2')]);p(f('XQ'),(f('dx'),f('sx')));l('L'+o,[f('XQ'),f('LE4')])
        p(f('rE'),(r,E));p(E2,(E,E));p(E3,(E,E2));p(f('e'),(h,Nf));p(f('he'),(h,f('e')))
        p(f('f'),(f('e'),f('I')),(f('J'),Nf),(h,f('he')))
        # r E expanded: r RR - r IX
        l(f('k'),[f('rE'),f('f')]);l(f('n'),[f('rE'),f('f')])
        p(f('NrE'),(f('Nr'),E),(Nf,f('rE')));p(f('Nf_'),(Nf,f('f')),(f('he'),f('e')));p(f('Nk_p'),(Nf,f('k')));p(f('Nn_p'),(Nf,f('n')))
        l(f('Nk'),[f('Nk_p')],[f('NrE'),f('Nf_')],[f('Nn_p'),f('Nf_')]);l(f('Nn'),[f('Nn_p')],[f('NrE'),f('Nf_')],[f('Nk_p'),f('Nf_')])
        l(f('l1'),[f('Nn'),E2]);l(f('l2'),[f('Nk'),E2])
        p(f('kl'),(f('k'),f('l1')));p(f('nl'),(f('n'),f('l2')));p(f('SE'),(Sl,E));p(f('NE'),(Nf,E));p(f('SE3'),(f('SE'),E2),(Sl,E3));p(f('NE3'),(f('NE'),E2),(Nf,E3))
        l('N'+o,[f('kl'),f('SE3')],[f('nl'),f('NE3')])
        p(f('ek'),(f('e'),f('k')),(h,f('Nk')));p(f('UE'),(Ul,E));p(f('XE'),(Xf,E));p(f('UE2'),(Ul,E2),(f('UE'),E));p(f('XE2'),(Xf,E2),(f('XE'),E));p(f('hE2'),(h,E2));p(f('hl2'),(h,f('l2')))
        if not full:
            q1=list(U);q1[pos['e'+B_]]=2;q2=list(S);q2[pos['e'+B_]]=3
            if tuple(q1) in mons: l(f('UE2l'),[f('UE2')],[nm(tuple(q1))]);l('X'+o,[f('UE2l'),f('ek')])
            if tuple(q2) in mons: l(f('SE3l'),[nm(tuple(q2))]);l('N'+o,[f('kl'),f('SE3l')])
        l('X'+o,[f('UE2'),f('ek')],[f('XE2'),f('hl2')],[f('XE2'),f('hE2'),f('ek')])
        if hasL and not full:
            p(f('LE2'),(L,E2));p(f('LE4'),(f('LE2'),E2));l(f('dx'),[f('hl2')],['X'+o,f('XE2')]);l(f('sx'),['X'+o,f('XE2')]);p(f('XQ'),(f('dx'),f('sx')));l('L'+o,[f('XQ'),f('LE4')])
    else:
        H,H2,H3=['H%d^%d'%(b,e) for e in (1,2,3)];l(H,[h]);p(H2,(h,h));p(H3,(h,H2))
        l(f('J'),[H3],[f('IX'),f('Vv')]);p(f('V'),(Xf,H2));p(f('VU'),(Ul,H2));l(f('Vv'),[f('V')],[f('VU'),f('J')]);p(f('RR'),(r,r));l(f('hX'),[h,Xf]);p(f('IX'),(H2,f('hX')))
        l('X'+o,[f('RR'),f('J'),f('Vv')],[f('RR'),f('IX')]);l(f('E'),[f('RR'),f('J'),f('Vv')])
        p(f('RE'),(r,f('E')));p(f('NJ'),(Nf,f('J')));p(f('NH'),(Nf,h));p(f('rX'),(r,f('hX')));l(f('kx'),[f('NH'),f('rX')]);p(f('rRR'),(r,f('RR')));p(f('Ik'),(H2,f('kx')));p(f('NHc'),(f('NH'),H2))
        p(f('SJ'),(Sl,f('J')));p(f('RJ'),(r,f('J')));l(f('NJv'),[f('NJ')],[f('NHc')],[f('SJ'),f('RJ')]);l('N'+o,[f('RE'),f('NJv')],[f('rRR'),f('Ik')])
        l(f('EJR'),[f('E'),f('J'),f('RR')]);p(f('EE'),(f('E'),f('EJR')));p(f('rN'),(r,Nf));p(f('rNJ'),(f('rN'),f('J')),(f('RJ'),Nf),(r,f('NJv')));l(f('EJ'),[f('E'),f('J')]);p(f('EEJ'),(f('E'),f('EJ')));p(f('RNo'),(r,'N'+o))
        l('L'+o,[f('EE'),f('rNJ')],[f('EEJ'),f('RNo')])
        l(f('NE_'),[Nf,f('E')]);l(f('rJ_'),[r,f('J')]);p(f('c1'),(f('J'),f('NE_')));p(f('d1x'),(f('E'),f('rJ_')));l('N'+o,[f('c1'),f('d1x')]);l(f('u1'),[f('E'),'N'+o]);l(f('v1'),[f('E'),'N'+o,r]);p(f('uv1'),(f('u1'),f('v1')))
        if b<B-1: l('L'+o,[f('uv1'),f('d1x'),'g'+o])
    zz=(0,0,2)+tuple(2 if int(dn[1:].split('_')[0])<=b else 0 for dn in dims);cz=zz if frame=='true' else (1,)+zz[1:]
    if zz in mons and cz in mons:
        if TR: l('XC-'+o,['X'+o,nm(cz)]);l('XC+'+o,['X'+o,nm(cz)]);p('XC'+o,('XC-'+o,'XC+'+o));l('L'+o,['XC'+o])
        if W_: p('XX'+o,('X'+o,'X'+o));p('W'+o,(nm(zz),nm(cz)));l('L'+o,['XX'+o,'W'+o])
for b in range(B):
    for i in range(Ks[b]): dbl(b,i)
    endb(b)
o='%d_0'%B;shift={'N0_0':'N'+o,'X0_0':'X'+o}
needL=any(K>0 for K in Ks)
shift['shLo']='L'+o;l('L0_0',['shLo'])
if blocks[-1][0]=='a':
    q='%d'%(B-1);shift['sh_uv']='uv1'+q;shift['sh_d']='d1x'+q;l('L0_0',['sh_uv','sh_d','g0_0'])
DP='dprod' in opts
if DP:
    for b in range(B): p('d%d^2'%b,('d%d^1'%b,'d%d^1'%b));p('d%d^3'%b,('d%d^1'%b,'d%d^2'%b))
CS='cs' in opts
if CS:
    for b in range(B):
        q='s%d'%b
        p('HH'+q,('H0'+q,'H0'+q));p('J'+q,('H0'+q,'HH'+q));p('RR'+q,('R0'+q,'R0'+q));p('V'+q,('x1'+q,'HH'+q));l('Es'+q,['RR'+q,'J'+q,'V'+q]);p('RE'+q,('R0'+q,'Es'+q));p('NJ'+q,('n1'+q,'J'+q))
        l('xT%d'%b,['RR'+q,'J'+q,'V'+q]);l('nT%d'%b,['RE'+q,'NJ'+q])
        p('d%d^1'%b,('f1'+q,'H0'+q));p('d%d^2'%b,('f2'+q,'HH'+q),('d%d^1'%b,'d%d^1'%b));p('d%d^3'%b,('f3'+q,'J'+q),('d%d^1'%b,'d%d^2'%b))
        p('f2'+q,('f1'+q,'f1'+q));p('f3'+q,('f1'+q,'f2'+q))
const={v for x,v in atoms.items() if x[1] or (full and v[0]=='d' and '^' in v and (not DP or v.endswith('^1'))) or v=='c'}
if CS:
    const={v for v in const if not (v[:2] in('xT','nT') or (v[0]=='d' and '^' in v))}
    for b in range(B): const|={n_+'s%d'%b for n_ in(['H0','R0','x1','n1','f1']+(['f2','f3'] if 'fg' in opts else []))}
    if 'fg' in opts:
        for b in range(B): prod.pop('f2s%d'%b,None);prod.pop('f3s%d'%b,None)
    if 'hj' in opts:
        for b in range(B): prod.pop('HHs%d'%b,None);prod.pop('Js%d'%b,None);const|={'HHs%d'%b,'Js%d'%b}
def sqn(x):
    for pre_,d in (('N','g'),('L','A'),('g','gg'),('D','D2_'),('X','XX')):
        if x[:len(pre_)]==pre_ and x[len(pre_):].replace('_','').isdigit() and '_' in x:
            if d+x[len(pre_):] in prod: return d+x[len(pre_):]
    inv={v:k for k,v in atoms.items()}
    if x[0] in 'rh' and x[1:].isdigit():
        c=('RR' if x[0]=='r' else ('I' if blocks[int(x[1:])][0]=='t' else None))
        if c: return c+x[1:]
        return 'H%s^2'%x[1:]
    q=inv.get(x)
    if q is None and x[0]=='m' and '.' in x: q=tuple(map(int,x[1:].split('.')))
    if q and q[1]==0 and q[0]==0:
        d=tuple(2*e for e in q)
        if d in mons and nm(d) in prod: return nm(d)
    n_='sq_'+x
    if n_ not in prod: p(n_,(x,x))
    return n_
def natural(x):
    import re as _re
    if _re.match(r'(N|L|g|D|X)\d+_\d+$',x): return True
    if _re.match(r'(r|h|Nf|Xf)\d+$',x) or _re.match(r'E\d+\^[12]$',x) or _re.match(r'H\d+\^[12]$',x) or x=='Z0': return True
    if _re.match(r'I\d+$|J\d+$|hX\d+$',x): return 'nat3' in opts
    inv={v:k for k,v in atoms.items()};q=inv.get(x)
    if q is None and x[0]=='m' and '.' in x: q=tuple(map(int,x[1:].split('.')))
    if q and q[1] and q[1]%2==0 and 'nat2' in opts: return q[2]==1 and max(q[3:])<=1
    if q and q[1]==0: return (q[2] in (1,) and max(q)<=1) or ('nat2' in opts and q[2]==2 and set(q[3:])<={0,2})
    return False
if TR and 'sq' in opts:
    for n_ in list(lin):
        if n_.startswith('XC-'):
            j=n_[3:];C_=[y for y in lin[n_][0] if y!='X'+j][0];p('XX'+j,('X'+j,'X'+j));p('CC'+j,(C_,C_));l('L'+j,['XX'+j,'CC'+j])
if 'sq' in opts:
    for v in list(prod):
        if v.startswith('sq_'): continue
        ex=[]
        for a in list(prod[v]):
            if a[0]=='LIN' or a[0]==a[1]: continue
            if a[0] in const or a[1] in const: continue
            if 'nat' in opts and not(natural(a[0]) and natural(a[1])): continue
            so=sqn(a[0]);se=sqn(a[1]);ss='ss_%s_%s'%a;sl='sl_%s_%s'%a
            l(sl,[a[0],a[1]]);p(ss,(sl,sl));ln='lq_%s_%s'%a;l(ln,[ss,so,se]);ex.append(ln)
        prod[v]+= [('LIN',x) for x in ex]
if 'sq' in opts and ('XX'+o) in prod: shift['sq_X0_0']='XX'+o;p('sq_X0_0',('X0_0','X0_0'))
if 'noy' in opts:
    for v in list(prod):
        if v.startswith('yy') or v.startswith('n9_') or (v[0]=='P' and v[1:2].isdigit()): prod.pop(v)
allv=set(prod)|set(lin)|set(shift)|set(states)|const
# derivable from the state + constants only (forward closure, state names assumed)
known=set(const)|set(shift)|set(states)
ch=True
while ch:
    ch=False
    for v in list(allv-known):
        ok=any((a[1] in known) if a[0]=='LIN' else all(x in known for x in a) for a in prod.get(v,[])) or any(all(x in known for x in a) for a in lin.get(v,[]))
        if ok: known.add(v);ch=True
allv&=known
M=cp_model.CpModel();TMIN,TMAX=-P,2*P
used={v:M.NewBoolVar('u_'+v) for v in allv};T={v:M.NewIntVar(TMIN,TMAX,'t_'+v) for v in allv}
at={};sel={};isM={};at_by=[];mterms=[];sterms=[]
for v in allv:
    if v in const: continue
    bs=[]
    for a in prod.get(v,[]):
        if a[0]=='LIN':
            if a[1] in allv: bs.append((M.NewBoolVar('q'),('LIN',[a[1]])))
            continue
        if all(x in allv for x in a): bs.append((M.NewBoolVar('s'),a))
    for a in lin.get(v,[]):
        if all(x in allv for x in a): bs.append((M.NewBoolVar('l'),('LIN',a)))
    if v in states and states[v] in allv: bs.append((M.NewBoolVar('sh'),('SHIFT',states[v])))
    if v in shift and shift[v] in allv: bs.append((M.NewBoolVar('sh'),('SHIFT',shift[v])))
    if not bs: M.Add(used[v]==0);continue
    for b_,a in bs:
        if a[0]=='LIN':
            for x in a[1]:
                M.AddImplication(b_,used[x])
                if x not in const: M.Add(T[v]>=T[x]).OnlyEnforceIf(b_)
        elif a[0]=='SHIFT': M.AddImplication(b_,used[a[1]]);M.Add(T[v]>=T[a[1]]-P).OnlyEnforceIf(b_)
        else:
            for x in set(a):
                M.AddImplication(b_,used[x])
                if x not in const: M.Add(T[v]>=T[x]+1).OnlyEnforceIf(b_)
    M.Add(sum(b_ for b_,_ in bs)==used[v]);sel[v]=bs
    pb=[b_ for b_,a in bs if a[0] not in('LIN','SHIFT')]
    isM[v]=[b_ for b_,a in bs if a[0] not in('LIN','SHIFT') and a[0]!=a[1]]
    mterms+=isM[v];sterms+=[b_ for b_,a in bs if a[0] not in('LIN','SHIFT') and a[0]==a[1]]
    if pb:
        ex=M.NewBoolVar('ex');M.Add(ex==sum(pb));ts=[]
        for t in range(TMIN,TMAX+1):
            y=M.NewBoolVar('a');ts.append(y);at[v,t]=y;M.Add(T[v]==t).OnlyEnforceIf(y)
        M.Add(sum(ts)==ex)
need=['N'+o,'X'+o,'N0_0','X0_0']+['h%d'%b for b in range(B)]+['r%d'%b for b in range(B)]
if Ks[0]>0: need.append('L0_0')
for b in range(B):
    if blocks[b][0]=='t': need.append('E%d^1'%b)
for v in need: M.Add(used[v]==1)
if 'tprev' in opts:
    import re as _re2
    for v in allv:
        if _re2.search(r's\d$',v) and v not in const or _re2.match(r'(xT|nT)\d$',v) or _re2.match(r'd\d\^\d$',v): M.Add(T[v]<=ov('tp',0))
M.Add(T['N0_0']==0)
Or={v:M.NewIntVar(0,60,'o') for v in allv}
for v in allv:
    for b_,a in sel.get(v,[]):
        if a[0]=='LIN':
            for x in a[1]:
                if x not in const:
                    e=M.NewBoolVar('e');M.Add(T[v]>=T[x]+1).OnlyEnforceIf([b_,e]);M.Add(Or[v]>=Or[x]+1).OnlyEnforceIf([b_,e.Not()])
for r_ in range(P): M.Add(sum(y for (v,t),y in at.items() if t%P==r_)<=SL)
Sr=[M.NewBoolVar('S%d'%r_) for r_ in range(P)]
if 'sq' in opts and 'cost' not in opts:
    for (v,t),y in at.items():
        for b_ in isM[v]: M.AddBoolOr([y.Not(),b_.Not(),Sr[t%P].Not()])
else:
    for s_ in Sr: M.Add(s_==0)
for o_ in opts:
    if o_.startswith('Spat='):
        for i_,ch_ in enumerate(o_[5:]): M.Add(Sr[(i_+1)%P]==(1 if ch_=='S' else 0))
smin=ov('S',-1)
if smin>=0: M.Add(sum(Sr)>=smin)
nlin=sum(used[v] for v in lin if v in allv)
if 'cost' in opts:
    obj=MP*sum(mterms)+SP*sum(sterms)+ov('AP',30)*nlin
elif 'sq' in opts: obj=MP*P-(MP-SP)*sum(Sr)+3*nlin+sum(at.values())
else: obj=sum(at.values())
if 'cost2' in opts:
    conv=[used[v] for v in prod if v.startswith('ss_') and v in allv]
    obj=MP*P-(MP-SP)*sum(Sr)+ov('CV',18)*sum(conv)+2*nlin+sum(at.values())
if 'max' in [o.split('=')[0] for o in opts]: M.Add(obj<=ov('max',10**6))
if 'ovf' in opts:
    ovs=[]
    for r_ in range(P):
        o_=M.NewIntVar(0,8,'o');M.Add(o_>=sum(y for (v,t),y in at.items() if t%P==r_)-4);ovs.append(o_)
    obj=100*sum(ovs)+obj
if 'feas' not in opts: M.Minimize(obj)
for o_ in opts:
    if o_.startswith('force='):
        for x_ in o_[6:].split(','):
            v_,t_=x_.split('@')
            if v_ not in T: print('no var',v_,[y for y in allv if y.startswith(v_[:5])][:12]);continue
            M.Add(used[v_]==1);M.Add(T[v_]==int(t_))
S=cp_model.CpSolver();S.parameters.max_time_in_seconds=TL;S.parameters.num_workers=NW
print('mons',len(mons),'prods',len(prod),'vars',len(allv),flush=True)
t0=time.time();st=S.Solve(M)
print(sys.argv[1:],S.StatusName(st),'obj',S.ObjectiveValue() if st in(2,4) and 'feas' not in opts else None,'bound',S.BestObjectiveBound(),'t',round(time.time()-t0),flush=True)
if st in(2,4):
    print('products',sum(S.Value(y) for y in at.values()),'squares rounds',sum(S.Value(s_) for s_ in Sr))
    rows=[[] for _ in range(P)]
    for (v,t),y in at.items():
        if S.Value(y):
            a=[a for b_,a in sel[v] if S.Value(b_)][0];rows[(t-1)%P].append('%s=%s*%s@%d'%(v,a[0],a[1],t))
    for i,r_ in enumerate(rows): print('r%d'%(i+1),'S' if S.Value(Sr[(i+1)%P]) else 'M','  '.join(sorted(r_)))
    for v in sorted(allv):
        if S.Value(used[v]):
            for b_,a in sel.get(v,[]):
                if S.Value(b_) and a[0] in('LIN','SHIFT'): print('  ',v,'<-',a[0],a[1],'@',S.Value(T[v]))
