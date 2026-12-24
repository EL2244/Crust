# The cheapest steady state of a run of doublings, K doublings a period, under a list of prices (CP-SAT).
# usage: price.py K CASE SECONDS [m=.. s=.. R=.. p=.. l=.. r=..] [am3] [short] [ban:NAME,..]
import sys
from ortools.sat.python import cp_model
K=int(sys.argv[1]); case=sys.argv[2]; TL=float(sys.argv[3])
# prices: m product, s square (both unreduced), R reduction, p prepared operand, l sum of reduced values, r unreduced term added
PR={
'gen':dict(m=100,s=70,R=30,p=0,l=2,r=3),
'sq':dict(m=100,s=40,R=0,p=0,l=0.1,r=0.1),
}
pr=dict(PR[case])
for o in sys.argv[4:]:
    if '=' in o: k,v=o.split('='); pr[k]=float(v)
opts=set(o for o in sys.argv[4:] if '=' not in o)
prod={}; lin={}
def P(n,a,b): prod[n]=(a,b)
def L(n,*alts): lin.setdefault(n,[]).extend(alts)
for i in range(K):
    j=i+1
    c=lambda v,k=i:(v,k)
    P(c('g'),c('N'),c('N')); P(c('A'),c('L'),c('L')); P(c('bp'),c('g'),c('X')); P(c('XXp'),c('X'),c('X')); P(c('gg'),c('g'),c('g'))
    L(c('gX'),[c('g'),c('X')]); P(c('sgX'),c('gX'),c('gX')); L(c('b'),[c('bp')],[c('sgX'),c('gg'),c('XX')])
    L(c('D'),[c('A'),c('b')]); L(('X',j),[c('A'),c('b')]); L(c('A2D'),[c('A'),c('D')])
    P(c('LDp'),c('L'),c('D')); P(c('DD'),c('D'),c('D')); L(c('LmD'),[c('L'),c('D')]); P(c('sLD'),c('LmD'),c('LmD')); L(c('LD'),[c('LDp')],[c('sLD'),c('A'),c('DD')])
    P(c('q'),c('L'),c('X')); L(c('gq_'),[c('g'),c('q')]); P(c('h'),c('g'),c('gq_')); P(c('LA'),c('L'),c('A'))
    L(c('Pp'),[c('L'),c('D'),c('g')]); L(c('Pm'),[c('L'),c('D'),c('g')]); P(c('PP'),c('Pp'),c('Pm'))
    L(('N',j),[c('LD'),c('gg')],[c('h'),c('LA')],[c('A'),c('DD'),c('PP')])
    P(c('LNp'),c('L'),('N',j)); L(c('LpN'),[c('L'),('N',j)]); P(c('sLN'),c('LpN'),c('LpN')); L(c('LN'),[c('LNp')],[c('sLN'),c('A'),('g',j)])
    P(c('T1'),c('D'),c('A2D')); P(c('LG'),c('L'),c('gg'))
    L(c('n9a'),[c('D'),('N',j),c('L')]); L(c('n9b'),[c('D'),('N',j)]); P(c('n9'),c('n9a'),c('n9b'))
    L(('L',j),[c('DD'),c('LN')],[c('T1'),c('LG')],[('XX',j),('W',j)])
    L(c('XX'),[c('XXp')],[c('L'),c('W')])
    # W
    P(c('Wn'),c('W'),c('gg')); L(('W',j),[c('Wn')])
    # Z
    P(c('Zp'),c('Z'),c('N')); 
    if 'am3' in opts:
        P(c('dp'),c('Z'),c('Z')); P(c('dgp'),c('d'),c('g')); P(c('ddp'),c('d'),c('d')); L(c('dd'),[c('ddp')],[c('L'),c('XX')])
        L(c('Xmd'),[c('X'),c('d')]); L(c('Xpd'),[c('X'),c('d')]); P(c('XC'),c('Xmd'),c('Xpd'))
        L(('L',j),[('XC',j)],[('XX',j),('dd',j)])
        L(c('ZpN'),[c('Z'),c('N')]); P(c('sZN'),c('ZpN'),c('ZpN')); L(('Z',j),[c('sZN'),c('g'),c('d')])
        L(c('dpg'),[c('d'),c('g')]); P(c('sdg'),c('dpg'),c('dpg'))
        L(('d',j),[('dp',j)],[c('dgp')],[c('sdg'),c('gg'),c('dd')])
    zalts=[[c('Zp')]]
    L(('Z',j),*zalts)
    if K>=2 and i%2==1:
        k=i-1
        P(('NNp',i),('N',k),('N',i)); L(('NpN',i),[('N',k),('N',i)]); P(('sNN',i),('NpN',i),('NpN',i)); L(('NN',i),[('NNp',i)],[('sNN',i),('g',k),('g',i)])
        P(('ZNN',i),('Z',k),('NN',i)); L(('Z',j),[('ZNN',i)])
def canon(v):
    n,i=v
    return (n,i%K),i//K
names=set()
for n in prod: names.add(canon(n)[0])
for n in lin: names.add(canon(n)[0])
for a in list(prod.values()):
    for x in a: names.add(canon(x)[0])
for al in lin.values():
    for a in al:
        for x in a: names.add(canon(x)[0])
M=cp_model.CpModel()
PER=30; raw={};red={};T={}
for v in names:
    raw[v]=M.NewBoolVar('raw%s%d'%v); red[v]=M.NewBoolVar('red%s%d'%v); T[v]=M.NewIntVar(-PER,2*PER,'T%s%d'%v)
obj=[]
prepv={v:M.NewBoolVar('prep%s%d'%v) for v in names}
sc=100
defs={v:[] for v in names}
exm={}
def need(b,x,shift,strict,kind):
    v,s=canon(x); s+=shift
    if kind=='red': M.AddImplication(b,red[v])
    else: M.AddBoolOr([raw[v],red[v]]).OnlyEnforceIf(b)
    return v,s
for n,(a,b2) in prod.items():
    v,s0=canon(n)
    ex=M.NewBoolVar('ex'); exm[v]=(ex,(a,b2)); defs[v].append(('p',ex))
    ps=[]
    for x in {a,b2}:
        w,s=need(ex,x,-s0,True,'red')
        M.Add(T[v]>=T[w]+s*PER+1).OnlyEnforceIf(ex); ps.append(prepv[w])
    if pr['p']: M.AddBoolOr(ps).OnlyEnforceIf(ex)
    obj.append((int(sc*(pr['s'] if a==b2 else pr['m'])),ex))
for n,alts in lin.items():
    v,s0=canon(n)
    for a in alts:
        if a==[('x',)]: continue
        # raw combination
        br=M.NewBoolVar('lr'); bd=M.NewBoolVar('ld')
        for x in a:
            w,s=need(br,x,-s0,False,'any'); M.Add(T[v]>=T[w]+s*PER).OnlyEnforceIf(br)
            w,s=need(bd,x,-s0,False,'red'); M.Add(T[v]>=T[w]+s*PER).OnlyEnforceIf(bd)
        defs[v].append(('r',br,a)); defs[v].append(('d',bd,a))
        k=max(0,len(a)-1)
        for x in a:
            w,_=canon(x); y=M.NewBoolVar('rr'); M.AddBoolOr([br.Not(),red[w],y]); obj.append((int(sc*(pr['r']-pr.get('a',pr['r']))),y)) if pr.get('a',pr['r'])<pr['r'] else 0
        obj.append((int(sc*pr.get('a',pr['r'])*k),br)); obj.append((int(sc*pr['l']*k),bd))
ded={}
for v in names:
    d=defs[v]
    rawd=[x[1] for x in d if x[0] in('p','r')]; dd=[x[1] for x in d if x[0]=='d']
    if not d: M.Add(raw[v]==0); M.Add(red[v]==0); continue
    M.Add(sum(rawd)==raw[v]) if rawd else M.Add(raw[v]==0)
    R=M.NewBoolVar('R'); ded[v]=R
    M.AddImplication(R,raw[v])
    M.Add(sum(dd)+R==red[v])
    obj.append((int(sc*pr['R']),R))
    M.AddImplication(prepv[v],red[v])
    if pr['p']: obj.append((int(sc*pr['p']),prepv[v]))
for n in ['X','N','L']:
    for i in range(K): M.Add(red[(n,i)]==1)
M.Add(red[('Z',0)]==1)
# an order O of the values that rises strictly along every definition in use rules out cycles of linear steps
O={v:M.NewIntVar(-10*PER,20*PER,'O') for v in names}
for n,alts in lin.items():
    v,s0=canon(n)
    ds=[x for x in defs[v] if x[0]!='p']
    for x in ds:
        for y in x[2]:
            w,s=canon(y); s-=s0
            M.Add(O[v]>=O[w]+s*5*PER+1).OnlyEnforceIf(x[1])
for n,(a,b2) in prod.items():
    v,s0=canon(n); ex=exm[v][0]
    for x in {a,b2}:
        w,s=canon(x); s-=s0
        M.Add(O[v]>=O[w]+s*5*PER+1).OnlyEnforceIf(ex)
for o in opts:
    if o.startswith('ban:'):
        for z in o[4:].split(','):
            for v,(e,ab) in exm.items():
                if v[0]==z: M.Add(e==0)
# among forms of one price: the fewest multiplications, then the most squarings
M.Minimize(1024*sum(c*b for c,b in obj)+sum((32+(ab[0]!=ab[1]))*e for e,ab in exm.values()))
S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=TL; S.parameters.num_workers=2
st=S.Solve(M)
print(case,'K',K,opts,pr,S.StatusName(st),'price a doubling',S.ObjectiveValue()//1024/sc/K if st in(2,4) else None,'bound',S.BestObjectiveBound()//1024/sc/K)
if 'short' in opts and st in (2,4):
    nm_=sum(1 for v,(e,ab) in exm.items() if S.Value(e) and ab[0]!=ab[1]); ns_=sum(1 for v,(e,ab) in exm.items() if S.Value(e) and ab[0]==ab[1]); nl=sum(1 for v in names for x in defs[v] if x[0]!='p' and S.Value(x[1]) and len(x[2])>1)
    print('SHORT',pr,'price %.1f'%(S.ObjectiveValue()//1024/sc/K),'M',nm_/K,'S',ns_/K,'R',sum(S.Value(r) for r in ded.values())/K,'prep',(sum(S.Value(prepv[v]) for v in names)/K if pr['p'] else 0),'lin',nl/K, sorted(set(v[0] for v,(e,ab) in exm.items() if S.Value(e))))
    sys.exit()
if st in(2,4):
    ms=[v for v,(e,ab) in exm.items() if S.Value(e) and ab[0]!=ab[1]]; ss=[v for v,(e,ab) in exm.items() if S.Value(e) and ab[0]==ab[1]]
    print('M',len(ms)/K,ms); print('S',len(ss)/K,ss); print('R',sum(S.Value(r) for r in ded.values())/K,[v for v,r in ded.items() if S.Value(r)])
    if pr['p']: print('prep',[v for v in names if S.Value(prepv[v])])
    for v in sorted(names,key=str):
        for x in defs[v]:
            if x[0]!='p' and S.Value(x[1]): print('   ',v,x[0],x[2])
