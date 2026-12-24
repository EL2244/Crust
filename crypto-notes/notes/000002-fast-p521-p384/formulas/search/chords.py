#!/usr/bin/env python3
"""chords.py T P CURVE END [MINUTES]: is there a loop schedule of 2^T A + C in P rounds of four multiplications?
CURVE: any | m3 (a = -3) | W (a = -3 c^2, W = c Z^2 carried); with the suffix z, C has a denominator of its own
(its square and cube are given). END: one (2^T A + C) | two ((2^(T-1) A + C) + 2^(T-1) A).
build() lists the ways to make each value; the solver picks one way for each value that is needed, and a round for
each product. Times lie in -2P .. 3P. Needs ortools. See ../catalogue/lanes/NOTES.md."""
import sys
from ortools.sat.python import cp_model
def build(T,mode,end):
    pz=mode.endswith('z'); mode=mode.rstrip('z') if pz else mode
    val={}; op={}; opd={}
    nrm=lambda e:(e,0) if isinstance(e,str) else e
    def V(v,*alts): val[v]=[[nrm(e) for e in a] for a in alts]
    def O(o,*operands,sq=False):
        ins=[]; 
        for l in operands:
            for e in l:
                if nrm(e) not in ins: ins.append(nrm(e))
        op[o]=(ins,sq); opd[o]=[[nrm(e)[0] for e in l] for l in operands]
    pr=lambda l:[(e,1) for e in l]
    D=T-1 if end=='two' else T
    # the end's names: the last addition's are RR J V F K W with suffix z
    z='z'
    V('X0',pr(['RR'+z,'J'+z,'V'+z])); V('N0',pr(['F'+z,'K'+z])); V('Z0',pr(['W'+z]))
    V('E'+z,['RR'+z,'J'+z,'V'+z]); V('Fz3',['RR'+z,'J'+z,'V'+z])
    O('RN',['R'+z],['N1'+z]); O('RNJ',['RN'],['J'+z]); O('EF',['E'+z],['Fz3'])
    V('ZZ0',pr(['ZZn']),['oZZ0']); O('oZZ0',['Z0'],sq=True); O('ZZn',['W'+z],sq=True)
    V('X20',['oX20']); O('oX20',['X0'],sq=True)
    l0=[pr(['EF','RNJ'])]
    if mode!='any':
        l0+= [['oL0'],['X20','W20']]; O('oL0',['X0','W0'],['X0','W0'])
        if mode=='W': V('W0',['oW0'],pr(['Wn'])); O('oW0',['ZZ0'])
        else: V('W0',['ZZ0'])
        V('W20',['oW20']); O('oW20',['W0'],sq=True)
    V('L0',*l0)
    for i in range(D):
        s=str(i); n=str(i+1); last=(i==D-1)
        N,X,L,Z,ZZ='N'+s,'X'+s,'L'+s,'Z'+s,'ZZ'+s
        V('g'+s,['og'+s]); O('og'+s,[N],sq=True); V('A'+s,['oA'+s]); O('oA'+s,[L],sq=True)
        V('G'+s,['oG'+s]); O('oG'+s,['g'+s],sq=True)
        V('b'+s,['ob'+s],['obs'+s,'G'+s,'X2'+s]); O('ob'+s,['g'+s],[X]); O('obs'+s,['g'+s,X],sq=True)
        V('X'+n,['A'+s,'b'+s]); V('X2'+n,['oX2'+n]); O('oX2'+n,['X'+n],sq=True)
        V('D2'+s,['oD2'+s]); O('oD2'+s,['X'+n],sq=True)
        V('q'+s,['oq'+s],['oqs'+s,'A'+s,'X2'+s]); O('oq'+s,[L],[X]); O('oqs'+s,[L,X],sq=True)
        O('LA'+s,[L],['A'+s]); O('h'+s,['g'+s],['g'+s,'q'+s])
        V('M'+s,['oM'+s],['oMs'+s,'A'+s,'D2'+s]); O('oM'+s,[L],['X'+n]); O('oMs'+s,[L,'X'+n],sq=True)
        O('nn'+s,[L,'X'+n,'g'+s],[L,'X'+n,'g'+s])
        V('N'+n,['LA'+s,'h'+s],['G'+s,'M'+s],['A'+s,'D2'+s,'nn'+s])
        V('Z'+n,['oZ'+n],['oZs'+n,'g'+s,ZZ]); O('oZ'+n,[N],[Z]); O('oZs'+n,[N,Z],sq=True)
        V('ZZ'+n,['oZZ'+n],['oZM'+n]); O('oZZ'+n,['Z'+n],sq=True); O('oZM'+n,[ZZ],['g'+s])
        if mode=='W':
            V('W'+n,['oW'+n],['oWg'+n],['oWs'+n,'W2'+s,'G'+s]); O('oW'+n,['ZZ'+n]); O('oWg'+n,['W'+s],['g'+s]); O('oWs'+n,['W'+s,'g'+s],sq=True)
        if mode=='m3': V('W'+n,['ZZ'+n])
        if mode!='any': V('W2'+n,['oW2'+n],['oW2m'+n]); O('oW2'+n,['W'+n],sq=True); O('oW2m'+n,['W2'+s],['G'+s])
        if not last:
            V('LN'+s,['oLN'+s],['oLNs'+s,'A'+s,'g'+n]); O('oLN'+s,[L],['N'+n]); O('oLNs'+s,[L,'N'+n],sq=True)
            V('DB'+s,['oDB'+s],['X2'+n,'obb'+s]); O('oDB'+s,['X'+n],['X'+n]); O('obb'+s,['b'+s],sq=True)
            O('LG'+s,[L],['G'+s])
            al=[['D2'+s,'LN'+s],['LG'+s,'DB'+s]]
            if mode!='any': al+=[['oL'+n],['X2'+n,'W2'+n]]; O('oL'+n,['X'+n,'W'+n],['X'+n,'W'+n])
            V('L'+n,*al)
    t=str(D); p=str(D-1)
    for c in 'xy':
        for i in range(D+1):
            a=[['o%sz%d'%(c,i)]]; O('o%sz%d'%(c,i),['ZZ%d'%i])
            if i: a.append(['o%sg%d'%(c,i)]); O('o%sg%d'%(c,i),['%sz%d'%(c,i-1)],['g%d'%(i-1)])
            V('%sz%d'%(c,i),*a)
    O('S1',['yz'+t],['Z'+t]); O('yZ',['Z'+t]); O('S2',['yZ'],['ZZ'+t]); sa=[['S1'],['S2']]
    if D: O('yzZ',['yz'+p],['Z'+t]); O('S3',['yzZ'],['g'+p]); sa.append(['S3'])
    V('S',*sa)
    if pz:
        # C = (x, y) over z; z, z^2, z^3 are given
        V('Xc',['oXc']); O('oXc',['X'+t]); V('Nc',['oNc']); O('oNc',['N'+t]); V('Zc',['oZc'],['oZcs','ZZ'+t]); O('oZc',['Z'+t]); O('oZcs',['Z'+t],sq=True)
        V('ZZc',['oZZc'],['oZZcm']); O('oZZc',['Zc'],sq=True); O('oZZcm',['ZZ'+t])
        XT,NT,ZT,ZZT='Xc','Nc','Zc','ZZc'
    else: XT,NT,ZT,ZZT='X'+t,'N'+t,'Z'+t,'ZZ'+t
    V('H',['xz'+t,XT]); V('R',['S',NT])
    O('HH',['H'],sq=True)
    if end=='one':
        O('Jz',['H'],['HH']); O('Vz',[XT],['HH']); O('RRz',['R'],sq=True); V('Rz',['R']); V('N1z',[NT])
        V('Wz',['oWz'],['oWzs',ZZT,'HH']); O('oWz',[ZT],['H']); O('oWzs',[ZT,'H'],sq=True)
        V('Fz',['oFz'],['oFzs','RRz','E2z']); O('oFz',['Rz'],['Ez']); O('oFzs',['Rz','Ez'],sq=True); V('E2z',['oE2z']); O('oE2z',['Ez'],sq=True)
        V('Kz',['oKz']); O('oKz',['N1z'],['Jz'])
        if mode=='W': O('Wn',['W'+t],['HH'])
    else:
        O('J',['H'],['HH']); O('V',[XT],['HH']); O('RR',['R'],sq=True); V('E',['RR','J','V'])
        V('F',['oF'],['oFs','RR','EE']); O('oF',['R'],['E']); O('oFs',['R','E'],sq=True); V('EE',['oEE']); O('oEE',['E'],sq=True)
        V('K',['oK']); O('oK',[NT],['J']); V('W',['oW_'],['oW_s',ZZT,'HH']); O('oW_',[ZT],['H']); O('oW_s',[ZT,'H'],sq=True)
        V('Rz',['F','K']); V('N1z',['K'])
        O('Jz',['E'],['EE']); O('Vz',['V'],['EE']); O('RRz',['Rz'],sq=True)
        # Z: (2 Z H) E; or Z (H E)
        V('Wz',['oWz'],['oWh']); O('oWz',['W'],['E']); O('HE',['H'],['E']); O('oWh',[ZT],['HE'])
        V('Fz',['oFz'],['oFzs','RRz','E2z']); O('oFz',['Rz'],['Ez']); O('oFzs',['Rz','Ez'],sq=True); V('E2z',['oE2z']); O('oE2z',['Ez'],sq=True)
        V('Kz',['oKz']); O('oKz',['N1z'],['Jz'])
        if mode=='W': O('W1n',['W'+t],['HH']); O('Wn',['W1n'],['EE'])
    if mode=='W' and 'Wn' not in op: raise Exception
    return val,op,['X0','N0','Z0']+(['L0'] if D else []),opd,D
import os
ACYC=bool(os.environ.get('ACYC'))
def solve(T,II,mode,end,S=4,tl=120,workers=2,cm=243,cs=170,wt=0,ban=()):
    val,op,need,opd,Dn=build(T,mode,end); m=cp_model.CpModel(); lo,hi=-2*II,3*II
    u={e:m.NewBoolVar('u_'+e) for e in list(val)+list(op)}; a={e:m.NewIntVar(lo,hi,'a_'+e) for e in u}
    for e in need: m.Add(u[e]==1)
    uses={}; alt={}
    for v,alts in val.items():
        bs=[]
        for k,al in enumerate(alts):
            c=m.NewBoolVar(''); bs.append(c); alt[v,k]=c
            for e,d in al: m.AddImplication(c,u[e]); m.Add(a[v]>=a[e]-d*II).OnlyEnforceIf(c); uses.setdefault(e,[]).append(c)
        m.Add(sum(bs)==u[v])
    for o,(ins,sq) in op.items():
        for e,d in ins: m.AddImplication(u[o],u[e]); m.Add(a[o]>=a[e]+1-d*II).OnlyEnforceIf(u[o]); uses.setdefault(e,[]).append(u[o])
    for e in u:
        if e not in need:
            if uses.get(e): m.Add(sum(uses[e])>=1).OnlyEnforceIf(u[e])
            else: m.Add(u[e]==0)
    if not ACYC: m.Add(a['og0' if 'og0' in a else 'HH']==1)
    x={}
    for o in op:
        k=m.NewIntVar(0 if ACYC else -3,0 if ACYC else 3,'')
        for r in range(II): x[o,r]=m.NewBoolVar('')
        m.Add(sum(x[o,r] for r in range(II))==u[o]); m.Add(a[o]==k*II+sum((r+1)*x[o,r] for r in range(II))).OnlyEnforceIf(u[o])
    s=[m.NewBoolVar('') for r in range(II)]
    for r in range(II):
        m.Add(sum(x[o,r] for o in op)<=S)
        for o,(ins,sq) in op.items():
            if not sq: m.AddImplication(s[r],x[o,r].Not())
    for i in range(Dn):
        for k in ('oD2%d','oDB%d','obb%d','oMs%d'):
            if k%i in u: m.AddBoolOr([u[k%i].Not(),u['obs%d'%i].Not(),u['oZs%d'%(i+1)]])
        if 'oWs%d'%(i+1) in u: m.AddImplication(u['oWs%d'%(i+1)],u['oZs%d'%(i+1)])
        if 'oLNs%d'%i in u: m.AddImplication(u['oLNs%d'%i],u['oZs%d'%(i+1)])
    for b in list(ban)+[x for x in os.environ.get('BAN','').split(',') if x]: m.Add(u[b]==0)
    tc=[]
    if wt:
        tm={v:m.NewIntVar(0,12,'') for v in val}; T1=lambda e: tm[e] if e in val else 1
        for v,alts in val.items():
            for k,al in enumerate(alts): m.Add(tm[v]==sum(T1(e) for e,d in al)).OnlyEnforceIf(alt[v,k])
        for o,ll in opd.items():
            for l in ll:
                if any(e in val for e in l): q=m.NewIntVar(0,14,''); m.Add(q>=sum(T1(e) for e in l)-1).OnlyEnforceIf(u[o]); tc.append(q)
    n=sum(u[o] for o in op)
    m.Minimize(1000*(cm*II-(cm-cs)*sum(s)+wt*sum(tc))+n)
    c=cp_model.CpSolver(); c.parameters.max_time_in_seconds=tl; c.parameters.num_workers=workers; c.parameters.stop_after_first_solution=True
    st=c.Solve(m)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): print(T,II,mode,end,c.StatusName(st)); sys.stdout.flush(); return None
    rows=[[] for _ in range(II)]
    for o in op:
        if c.Value(u[o]): t=c.Value(a[o]); rows[(t-1)%II].append((o,(t-1)//II,op[o][1]))
    sqr=sum(1 for r in rows if all(q[2] for q in r))
    print('T %d II %d %s %s products %d squares rounds %d cost %d, bound %.0f %s, terms beyond one %s'%(T,II,mode,end,sum(map(len,rows)),sqr,cm*II-(cm-cs)*sqr,c.BestObjectiveBound()/1000,c.StatusName(st),sum(c.Value(q) for q in tc) if tc else '-'))
    for r in range(II): print('  %2d: '%(r+1)+'  '.join(sorted(o+{-2:'--',-1:'-',0:'',1:"'",2:"''"}[k]+('^' if q else '') for o,k,q in rows[r])))
    print('  by: '+' '.join(v+'='+'+'.join(e for e,d in val[v][k]) for v in val if c.Value(u[v]) and len(val[v])>1 for k in range(len(val[v])) if c.Value(alt[v,k]))); sys.stdout.flush()
    return rows
if __name__=='__main__':
    T,II,mode,end=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4]; mi=float(sys.argv[5]) if len(sys.argv)>5 else 2
    cm,cs=(int(sys.argv[6]),int(sys.argv[7])) if len(sys.argv)>7 else (100,100); wt=int(sys.argv[8]) if len(sys.argv)>8 else 0
    import os
    solve(T,II,mode,end,int(os.environ.get('SLOTS','4')),60*mi,2,cm,cs,wt)
