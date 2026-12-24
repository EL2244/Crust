#!/usr/bin/env python3
"""chords_many.py T KINDS P [CURVE] [MINUTES]: as chords.py for 2^T A + C_1 + .. + C_k; KINDS is a word of k letters,
a for an affine C, z for one with a denominator of its own. CURVE: any | m3."""
import sys
from ortools.sat.python import cp_model
def build(T,adds,mode):
    val={}; op={}
    nrm=lambda e:(e,0) if isinstance(e,str) else e
    def V(v,*alts): val[v]=[[nrm(e) for e in a] for a in alts]
    def O(o,*operands,sq=False):
        ins=[]
        for l in operands:
            for e in l:
                if nrm(e) not in ins: ins.append(nrm(e))
        op[o]=(ins,sq)
    pr=lambda l:[(e,1) for e in l]; k=len(adds)
    e=str(k)
    V('X0',pr(['RR'+e,'J'+e,'Va'+e])); V('N0',pr(['Fv'+e,'K'+e])); V('Z0',pr(['Wv'+e])); V('ZZ0',['oZZ0'],pr(['ZZm'+e])); O('oZZ0',['Z0'],sq=True)
    O('RN',['R'+e],['Nc'+e]); O('RNJ',['RN'],['J'+e]); O('EF',['E'+e]); O('X20',['X0'],sq=True)
    l0=[pr(['EF','RNJ'])]
    if mode=='m3': l0+=[['oL0'],['X20','Z40']]; O('oL0',['X0','ZZ0']); O('Z40',['ZZ0'],sq=True)
    V('L0',*l0); V('X20v',['X20'])
    for i in range(T):
        s=str(i); n=str(i+1); last=i==T-1
        N,X,L,Z,ZZ='N'+s,'X'+s,'L'+s,'Z'+s,'ZZ'+s
        V('g'+s,['og'+s]); O('og'+s,[N],sq=True); V('A'+s,['oA'+s]); O('oA'+s,[L],sq=True)
        V('G'+s,['oG'+s]); O('oG'+s,['g'+s],sq=True)
        x2='X20v' if i==0 else 'X2'+s
        V('b'+s,['ob'+s],['obs'+s,'G'+s,x2]); O('ob'+s,['g'+s],[X]); O('obs'+s,['g'+s,X],sq=True)
        V('X'+n,['A'+s,'b'+s]); V('X2'+n,['oX2'+n]); O('oX2'+n,['X'+n],sq=True)
        V('D2'+s,['oD2'+s]); O('oD2'+s,['X'+n],sq=True)
        V('q'+s,['oq'+s],['oqs'+s,'A'+s,x2]); O('oq'+s,[L],[X]); O('oqs'+s,[L,X],sq=True)
        O('LA'+s,[L],['A'+s]); O('h'+s,['g'+s],['q'+s])
        V('M'+s,['oM'+s],['oMs'+s,'A'+s,'D2'+s]); O('oM'+s,[L],['X'+n]); O('oMs'+s,[L,'X'+n],sq=True)
        O('nn'+s,[L],['X'+n],['g'+s])
        V('N'+n,['LA'+s,'h'+s],['G'+s,'M'+s],['A'+s,'D2'+s,'nn'+s])
        V('Z'+n,['oZ'+n],['oZs'+n,'g'+s,ZZ]); O('oZ'+n,[N],[Z]); O('oZs'+n,[N,Z],sq=True)
        V('ZZ'+n,['oZZ'+n],['oZM'+n]); O('oZZ'+n,['Z'+n],sq=True); O('oZM'+n,[ZZ],['g'+s])
        if not last:
            V('LN'+s,['oLN'+s],['oLNs'+s,'A'+s,'g'+n]); O('oLN'+s,[L],['N'+n]); O('oLNs'+s,[L,'N'+n],sq=True)
            V('DB'+s,['oDB'+s],['X2'+n,'obb'+s]); O('oDB'+s,['X'+n]); O('obb'+s,['b'+s],sq=True); O('LG'+s,[L],['G'+s])
            al=[['D2'+s,'LN'+s],['LG'+s,'DB'+s]]
            if mode=='m3': al+=[['oL'+n],['X2'+n,'Z4'+n]]; O('oL'+n,['X'+n,'ZZ'+n]); V('Z4'+n,['oZ4'+n]); O('oZ4'+n,['ZZ'+n],sq=True)
            V('L'+n,*al)
    for j in range(1,k+1):
        s=str(j)
        if j==1: X,N,Z,ZZ='X%d'%T,'N%d'%T,'Z%d'%T,'ZZ%d'%T
        else:
            X,N,Z,ZZ='Xa'+s,'Na'+s,'Za'+s,'ZZa'+s; p=str(j-1)
            V(X,['RR'+p,'J'+p,'Va'+p]); V(N,['Fv'+p,'K'+p]); V(Z,['Wv'+p]); V(ZZ,['oZZa'+s],['ZZm'+p]); O('oZZa'+s,[Z],sq=True)
        # early chains for the first addition
        xa=[['ox'+s]]; O('ox'+s,[ZZ]); ya=[['oy'+s]]; O('oy'+s,[ZZ])
        if j==1 and T:
            q=str(T-1); O('px',['ZZ'+q]); O('pxg',['px'],['g'+q]); xa.append(['pxg']); O('py',['ZZ'+q]); O('pyg',['py'],['g'+q]); ya.append(['pyg'])
            O('pyZ',['py'],[Z]); O('S4',['pyZ'],['g'+q])
        V('xz'+s,*xa); V('yz'+s,*ya)
        O('S1'+s,['yz'+s],[Z]); O('yZ'+s,[Z]); O('S2'+s,['yZ'+s],[ZZ]); O('ZZZ'+s,[Z],[ZZ]); O('S3'+s,['ZZZ'+s])
        V('S'+s,['S1'+s],['S2'+s],['S3'+s],*([['S4']] if j==1 and T else []))
        if adds[j-1]=='z':
            V('Xc'+s,['oXc'+s]); O('oXc'+s,[X]); V('Nc'+s,['oNc'+s]); O('oNc'+s,[N]); V('Zc'+s,['oZc'+s]); O('oZc'+s,[Z]); V('ZZc'+s,['oZZc'+s],['oZZd'+s]); O('oZZc'+s,['Zc'+s],sq=True); O('oZZd'+s,[ZZ])
        else: V('Xc'+s,[X]); V('Nc'+s,[N]); V('Zc'+s,[Z]); V('ZZc'+s,[ZZ])
        V('H'+s,['xz'+s,'Xc'+s]); V('R'+s,['S'+s,'Nc'+s]); O('HH'+s,['H'+s],sq=True); O('J'+s,['H'+s],['HH'+s]); O('Va'+s,['Xc'+s],['HH'+s]); O('RR'+s,['R'+s],sq=True)
        V('E'+s,['RR'+s,'J'+s,'Va'+s]); V('Fv'+s,['F'+s],['Fs'+s,'RR'+s,'E2'+s]); O('F'+s,['R'+s],['E'+s]); O('Fs'+s,['R'+s,'E'+s],sq=True); O('E2'+s,['E'+s],sq=True)
        O('K'+s,['Nc'+s],['J'+s]); V('Wv'+s,['W'+s],['Ws'+s,'ZZc'+s,'HH'+s]); O('W'+s,['Zc'+s],['H'+s]); O('Ws'+s,['Zc'+s,'H'+s],sq=True)
        O('ZZm'+s,['ZZc'+s],['HH'+s])
    return val,op,['X0','N0','Z0','L0']
def solve(T,adds,II,mode='any',S=4,tl=120,workers=2,cm=100,cs=100):
    val,op,need=build(T,adds,mode); m=cp_model.CpModel(); lo,hi=-2*II,3*II
    u={e:m.NewBoolVar('') for e in list(val)+list(op)}; a={e:m.NewIntVar(lo,hi,'') for e in u}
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
    m.Add(a['og0' if T else 'HH1']==1)
    x={}
    for o in op:
        kk=m.NewIntVar(-3,3,'')
        for r in range(II): x[o,r]=m.NewBoolVar('')
        m.Add(sum(x[o,r] for r in range(II))==u[o]); m.Add(a[o]==kk*II+sum((r+1)*x[o,r] for r in range(II))).OnlyEnforceIf(u[o])
    s=[m.NewBoolVar('') for r in range(II)]
    for r in range(II):
        m.Add(sum(x[o,r] for o in op)<=S)
        for o,(ins,sq) in op.items():
            if not sq: m.AddImplication(s[r],x[o,r].Not())
    for i in range(T):
        for k in ('oD2%d','oDB%d','obb%d','oMs%d'):
            if k%i in u: m.AddBoolOr([u[k%i].Not(),u['obs%d'%i].Not(),u['oZs%d'%(i+1)]])
        if 'oLNs%d'%i in u: m.AddImplication(u['oLNs%d'%i],u['oZs%d'%(i+1)])
    n=sum(u[o] for o in op)
    m.Minimize(1000*(-(cm-cs)*sum(s))+n if cm!=cs else n)
    c=cp_model.CpSolver(); c.parameters.max_time_in_seconds=tl; c.parameters.num_workers=workers; c.parameters.stop_after_first_solution=True
    st=c.Solve(m)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): print('T',T,adds,'II',II,mode,c.StatusName(st)); sys.stdout.flush(); return None
    rows=[[] for _ in range(II)]
    for o in op:
        if c.Value(u[o]): t=c.Value(a[o]); rows[(t-1)%II].append((o,(t-1)//II,op[o][1]))
    print('T %d %s II %d %s products %d squares rounds %d %s bound %.0f'%(T,adds,II,mode,sum(map(len,rows)),sum(1 for r in rows if all(q[2] for q in r)),c.StatusName(st),c.BestObjectiveBound()))
    for r in range(II): print('  %2d: '%(r+1)+'  '.join(sorted(o+{-2:'--',-1:'-',0:'',1:"'",2:"''"}[k]+('^' if q else '') for o,k,q in rows[r])))
    print('  by: '+' '.join(v+'='+'+'.join(e for e,d in val[v][k]) for v in val if c.Value(u[v]) and len(val[v])>1 for k in range(len(val[v])) if c.Value(alt[v,k]))); sys.stdout.flush()
    return rows
if __name__=='__main__':
    T,adds,II=int(sys.argv[1]),sys.argv[2],int(sys.argv[3]); mode=sys.argv[4] if len(sys.argv)>4 else 'any'; mi=float(sys.argv[5]) if len(sys.argv)>5 else 2
    cm,cs=(int(sys.argv[6]),int(sys.argv[7])) if len(sys.argv)>7 else (100,100)
    solve(T,adds,II,mode,4,60*mi,2,cm,cs)
