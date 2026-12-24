# one script over the 20,280 admissible settings of marks and switches, in shuffled order (run.sh plays 3,000): mint > plan 1 (pays an honest address, keeps change) > plans 2, 3 spend both; every open value is asked for, early or late
import privacy
from privacy import *
NB=19
class ZMarks(Z):
    def __init__(s,seed,cls):
        s.b=b=[seed>>i&1 for i in range(NB)]; Z.__init__(s,7,cls); g=s.tips[0]; g.rules=(base('QM'[b[0]],2,Cap(900,12,9,9,30,900,5)),); al=frozenset((p,i) for p in PARS for i in range(NK))
        s.A=[Acc(0,b[2],2,tuple((i,('m','x')) for i in range(3)),None,frozenset()) if b[1] else Acc(0,b[2],1,((0,('s',HAC)),),HAC,frozenset()),Acc(1,b[3],1,((0,('s',0)),),0,al if b[4] else frozenset())]
        s.W=cls(7,s.A,g)
    def opens(s,ad,N):
        for a,m in ad.items():
            if m['nk']: s.do('Pak',a)
            if m.get('sa'): s.do('Show',a)
        for A in s.A:
            for k in A.keys: s.do('Key',k)
            for x in sorted(A.dk): s.do('View',A,*x)
        for i,ro in N:
            s.do('List',i,1,True); s.do('List',i,2,False)
            if ro: s.do('Tell',i)
    def go(s,A,i,v,outs,mk,t):
        I_=Int(A,'pB',3,(i,),outs,tuple(range(A.t)),('b0',)*3,mk['open'],0,0,None,(),v-sum(o[1] for o in outs),21,40); p=s.do('Plan',I_,0,0,0,mk); s.pl[p]=(I_,mk,0,0,0); a=(p,t,t.t,20,0,0,(0,0,0),True)
        if mk['open']:
            y=s.do('Release',*a,'j'); s.jobs=[(p,y)]; s.aps[p]={g:s.do('Reply',p,g) for g in range(A.t)}; f,wi,fa=y; ins=[(W_.kd,x) for W_ in wi for x in W_.ins][:3]
            s.fin(t,Pl(f,mk_m(f),0,0,tuple(Op(kd,*x[1:7]) if x.real else None for kd,x in ins),0,wi,0),t.t,21,{J:x.s for J,(_,x) in enumerate(ins)},{g:(W_.seat.Y,W_.seat.uw,W_.seat.k) for g,W_ in enumerate(wi)},{**s.aps[p],**fa}); o=s.objs[-1]
        y=s.do('Release',*a,'z'); s.do('Release',*a[:3],21,0,1,(1,1,1),True,'z'); return p,(o if mk['open'] else y)
    def mine(s,o,mi=()): t=s.tips[-1]; s.tips.append(s.do('Post',t,close(t,o)._replace(mints=mi)))
    def run(s,N):
        b=s.b; A,B=s.A; hm=dict(nk=b[5],bl=b[6],rcm=b[7],sa=0); am=dict(sa=b[8],nk=b[9],bl=b[10],rcm=0); cm=dict(open=b[11],nk=b[12],bl=b[13],rcm=[b[14],b[15],0]); h=s.do('Addr',A,'pA',0,'h',hm); a=s.do('Addr',B,'pA',0,'a',am); ad={h:hm,a:am}
        s.mine(NOOBJ,(s.do('Show',h)+(120,),))
        for i in range(3): s.mine(NOOBJ)
        if b[18]: s.opens(ad,[(0,b[7])])
        p,o=s.go(A,0,120,((('A',a),50,('a','b')),),cm,s.tips[-1]); ad['c',p]=cm
        if b[15]: s.do('TellOut',p,0)
        s.mine(o); s.mine(NOOBJ); t=s.tips[-1]; c=s.do('Scan',A,t,'b0')[-1]; d=s.do('Scan',B,t,'b0')[-1]; z=dict(nk=0,bl=0,rcm=[0,1,0])
        o2=s.go(B,d[1],d[3],((s.zs[0],1,('c','d')),),dict(z,open=b[16]),t)[1]; o3=s.go(A,c[1],c[3],(),dict(z,open=b[17]),t)[1]; s.mine(join(o2,o3))
        s.opens(ad,[(0,b[7]),(c[1],b[14]),(d[1],b[15])])
        for X_ in s.A: s.do('Scan',X_,s.tips[-1],'b0')
        s.do('Rebuild',A,t,c[1],1,('A',a),'b0'); s.do('Rebuild',A,t,c[1],2,('A',a),'b0')
def good(x):
    b=[x>>i&1 for i in range(NB)]; k=lambda c,n: c or not on(n)
    return k(b[6]<=b[5] and b[10]<=b[9] and b[13]<=b[12],'M.nk') and k(b[6]<=b[2] and b[10]<=b[3] and b[13]<=b[2],'M.acc') and k(b[4]*b[8]<=b[15],'M.out') and k(b[11]<=b[7] and b[16]<=b[15] and b[17]<=b[14],'M.rcm') and k(b[11]<=b[6] and b[16]<=b[10] and b[17]<=b[13],'M.bl')
_L={}
def play(i):
    k=tuple(sorted(OFF-{'A.depkey'}))
    if k not in _L: _L[k]=[x for x in range(2**NB) if good(x)]; random.Random(1).shuffle(_L[k])
    privacy.Z=ZMarks
    if i>=len(_L[k]): o=Res(); o.win=set(); return o
    return privacy.play(_L[k][i])
