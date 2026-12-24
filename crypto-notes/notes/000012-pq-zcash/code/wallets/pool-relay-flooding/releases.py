# releases.py : releases proved ahead for load.py, on full-size eras, all on one anchor, kept under the chain's build/cache. env BR, NP (processes), NN.
import os,sys; sys.path.insert(1,os.path.dirname(os.path.abspath(__file__))+'/../../systems/logged-design/chain')
for k,v in dict(E=32768,LAG=512,LA=4096,MD=100,DL=100,BACK=10,LF=1024,LIVE=38,BR='0:Q:256',SUB=1<<45).items(): os.environ.setdefault(k,str(v))
os.environ.setdefault('T0',str((int(os.environ['BR'].split(':')[-1])-1)*32768+600))
from hostile import *
lg.SUB=1<<45; NP,NN=ev('NP',9),ev('NN',21600); d='%s/build/cache/releases-%s%s'%(HERE,BR[0][2],'' if RE else '-stub'); os.makedirs(d,exist_ok=True); Ds=[Device(G('seed',i)) for i in range(12)]; S=Full(); per=ev('PER',4400)
fee=lambda by,n,b:(lambda w:PRC*w-(-PRC*w*4**b//10))(max(by+128*((n+1)//2),2560*((n+1)//2)))
if os.path.exists(d+'/chain'): [S.add(x) for x in dec(open(d+'/chain','rb').read())[0]]
else:
    M=[y for x in pmap(lambda i:(lambda a:[a.handle(le(j,12))+(10**8,) for j in range(per if i<9 else min(per,1700))])(Host(Ds[i],4).a),range(12),NP) for y in x]
    for j in range(0,len(M),1024): S.add(mine(S,mint=M[j:j+1024]))
    for _ in range(MD+BACK+1): S.add(mine(S))
    with open(d+'/chain.part','wb') as o: o.write(enc([x.B.raw for x in S.b]))
    os.replace(d+'/chain.part',d+'/chain')
def honest(i):      # (kind, wire): 0 a payment, 1 a bump of the one before, no press
    H=Host(Ds[i],4); g=random.Random(i); N=H.notes(S); ad=[Ds[j].addr(0,5) for j in range(8)]; t=time.time()
    with open('%s/h%d.part'%(d,i),'wb') as o:
        for k in range(NN//9):
            n=g.choice([2]*95+[3]*3+[4,8]); ins=[N.pop() for _ in range(g.choice((1,2-ev('ONE'))))]; H.notes=lambda *a:ins; p=H.ask(H.plan(S,[(g.choice(ad),g.randrange(1,999),b'x')],g.randbytes(32),ins=ins,n=n)); b=int(g.random()<.1)
            for j in range(1+(g.random()<.01)): x=H.release(p,H.prove(p,S,g.randbytes(32),fee=fee(size(n,p.f.R,1,pb(S.t-BACK)),n,b+j)),S).wire(); o.write(le(j,1)+le(len(x),4)+x)
    os.replace('%s/h%d.part'%(d,i),'%s/h%d'%(d,i)); return time.time()-t      # only a finished file gets its name
print(BR,'s a process',[round(x) for x in pmap(honest,range(9),NP)])
