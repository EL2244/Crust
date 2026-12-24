# Tests the prover against verify.py, compares the device with the host build, and counts emulated cycles, RAM and flash. Output: run.out
from common import *; from multiprocessing import Pool; import math,collections
def one(a): return em.run(*a)
def traced(a): os.environ['TR']='1'; return next(t for m,t in em.run(*a)['trace'] if m==20)
def check(a): return verify(*a)
if __name__=='__main__':
  P=Pool(int(os.environ.get('NP',4))); R=random.Random(1); N=int(sys.argv[1]) if sys.argv[1:] else 6; em.host(em.HERE+'/emulator.c','build/emulator')
  for s,(t,r,G,D) in SETS.items():
    X=[inputs(R) for _ in range(N)]; H=host(s,X); e=image(s); O=P.map(one,[(e,req(x)) for x in X]); V=P.map(check,[(s,x[1],p) for x,p in zip(X,H)]); fixed=tries=grind=0
    for p,o in zip(H,O):
      m=o['marks']; g=sum(b[1]-a[1] for a,b in zip(m,m[1:]) if 20<=a[0]<24); fixed+=dict(m)[98]-g; grind+=g; tries+=2*sum(num(parse(s,p)['n%d'%i])+1 for i in range(4))
    extra=2*0.33e6   # what the four searches cost besides their tries: long answers, tests of validity and rank
    c=(grind-N*extra)/tries; Q=random.Random(0); T=sorted(fixed/N+extra+2*c*sum(int(Q.expovariate(1)*2**b)+1 for b in G) for _ in range(10**5)); o=O[0]
    print('set',s,'| verified',V.count('ok'),'of',N,'blinded key right',sum(parse(s,p)['rk']==call(x[4]+digest(s,x[0]),TAG_BLIND) for x,p in zip(X,H)),'device equals host',sum(o['out'][:len(p)]==p and o['cnt']==[0,len(p)] for p,o in zip(H,O)),'| body',size(s)-sum(D),'stub',sum(D),'| RAM',o['ram'],'+ stack',o['stack'],'flash',o['flash'])
    print('   M cycles, two passes: without grinding %.0f, a try %d cycles, mean %.0f, 99th percentile %.0f'%((fixed/N+extra)/1e6,c,(fixed/N+extra+2*c*sum(2**b for b in G))/1e6,T[99000]/1e6),flush=True)
    if s==112: m=o['marks']; keep=(X[0],H[0]); print('   one pass:',', '.join('%s %.0f'%(n,sum(b[1]-a[1] for a,b in zip(m,m[1:]) if a[0] in k)/2e6) for n,k in(('rows',[1]),('commitment',[2]),('g',[30]),('P',[31,5,6]),('z',[32]),('opening',[33])))); os.environ['WS']='1'; print('   slow flash x%.2f x%.2f'%em.run(e,req(X[0]))['waits']); del os.environ['WS']
  x,p=keep; F=[R.randrange(8*len(p)) for _ in range(300)]; print('flipped bits:',sorted(collections.Counter(P.map(check,[(112,x[1],(num(p)^1<<i).to_bytes(len(p),'little')) for i in F])).items()),'| another sighash:',verify(112,bytes(32),p,))
  for n,what in enumerate(('a lane','rk','output 1, under glue','output 2, free word','capacity of input 2','key digest in input 2','a quotient','g','P','z1','z2','z3'),1): print('prover alters %s: %s'%(what,verify(112,x[1],host(112,[x],'-DCHEAT=%d'%n)[0])))
  e=image(112); print('key digest equal',em.run(e,req(x,0))['out'][:64]==digest(112,x[0]),'| rank test refuses',sum(not rank_ok([point(q,R.randrange(256)) for q in range(27)]) for _ in range(2000)),'of 2000 challenges at t = 27, and',sum(not rank_ok([point(q,R.randrange(256)) for q in range(30)]) for _ in range(2000)),'at t = 30')
  X=[inputs(R) for _ in range(4)]; print('distinct address and branch traces up to the first challenge, over 4 keys:',len(set(P.map(traced,[(e,req(x)) for x in X]))))
