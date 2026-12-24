# Compares the firmware with the Rust prover and verifier, and measures it. Prints cycles.out.
from rig import *; from reply import *; import random,numpy as np
from math import log,log2,ceil
N=20
def tail(G):
  R=random.Random(1); v=sorted(sum(ceil(log(1-R.random())/log(1-2.**-g)) for g in G) for _ in range(100000)); return v[99000]
print('mode t variant | equal to Rust, verified, refused with one bit changed | million cycles: two runs at the mean number of tries, more at the 99th percentile, more at most, firmware digest | flash, RAM with stack (bytes)')
keep={}
for std,t in kernels.SETS:
  for tables in (0,1):
    e=firmware(t,std,'-DTABLES=%d'%tables,'t'*tables); b=digest(e,t,std); R=random.Random(t); X=[[R.randbytes(32) for _ in range(4)] for _ in range(N)]
    D=many(e,X); S=sign(std,t,[x+[b] for x in X]); eq=sum(d['out']==s[1] for d,s in zip(D,S))
    ok=sum(check(std,t,[(s[0],x[2],d['out']) for x,d,s in zip(X,D,S)]))
    def spoil(p): i=R.randrange(len(p)); return p[:i]+bytes([p[i]^1<<R.randrange(8)])+p[i+1:]
    bad=N-sum(check(std,t,[(s[0],x[2],spoil(d['out'])) for x,d,s in zip(X,D,S)]))
    n=[sum(m[1]+1 for m in read(t,std,s[0],x[2],d['out'])['msg']) for x,d,s in zip(X,D,S)]; c=[dict(d['marks'])[98]-dict(d['marks'])[0] for d in D]
    last=[int.from_bytes(d['out'][-8-t*(224 if std else 256):][:8],'little') for d in D]; per=2*np.polyfit(last,[dict(d['marks'])[22]-dict(d['marks'])[21] for d in D],1)[0]; base=np.mean(np.array(c)-per*np.array(n))   # the cost of a try, from the last search
    G=[g for _,g in messages(t,std)]; mean=sum(2**g for g in G); m=dict(D[0]['marks']); fw=m[11]-m[10]+m[31]-m[30]
    print('%s %d %s | %d %d %d of %d | %.1f %.1f %.0f %.1f | %d %d'%(('keyed','standard')[std],t,('constant-time','tables')[tables],eq,ok,bad,N,(base+per*mean)/1e6,per*(tail(G)-mean)/1e6,per*127*mean/1e6,fw/1e6,D[0]['flash'],D[0]['ram']+max(d['stack'] for d in D)))
    keep[std,t,tables]=e,X[0],D[0],n[0],mean,base,per,fw,max(abs(np.array(c)-base-per*np.array(n)))
print('largest distance of a run from the fitted line, million cycles: %.2f'%(max(v[-1] for v in keep.values())/1e6))
print('hash calls in one run, at the mean number of tries: keys, firmware digest, trace check, masks (drawn three times, and once more for the ties), trees, siblings, chain, tries, squeezes | all but tags and digest | tags')
for std,t in kernels.SETS:
  e,x,d,n,mean,base,per,fw,_=keep[std,t,0]; k=t+19; T=faults.Target(e,request(1,x[0],x[2],x[3],aux=x[1]),procs=1); pc=T.sym['b3_short' if std else 'b3_compress']; seen=sum(c for p,a,c in T.sites if a==pc)//2; T.close()
  blocks=(T.sym['etx']-0x08000000)//64; f=blocks+(blocks+15)//16-1 if std else blocks+1; tags=-(-len(d['out'])//64); r=read(t,std,kernels.keys(std,x[0],x[1])[2],x[2],d['out'])
  chain=sum(-(-(len(w)+4*(i>0))//8) for i,w in enumerate(r['inputs'])) if std else len(r['inputs'])
  L=[3 if std else 2,f,48,3*((7 if std else 4)*k-(32 if std else 16))+10,t*(318 if std else 228),t*(32 if std else 23),chain-34,mean,2]; assert sum(L)-mean+n+tags==seen,(sum(L)-mean+n+tags,seen)
  print(('keyed','standard')[std],t,*L,'|',sum(L)-f,'|',tags)
e,x,d,n,mean,base,per,fw,_=keep[0,23,0]; blocks=d['flash']//64
print('t = 23: a digest of 2^20 bytes of firmware takes %.0f million cycles over two runs'%(fw/blocks*2**14/1e6))
print('t = 23: one run at 1.4 times the mean number of tries, without digest, takes 2^%.1f times the 1,024 cycles of a call'%log2(((base+per*1.4*mean)-fw)/2/1024))
m=d['marks']; names='digest keys+rows commit step1 step2 steps3-4 step5a step5b step6 weights steps7-8 step9 open'.split()
print('t = 23, first input, run 1, million cycles:',', '.join('%s %.1f'%(a,(m[i+2][1]-m[i+1][1])/1e6) for i,a in enumerate(names)))
os.environ['WS']='1'; print('t = 23, slowdown under the two models of flash wait states:',device(e,*x)['waits']); del os.environ['WS']
print('known-answer test, million cycles: %.2f'%((dict(device(e,*x,mode=2)['marks'])[10]-dict(d['marks'])[10])/1e6))
# With the challenges fixed, the addresses of all instructions and memory accesses must not depend on seed, message or randomness.
os.environ['TR']='1'
for std,t in ((0,23),(1,24)):
  for tables in (0,1):
    e=firmware(t,std,'-DFIXED -DTABLES=%d'%tables,'f'); R=random.Random(5); X=[[bytes([v])*32]*4 for v in (0,255)]+[[R.randbytes(32) for _ in range(4)] for _ in range(6)]
    D=many(e,X); print(('keyed','standard')[std],t,('constant-time','tables')[tables],'fixed challenges: distinct address traces among 8 inputs',len({tuple(d['trace']) for d in D}),'distinct cycle counts',len({d['marks'][-1] for d in D}),'all sent',all(d['cnt'][0]==0 for d in D))
