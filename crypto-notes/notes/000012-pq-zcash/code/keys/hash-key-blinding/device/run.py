# Tests the prover and measures it on the emulator. python3 run.py > run.out
import os,sys,random,statistics as st,multiprocessing as mp
os.environ['WS']='1'
import build as b,firmware
R=random.Random(1); words=lambda n:[R.randbytes(32) for _ in range(4)]+[R.randbytes(128 if n[:5]=='shake' else 64)]
M=lambda x:'%.1f'%(x/1e6); kB=lambda x:'%.1f'%(x/1e3); N=int(os.environ.get('RUNS',16)); NAMES=('shake','blake','blake-short')
flip=lambda x,i:x[:i]+bytes([x[i]^1<<R.randrange(8)])+x[i+1:]
print('Host library against the reference prover and the verifier')
for n in NAMES:
  H=b.Host(n); C=b.Host(n,1); q=[words(n) for _ in range(3)]; id=R.randbytes(80); r=[H.sign(*x,id) for x in q]; (seed,msg,no,im,aux),p=q[0],r[0]
  bad=[b.verify(n,msg,aux,flip(p,R.randrange(len(p)))) for _ in range(40)]+[b.verify(n,flip(msg,0),aux,p)]+[b.verify(n,msg,flip(aux,i),p) for i in range(64,len(aux),32)]
  print(n,len(p),'bytes; equal',sum(x==b.reference(n,*y,id) for x,y in zip(r,q)),'of 3; accepted',sum(b.verify(n,y[1],y[4],x) is True for x,y in zip(r,q)),'of 3; self-checking form equal',C.sign(*q[0],id)==p,
    '; changed bytes, message, start or label accepted',sum(map(bool,bad)),'of',len(bad))
k={l[:9].strip():bytes.fromhex(l[9:].strip()) for l in open(b.HERE+'/../../../shared/key-proof/keys.out')}; v=[bytes.fromhex(x) for x in open(b.HERE+'/../../../shared/key-proof/vectors.txt').readline().split()]
print('first vector of shared/key-proof equal',b.Host('blake').sign(k['sigma'],v[3],k['noise'],k['code'],v[2]+v[6],k['chain']+bytes(8)+b'\1'+bytes(7)+k['label'])==v[7]+v[8])
def one(a): e,mode,q=a; o=b.kit.em.run(e,b.kit.request(mode,*q)); return {k:o[k] for k in('marks','cnt','flash','ram','stack','waits','fn','trace')},o['out'][:o['cnt'][1]]
def mean(n,c,replies):   # cycles are linear in the nonces tried: the line through the runs, at the expected number of tries
  d,t,w,m,rho,gq,gx=b.tables.select(n)[2]; lr=(w-1).bit_length(); S=[(t+m+rho,3+gx)]+[(2,1+gx)]*23+[(1,gx)]*7+[(2,1+gx)]*lr+[(3,2+gx),(t+1+m,gq)]; x=[]
  for r in replies:
    at=64; x.append(0)
    for k,_ in S: at+=16*k+4; x[-1]+=1+int.from_bytes(r[at-4:at],'little')
  a,e=st.linear_regression(x,c); return a*sum(2**g for _,g in S)+e
def line(n,t,c,replies,w,ram,flash,ok): u=mean(n,c,replies); name=n.split('-134')[0]+t; print('%-40s %6s %6s %6s | %6s %6s | %5s %5s | %d of %d'%(name,M(u),M(min(c)),M(max(c)),M(u*w[0]),M(u*w[1]),kB(ram),kB(flash),ok,len(c)))
head=lambda t:print('\n%-40s %6s %6s %6s | %6s %6s | %5s %5s | equal or accepted'%(t,'mean','least','most','flash1','flash2','RAM','flash'))
pool=mp.Pool(4); head('Signer alone: millions of cycles, kB'); parts={}
for n in NAMES:
  H=b.Host(n); q=[words(n) for _ in range(N)]; want=[H.sign(*x) for x in q]
  for ck,mode,t in ((0,1,''),(0,2,', known answer'),(1,1,', self-checking'),(1,2,', self-checking, known answer')):
    e=b.device(n,ck); r=pool.map(one,[(e,mode,x) for x in q]); o=r[0][0]
    line(n,t,[dict(x['marks'])[98] for x,_ in r],want,o['waits'],o['ram']+max(x['stack'] for x,_ in r),o['flash'],sum(y==z for (_,y),z in zip(r,want)))
    if not t: parts[n]={f:st.mean(x['fn'].get(f,0) for x,_ in r) for f in o['fn']}
n='shake-134'; H=b.Host(n); q=[words(n) for _ in range(N)]; r=(lambda e:pool.map(one,[(e,1,x) for x in q]))(b.device(n)); o=r[0][0]
line(n,', round error 2^-134',[dict(x['marks'])[98] for x,_ in r],[y for _,y in r],o['waits'],o['ram']+o['stack'],o['flash'],sum(y==H.sign(*x) and b.verify(n,x[1],x[4],y) is True for (_,y),x in zip(r,q)))
def whole(a): r=W.sign(a,bytes([a+1])*32); return {k:r[k] for k in('at','cnt','flash','ram','waits','ok','reply')}
head('Whole firmware, default payment')
for n,ck,fl,ram,t in (('shake',0,'-DSIGNER_TESTS',19000,', no image or signer test'),('shake',0,'',19000,''),('shake',1,'',19000,', self-checking'),('blake',0,'-DSIGNER_TESTS',16384,', no image or signer test'),('blake',0,'',16384,''),('blake',1,'',17000,', self-checking'),('blake-short',0,'',18000,'')):
  W=firmware.Wallet(n,ck,'-DMEASURE '+fl,ram); r=mp.Pool(4).map(whole,range(N)); o=r[0]
  board=firmware.shell.symbols(W.elf); line(n,t,[x['at'][99] for x in r],[x['reply'] for x in r],o['waits'],board['_bss_end']-board['_ram']+max(x['cnt'][2] for x in r),o['flash'],sum(x['ok'] is True for x in r))
print('\nWhere the cycles go, signer alone')
for n in NAMES:
  g={'hash':('kfo','is','ul','il','b3_compress','b3_short'),'field products':('mul','mad','sqr'),'columns':('planes','polys','columns','twiddle','blocks'),'sums over bits':('scatter','gather')}; p=parts[n]
  print(n,', '.join('%s %s'%(k,M(sum(p.get(f,0) for f in v))) for k,v in g.items()),', rest',M(sum(p.values())-sum(p.get(f,0) for v in g.values() for f in v)))
print('\nHash calls of the format in one key proof, mean of 200')
for n in NAMES: print(n,', '.join('%s %d'%(t,st.mean(H.calls(*words(n)) for _ in range(200))) for t,H in (('plain',b.Host(n)),('self-checking',b.Host(n,1)))))
os.environ['TR']='1'; print('\nAddresses and branches on fixed challenges, four keys')
for n in NAMES[:2]: e=b.device(n,1,'-DFIXED=1','t'); print(n,len({one((e,1,words(n)))[0]['trace'][-1][1] for _ in range(4)}),'trace')
print('\nA false witness on the reference prover: the check that refuses it')
for n in NAMES:
  fmt,prog,sh,cid=b.tables.select(n); P=b.prove; a,al,msg,v,psi=R.randbytes(64),*(R.randbytes(32) for _ in range(4)); v,psi=v*(n=='shake'),psi*(n=='shake'); u=P.blind(al,P.keymap(a),v); x=P.inputs(a,al); r=[]
  for i in (0,40,64*8+33): y=list(x); y[i//64]^=1<<i%64; r.append(str(b.verify(n,msg,al+al+v+psi,u+P.prove(fmt,prog,sh,cid,v+u,msg,psi,y,lambda i:random.Random(i).randbytes(168)))))
  print(n,'secret, blinding word, key:',*r)
W=firmware.Wallet('blake',1,'-DMEASURE',17000); s=firmware.shell.symbols(W.elf); print('\nRAM during the known-answer test, whole firmware, blake, self-checking:',s['_bss_end']-s['_ram']+W.sign(0)['cnt'][0],'bytes')
print('zero noise refused:',W.sign(0,bytes(32))['code']==190)
