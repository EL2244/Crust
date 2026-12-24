# Checks the firmware against the signer's rules, as far as runs can show them. Prints rules.out.
from rig import *; from reply import *; import random
def tests(r):
  """The pairs (p, q) of the five tests p != r q, from Section B's formulas."""
  e=pad_weights(r); c=[m[3] for m in r['msg']]; u=c[28:32]; Z=[[[emul(e[5*l+k//2],1<<64*(k&1)) for k in range(10)] for l in range(16)]]
  for x in u: Z.append([[a^emul(x,a^b) for a,b in zip(Z[-1][i],Z[-1][i+1])] for i in range(0,len(Z[-1]),2)])
  T=[(Z[b][2*(8>>b+1)][8],Z[b][2*(8>>b+1)][8]^Z[b][2*(8>>b+1)+1][8]) for b in range(4)]; al,am=Z[2][2],[a^b for a,b in zip(*Z[3])]; cr=lambda i:emul(al[i],am[8])^emul(am[i],al[8])
  return T+[(prod([u[2],u[3],Z[4][0][8]]),prod([u[2],1^u[2],cr(7)])^emul(1^u[3],cr(5)))]
for std,t in ((0,23),(1,24)):
  R=random.Random(t); x=[R.randbytes(32) for _ in range(4)]; ak=kernels.keys(std,x[0],x[1])[2]; run=lambda fl:device(firmware(t,std,'-DBUILD_ID=7 '+fl,'r'),*x); d=run(''); r=read(t,std,ak,x[2],d['out'])
  print(('keyed','standard')[std],t); first=2 if std else 1+(t+1)//2
  print('  SR1, A1: the chain absorbs',('key and message, then the cap','the cap, then key and message')[std]+'; rebuilt in that order, all nonces are live:',r['live'])
  k=t+19; mix=lambda i:i if not std else i-8 if i>=32 else i-i//4-1 if i%4 else k+i//4
  masked=[[1]*len(m[0]) for m in r['msg'][:32]]+[[0,0,1,1],[int(mix(i//2)<k) for i in range(2*k+16)]]; n=[]
  for m in masked: step=124 if std else 8; n+=[sum(m[i:i+step]) for i in range(0,len(m)+(not std),step)]
  assert len(n)==len(r['inputs'])-first; print('  SR2, A2: later inputs of the chain',len(n),'| with fewer than two masked words',sum(v<2 for v in n))
  c=run('"-DTRIES(n)=if(test)for(u32\tk=0;k<8;k++)COUNT(k<4?p->w[k]:q->w[k-4])"')['cnt'][:40]; v=[sum(c[4*i+j]<<32*j for j in range(4)) for i in range(10)]
  print('  SR3, A3: the values that the five tests use equal the formulas:',list(zip(v[::2],v[1::2]))==tests(r),'| refusal code (1: gave up) when every challenge is spoiled: u0 in K',run('"-DCHALLENGE(o)=if(test==2)o[2]=o[3]=0"')['cnt'][0],
    'u1 = 0',run('"-DCHALLENGE(o)=if(test==1)wipe(o,16)"')['cnt'][0],'lambda = 0',run('"-DCHALLENGE(o)=if(r==&S_->la)wipe(o,16)"')['cnt'][0],'p = r q, in each test',[run('"-DCHALLENGE(o)=if(r==%s)mul((E*)p,(E*)o,q)"'%s)['cnt'][0] for s in ('S_->u','S_->u+1','S_->u+2','S_->u+3','&S_->la')])
  if std: K=[fixed(s,a,i) for s in (23,24) for a,n in ((0,(0,61,62,63)),(1,range(5)),(2,range(38)),(3,(1,37))) for i in n]; print('  SR4: fixed keys of the two sets',len(K),'distinct',len(set(K)))
  e=firmware(t,std); T=faults.Target(e,request(1,x[0],x[2],x[3],aux=x[1]),procs=JOBS); end=T.sym['etx']; A=[R.randrange(0x08000000,end) for _ in range(40)]+[T.sym['signer_kat']+8,T.sym['KAT'],end-1]
  res=T.run([faults.job(faults.code(0,a,1<<R.randrange(8))) for a in A]); print('  SR5, A5: image',len(T.flash),'bytes, digested',end-0x08000000,'| one bit of the image changed: first chunk unchanged in',sum(q['out'][:512]==T.clean['out'][:512] for q in res),'of',len(A),'| masks come in cells of',32 if std else 64,'bytes'); T.close()
  g=[run('"-DBEFORE=for(u32*p=(u32*)0x2003e000;p<(u32*)0x2003ff00;)*p++=%d;for(u32\ti=0;i<16;i++)block[i]=st[i&7]=tags[i][0]=%d;fill=steps=held=chunks=run=%d&7"'%(v,v,v))['out']==d['out'] for v in (0,-1,0x5a5a1234)]
  print('  no uninitialized reads: reply unchanged under three fillings of the stack and the statics',g)
