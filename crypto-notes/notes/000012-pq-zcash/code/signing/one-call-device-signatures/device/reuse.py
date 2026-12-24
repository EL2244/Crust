# Reused masks: two builds, or one fault and a replay. Prints reuse.out.
from rig import *; from reply import *; from faults import *; import random
N=5
def found(t,std,x,replies):
  ask,_,ak=kernels.keys(std,x[0],x[1]); return key_from_columns(t,[c for p in replies for c in read(t,std,ak,x[2],p)['open']])==ask
for std,t in ((0,23),(1,24)):
  R=random.Random(t); X=[[R.randbytes(32) for _ in range(4)] for _ in range(N)]; Y=[x[:3]+[R.randbytes(32)] for x in X]; ak=[kernels.keys(std,x[0],x[1])[2] for x in X]
  print(('keyed','standard')[std],t,'keys recovered in',N,'trials')
  other='"-DNONCE(i)=(i^512)"'; part='-DIMAGE="((u32*)KAPPA)" -DIMAGE_END="((u32*)(KAPPA+64))"'
  for name,fl,Z in (('constant identifier, equal rnd','-DBUILD_ID=7',X),('digest of a part of the image that they share, equal rnd',part,X),('firmware digest, equal rnd','',X),('constant identifier, fresh rnd','-DBUILD_ID=7',Y)):
    a,b=firmware(t,std,fl,'a'),firmware(t,std,fl+' '+other,'b'); A,C=[[d['out'] for d in many(e,z)] for e,z in ((a,X),(b,Z))]
    print('  two nonce orders,',name+':',sum(found(t,std,x,p) for x,*p in zip(X,A,C)),'| replies verified',sum(check(std,t,[(k,x[2],p) for k,x,p in zip(ak+ak,X+X,A+C)])),'| of the second order, all nonces least',sum(read(t,std,k,x[2],p)['least'] for k,x,p in zip(ak,X,C)),'of the first',sum(read(t,std,k,x[2],p)['least'] for k,x,p in zip(ak,X,A)))
  T=Bench(t,std,X[0]); (low,_),=T.at('V.low'); at=T.sym['leaf']
  # one bit of the digest of column 8g, flipped when the next leaf is hashed
  def flips(runs,Z): return [r['out'] for r in T.run([job(*[mem(phase(2,r),at,8*g+2,low,1) for r in runs],patch=fresh(z[0],z[2],z[3]),phase=0) for g,z in zip(range(3,99,17),Z)])]
  X=[[x[0],X[0][1],*x[2:]] for x in X]; Y=[x[:3]+[y[3]] for x,y in zip(X,Y)]; clean=flips((),X)
  for name,runs,Z in (('both runs, equal rnd',(0,1),X),('both runs, fresh rnd',(0,1),Y),('run 1, equal rnd',(0,),X),('run 2, equal rnd',(1,),X)):
    F=flips(runs,Z); print('  a digest bit flipped in',name+', and a clean replay:',sum(found(t,std,x,p) for x,*p in zip(X,clean,F)),'| bytes sent',[len(f) for f in F])
  r=T.run([job(patch=(136,R.randbytes(32)),phase=phase(0,0))])[0]; print('  the request overwritten once the first run has begun: reply unchanged',r['out']==T.clean['out']); T.close()
