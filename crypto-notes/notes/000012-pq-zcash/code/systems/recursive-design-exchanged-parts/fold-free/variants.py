# Other ways to check the matrices: inside the proof, by a prover-made oracle; block proof sizes. key: bytes of the key openings.
from model import *
def close(reg,need,ds=(13,14),hi=12289,lo=4096,show=6,**kw):
    res=[]
    for B in range(lo,hi,128):
        for x in main(B,reg,ds,**kw):
            if need(x[0])+(64 if x[4][1]<=64 else 128)<=B: res.append((x[1]*8,x[2],B,x[0],x[3]*8,x[4],x[5]))
    p=par(res,lambda x:x[1]); st=max(1,len(p)//show)
    for x in p[::st]: print('   wire',x[0],'x%.2f'%(x[0]/base[reg][1]),'key',x[4],'time x%.2f'%(x[1]/base[reg][0]),'B',x[2],'child',x[3],x[5],x[6])
print('side proof K, three depths'); close('K',lambda c:2*c+6+2070+185,(13,14,15),lo=7000,show=9)
for reg in 'LPK':
    NW=base[reg][2]*1.1
    print('integrated',reg); close(reg,lambda c:2*c+14+185,(13,14),key=NW,xmsg=(155,1000),lo=5000,show=4)
# prover-made oracle inside the side proof (logup*, Spark): words, key words a child, GKR calls, all estimated
for nm,pw,kw,gk in (('logup*',2*200e3,1.0e6,460),('spark',2*2.4e6,2.2e6,480)):
  for reg in 'LPK':
    best=[]
    for k0 in (8192,16384,32768,65536):
      for d in range(10,15):
        t=tq(k0,d,18,{'L':'J','P':'O','K':'K'}[reg])
        if not t: continue
        th=ceil(114/7); dh=ceil(log2(k0*128/th))
        for x in par(tail(k0,reg,(16,18),13),lambda x:x[2]):
            lw=ceil(pw/k0); best.append((t*(C(lw+1)+d)+2*(th*(C(kw/k0)+dh)+5)+x[0]+gk+40,co[1]*(t<<d)*lw/1e7+co[1]*x[2]/1e7,(k0,d,t,lw)))
    p=par(best,lambda x:x[1]); print(nm,reg,[(x[0],round(x[1],2),x[2]) for x in p if x[1]<1.6][::4][:6])
# block proof (unmasked): bytes at a fixed level-0 depth
for reg,Bs,d in (('L',(1984,2112,3200),14),('K',(3264,3584,5120),14)):
  for B in Bs:
    k0=4*B;b=ceil(log2(B));t=tq(k0,d,21,{'L':'J','K':'K'}[reg]); o=[(4+189+18+192+6*(b+8+8+6)+t*(52+4*d)+x[1],T(B,t<<d,x[2],x[3]+2**21,53),x[4]) for x in tail(k0,reg,(18,20),14 if reg=='L' else 12)]
    print('block',reg,B,t,[(x[0]*8,round(x[1],2),x[2]) for x in par(o,lambda x:x[1])][:7:2])
for B in (2672,2880,4096):
    k0=4*B;b=ceil(log2(B));t=tq(k0,17,22,'J'); o=[(4+189+18+192+6*(b+8+8+6)+(t+1)*(50+68)+x[1],x[4]) for x in tail(k0,'P',(20,),16) if x[2]<55e6]
    print('block P',B,t+1,min(o,key=lambda x:x[0])[0]*8)
