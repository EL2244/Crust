# Closing shapes: folded claims (control), one side proof for both children, one for each (calls rounded from model.out, rate 2^-8); then dearer side proofs (the first two in the ranges of variants.out).
from model import *
def close(reg,need,d,lo,hi):
    res=[]
    for B in range(lo,hi,64):
        for x in main(B,reg,(d,)):
            if need(x[0])+(64 if x[4][1]<=64 else 128)<=B: res.append((x[1]*8+32,x[2],B,x[0],x[4],x[5]))
    p=par(res,lambda x:x[1])
    for x in p[:16:3]: print('   wire',x[0],'x%.2f'%(x[0]/base[reg][1]),'time x%.2f'%(x[1]/base[reg][0]),'B',x[2],'child',x[3],x[4],x[5])
for reg,d,a2,a1,lo in (('L',13,1485,1070,3700),('P',13,1795,1320,5000),('K',14,2070,1585,6000)):
    print(reg,'control: folded'); close(reg,lambda c:2*(c+20)+125+135,d,lo,lo+1500)
    print(reg,'side proof, joint'); close(reg,lambda c:2*(c+4)+a2+195,d,lo,lo+4000)
    print(reg,'side proofs, apart'); close(reg,lambda c:2*(c+4+a1)+140,d,lo,lo+5000)
for nm,a in (('logup*',3000),('spark',4800),('side proof, 1750 calls',1750)):
    print(nm); close('L',lambda c:2*(c+4)+a+195,13,5000,11000)
