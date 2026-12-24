# grid.py calls hints rows products [seed mode] -> cheapest digit grid of the node layer; env KC = batches, SPG = 1 for multi-block calls
import sys,itertools,os
from math import prod
nb,nh,G,np_=map(int,sys.argv[1:5]); sd=len(sys.argv)>5; ML=16
cost=lambda a:(16 if sd else 32)+8.5*((48*a+127)//168) if int(os.environ.get('SPG',0)) else 32+8.5*max(1,-(-(16*(3*a-3)-(0 if sd else 32))//(8*ML)))+a*.01
best=None; KC=int(os.environ.get('KC',1))
for ai in itertools.chain(*(itertools.combinations_with_replacement(range(3,26),n) for n in (2,3,4))):
    J=prod(ai)
    if not 448<J<760 or ai[0]>21: continue
    for ab in itertools.chain(*(itertools.combinations_with_replacement(range(3,24),n) for n in (3,4,5)[:2+(nb>20000)])):
        N=prod(ab)
        if N<nb or N>1.4*nb or (J-448)*N<np_: continue
        c=sum(map(cost,ai+ab))+N*J/nb/400*3+(J%12!=4)*(np_>20*nb)*9
        if best is None or c<best[0]: best=(c,ai,ab,N)
print('nb=%d nw=%d ai=%s ab=%s deg=%d'%(nb,124+2*-(-nh//nb),','.join(map(str,best[1])),','.join(map(str,best[2])),KC*(3*best[3]+G)+128)+' kc=%d'%KC)
