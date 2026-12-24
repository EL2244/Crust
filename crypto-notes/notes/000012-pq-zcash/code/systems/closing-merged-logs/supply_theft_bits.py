# Supply and theft bits of a ledger whose log of merged proofs is closed by one proof; Q = N* = c = T.
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../shared/merge-bound'))
import merge_bound as bits
from merge_bound import six, wf
base_err=bits.err
CFG=dict(mult=1,extra=lambda T:0)
def err(T,*a,**kw):   # kappa* = c 2^-132 + c^2 2^-257 once; the open bound times mult; extra terms
    return T*2.**-132+T*T*2.**-257+CFG['mult']*base_err(T,*a,**kw)+CFG['extra'](T)
bits.err=err
A=six(); f=lambda b:'%.3f (a0 %.3g, delta %.4f, %s)'%(b[0],b[1],b[2],b[3])
print('log bytes a node',6*64+49,flush=True)
for lab,sig,kw in (('supply, words 64',64,dict(use=64)),('supply, words 62',64,dict(use=62)),('supply, digests 62, words 62',62,dict(use=62)),('supply 2^-20',64,dict(use=64,goal=2.**-20)),('sizes only',64,dict(use=64,h=0)),('Delta 2^13',64,dict(use=64,Delta=2**13)),('Delta 2^26',64,dict(use=64,Delta=2**26)),('Delta 2^46',64,dict(use=64,Delta=2**46)),('words 32',64,dict(use=32))):
    print(lab,f(bits.best(A,sig,**kw)),flush=True)
CFG.update(mult=2,extra=lambda T:2*T/wf(32)+T*T*2.**-256)
for D in (65,4096): print('theft, I=2, depth',D,f(bits.best(A,64,use=64,Delta=D)),'2^-20',f(bits.best(A,64,use=64,Delta=D,goal=2.**-20)),flush=True)
