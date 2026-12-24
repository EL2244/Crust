# Writes tables.h: packing and unpacking as 64 rows each, and the constants of the linear layers.
# For i < 5 the signer adds up c*[y] over the sixteen entries of a state and raises the sum to the power 2^i, so each c is a 2^i-th root.
import os
from field import *
root=lambda a,i:kf(a,64-i)
def f(y,i): return f(mul(y,y),i-1) if i else y
def cs(i,j):   # an entry of s^(r+1) enters through the inverse of MixColumns
  a=0
  for d in range(4): a^=km(1<<(j&4|j-d&3),IO[mul(N[i],f(IMC[d],i))])
  return root(a,i)
row=lambda n,v:'static const u64 %s={%s};\n'%(n,','.join(hex(x) for x in v))
open(os.path.dirname(os.path.abspath(__file__))+'/tables.h','w').write('// written by tables.py\n'+row('PACK[64]',PACK)+row('UNPACK[64]',UNPACK)
  +row('CS[8][5]',[cs(i,j) for j in range(8) for i in range(5)])+row('CS0[8][5]',[root(km(1<<j,IO[N[i]]),i) for j in range(8) for i in range(5)])
  +row('CT[8][5]',[root(km(1<<j,IO[M[i]]),i) for j in range(8) for i in range(5)]))
