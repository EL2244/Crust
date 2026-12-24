# the model on the formats with tb = 1: bytes, cycles, leaf bytes, calls, tries, bits of the test round (G) and of the opening round (J)
import sys;sys.argv=sys.argv[:1]
import model
from multiprocessing import Pool
def f(a):
    rel,md,N,ht,k,r,l,caps=a;model.NS=30000;model.KS=[k];model.CAP=caps;o=model.lev;z=[[0]*(ht+1)];model.lev=lambda N,h,x:o(N,h,x) if x==l else z
    return '\n'.join(rel+str(x) for x in model.rows(rel,md,[(N,ht)]) if x[2][8]==l and x[2][3]==4+4*(caps[0]==396) and x[2][5]==r)
A=[]
for x in open('../reference/formats.txt'):
    t=list(map(int,x.split()))
    if t[6]:A.append(('S' if t[0]==1 else 'P5',{0:0,3:1,4:-1,6:2}[t[7]],t[2],t[3],t[4],t[7],t[10],(t[13],)))
print('\n'.join(Pool(maxtasksperchild=1).map(f,A,1)))
