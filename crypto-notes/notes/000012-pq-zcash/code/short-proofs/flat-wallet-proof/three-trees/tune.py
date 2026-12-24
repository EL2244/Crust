# tune.py shapes.txt : least sample counts p, pA, pB that certify.py accepts
import sys,certify
from multiprocessing import Pool
def f(ln):
    n,s,NS=ln.split(); a,b=s.split(':'); v=[*map(int,a.split(','))]
    for i,k in(4,'pin'),(20,'A'),(21,'B'):
        while certify.errs(v,int(NS))[k]*2**132<=1: v[i]-=1
        v[i]+=1
    return ' '.join([n,','.join(map(str,v))+':'+b,NS])
print(*Pool().map(f,open(sys.argv[1]).readlines()),sep='\n')
