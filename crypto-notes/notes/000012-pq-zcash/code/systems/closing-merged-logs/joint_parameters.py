# Read parameters and largest charges of the joint bound at T = 2^115.9; nodes left by cuts.
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../shared/merge-bound'))
from merge_bound import *
A=six(); T=2.**115.9
def arg(T,D):
    c=[]
    for a0 in ([y/D for y in (.3,.4,.5,.6,.7)] if D else [2.**(-i/2) for i in range(16,24)]):
        for de in ([0] if D else [2.**-9,2.**-8,2.**-7]):
            for x,s in SH: c.append((float(err(T,A,64,a0,de,x,s,8190,64,use=64,Delta=D)),a0,de,x,s))
    return min(c)
a,b=arg(T,0),arg(T,65); print(a,b,'sum',a[0]+2*b[0]+T*2.**-132+T*T*(2.**-257+2.**-256)+T/wf(32))
for lab,par,D in (('all',a,0),('path',b,65)):
    p={}; err(T,A,64,*par[1:],8190,64,use=64,Delta=D,parts=p); print(lab,{k:round(float(v),2) for k,v in p['any two'].items()},round(p['wb'],1),sorted(((round(float(v),3),k) for k,v in p['ch'].items()),reverse=True)[:3])
for p in (.5,.1,.01): print('live',p,'nodes a live payment %.2f'%(sum(4096/2**h*(1-(1-p)**2**h) for h in range(1,13))/(4096*p)))
