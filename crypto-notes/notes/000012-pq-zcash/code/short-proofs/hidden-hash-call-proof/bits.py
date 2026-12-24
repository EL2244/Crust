# Soundness bits of the commitment rounds, after grinding, for each line of shapes.txt.
# "pin" is the error of Lemma 1, A = k+2r+1 its least threshold, and B = k_2+r the bound of Lemma 6.
# The threshold A* occurs only in the analysis. We take the least one that maximizes the weaker of "pin" and "queries".
from math import lgamma,log,log2
import os
def lc(n,k): return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2) if 0<=k<=n else -1e9
for L in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'shapes.txt')):
    a=L.split();nm=a[0]
    R4,G,J,C,n,t,s,rho,g,mu,T,xc,g64,GB,lv=map(int,a[1:])
    NB=(lv*8*G if lv else 8*G*27*R4)//GB;kd=NB+xc;k=(kd+t+16)&~15;r=rho-1;A=k+2*r+1;B=k+8*mu-1+r
    best=None
    for As in range(A,n):
        e=lc(n,A)-16*s*rho-lc(As-rho,k+r); q=lc(max(As,B)-1,t)-lc(n,t)-g
        v=min(-e,-q)
        if not best or v>best[0]: best=(v,As,-e,-q)
    print(nm,'n',n,'kd',kd,'k',k,'A',A,'B',B,'A*',best[1],'pin %.1f t %.1f zeta %.1f queries %.2f'%(best[2],128-6+g64,136-log2(r+k/mu-1),best[3]))
