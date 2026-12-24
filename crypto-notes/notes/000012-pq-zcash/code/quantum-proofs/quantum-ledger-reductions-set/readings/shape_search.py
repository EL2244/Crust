#!/usr/bin/env python3
# Smallest body for seven rounds on polynomial multipliers at a given error of the last round (two inputs, ports of 728 B).
import os
from math import *
lC=lambda n,j:(lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1))/log(2)
def polys(mu,be): return ceil(512*be/mu)+ceil(2176/(16*(mu-1)))+2
def deg(M,v):   # least total degree of v-variable monomials with exponents below powers of two, at least M of them
  n=ceil(log2(M));return sum(2**(n//v+(i<n%v))-1 for i in range(v))
def mk(mu,s,v,t,w,m,E1=117,bmax=29,c=2):   # c = 2: Lagrange basis, A >= k+2m+1; c = 3: any basis, A >= k+3m
  k=1664*mu;l=t*w;d=deg(polys(mu,bmax),v);lo=max(k+c*m+(c==2),k+128*mu+m);f=lambda A:(m+1)*(16*s-log2(d+1))-lC(l,k+2*m+1)+lC(A-m-1,k+m)
  if lo>=l or f(l)<E1: return None
  a,b=lo-1,l
  while b-a>1: y=(a+b)//2;a,b=(a,y) if f(y)>=E1 else (y,b)
  nd=ceil(log2(w));o=dict(mu=mu,s=s,v=v,d=d,t=t,w=w,l=l,k=k,m=m,A=b,nd=nd,e=[f(b),125,128-log2(315),128-log2(155),128-log2(635),128-log2(1664+16*m),t*log2(l/(b-1))-(w&(w-1)>0)*l*2**-32/log(2)],coins=(m+1)*(v+1)*2*s)
  for be in(17,21,29):
    x=[17536+728,2*s*(k+m),5056,2496,10176,30160,2*(k+128*mu)];col=2*(polys(mu,be)+s)+32;mc=ceil((x[0]+64*t+8)/136)+sum(ceil((y+72)/136) for y in x[1:]);cc=ceil(col/128)
    o[be]=(sum(x)+28+t*(col+64*nd),mc+t*(cc+nd)+17,25*(mc+t*cc+17)-12*t+16*nd*t,l*col/1e6)
  return o
def best(mu,s,v,e7,c=2,be=21):
  r=None
  for t in range(30,90):
    for w in {mu*(65536//mu//t),*(2**j for j in(9,10,11) if t*2**j<=65536)}:
      if w*t<45000 or ceil(t/mu)>61: continue
      for m in range(407,2500 if s>1 else 9000,8):
        o=mk(mu,s,v,t,w,m,c=c)
        if o and o['e'][6]>=e7:
          if r is None or o[be][0]<r[be][0]: r=o
          break
  return r
def job(a): o=best(*a);return a,o and (o['t'],o['w'],o['m'],o['A'],o['d'],[round(x,1) for x in(o['e'][0],o['e'][5],o['e'][6])],[round(o[b][0]/1e3,1) for b in(17,21,29)],o[21][1:3],round(o[21][3]),round(o['coins']/1e3))
if __name__=='__main__':
  from multiprocessing import Pool
  print('set W',{x:mk(8,2,3,62,1024,1679,c=3)[x] for x in('A','d',17,21,29,'coins')})
  print('(mu, s, variables, last error, c): t, stratum, m, A, degree, errors 1, 6, 7, body KB, calls and lanes, MB coded, KB of coins',flush=True)
  with Pool(int(os.environ.get('JOBS',4))) as p:
    for r in p.imap(job,[(mu,s,v,e,c) for e in(108.5,110.5) for mu,s,v,c in((8,2,3,3),(8,2,3,2),(8,2,4,2),(8,2,6,2),(8,2,11,2),(8,1,3,2),(8,1,11,2),(8,3,3,2),(4,2,3,2),(4,3,3,2),(4,4,3,2),(6,2,3,2),(6,3,3,2))]): print(*r,flush=True)
  print('m = 2047, mu = 8, s = 2')
  for v in(3,4):
    for t in range(55,62):
      o=mk(8,2,v,t,8*(8192//t),2047);print(v,o['d'],t,o['w'],o['l'],o['A'],[round(x,2) for x in(o['e'][0],o['e'][5],o['e'][6])],[o[b][:3] for b in(17,21,29)],o['coins'])
