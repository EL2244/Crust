# C tries of Amp keep W with W_0 min(1,y s) <= W <= C b y s, W_0 = 1-(1-b')^C
import numpy as np
lo=9;hi=0
for m in list(range(1,40))+[100,400]:
  for b in (.25,.2,.1,.01,1e-4):
    y=(4*m*m-1)/3/b;bp=b*(1-1.1*b);s=np.r_[np.geomspace(1e-12,1,1500),np.linspace(0,1,1501)[1:]];th=np.arcsin(np.sqrt(s));p=sum(np.sin((2*j+1)*th)**2 for j in range(m))/m
    for C in (1,2,8,30):
      W=-np.expm1(C*np.log1p(-np.minimum(p,1-1e-16)));lo=min(lo,(W/((1-(1-bp)**C)*np.minimum(1,y*s))).min());hi=max(hi,(W/(C*b*y*s)).max())
print("least W/(W_0 v) %.4f (>=1), largest W/(C b y s) %.6f (<=1)"%(lo,hi))
