# scalar steps of the decider on the flat energy: min(1,y s)(1-a/u)_+ >= min(1,u)-a for u=N s, y>=N; no-key clause
import random
random.seed(1);w=9;b=0
for _ in range(10**6):
  N=10**random.uniform(0,6);y=N*10**random.uniform(0,4);s=10**random.uniform(-12,0);u=N*s;a=10**random.uniform(-8,1);g=min(1,y*s)*max(0,1-a/u);w=min(w,g-(min(1,u)-a))
  ph=min(g*(1+random.random()),.999999)
  if g<=ph: b+=u>a/(1-ph)+N*ph/y+1e-9*u
print("least slack",w,"no-key failures",b)
