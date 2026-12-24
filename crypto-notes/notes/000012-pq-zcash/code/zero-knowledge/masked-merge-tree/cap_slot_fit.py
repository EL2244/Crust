# Hash calls that a one-slot node needs to check a cap (Section 9), with one side round (S) or all nine (W), and one sum or eight.
# A slot has room for 64j calls: 1,984 at j = 31, 2,240 at j = 35.
from math import ceil
def calls(g,t,port,side,m3,sheaf=0,pc=0):
    s=lambda lanes:lanes//17+1; cb=ceil((144+2*g)/136)
    ms=[4+1280,4+632,4+312,4+2*(5*(m3-1)+1),4+2*1624+2*(94+m3-1),4+1752]+[4+2*w for w in side]   # messages, in lanes of 8 bytes
    return t*(cb+10)+s(16+port//8)+s(512+2*pc)+sum(map(s,ms))+len(ms)+ceil(t/8)+sheaf
print('groups',[calls(g,40,384,[],m,21,7) for g,m in((377,21),(741,37),(1469,69))])
Nf=lambda n:min(ceil(2*n/3)+8,ceil(n/2)+170)
for n,t in((16,42),(75,42),(128,42),(192,42),(300,42),(384,44),(600,44),(910,44)):
  N=Nf(n); o=[]
  for form in 'S','W':
    for ka in 1,8:
      E=2*(n+N)+(5+16*ka)*N; nd=54+12*(ka>1)
      if form=='W':
        D=ceil((2*n+2*N+5)**.5);D0=ceil((4*N+5)**.5);sd=[466+14*(ka>1)+2*D0-2,114+2*D0-2,384,486,252,252,2*D-2,2*D-2]; r=(n+N)*.75+N/3+nd*N+8.25*n
      else:
        sd=[2*(4*N+9)-2]; r=(n+N)*(ceil((4*N+4)/448)+.5)+(nd+ceil((12*(520+128*ka)+192)/512))*N+25*n
      r+=sum(sd)*128/1600+E/34+8030+12*(ka>1); g=r/64; m3=4*ceil(g/104)+1
      o.append((form,ka,round(r),calls(g,t,E+64,sd,m3),'port words',(E+64)//16,'k2',13*ceil((1975+(13+3*(ka>1))*N+(2 if form=='W' else 6)*n+E/136)/64)))
  print(n,N,o)
