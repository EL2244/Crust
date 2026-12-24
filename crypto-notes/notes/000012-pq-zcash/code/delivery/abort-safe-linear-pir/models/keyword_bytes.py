# keyword sessions in MB (assumed load: 4.2 words and 0.84 tags a payment, 6-hour sessions), 16 words and 16 words + 136 tags, clear short masks, bits: up kT 42 + J 3k 16; down (E+T)(18+29/S) + J (E+2) 16; chains over the epoch; key sizes of box/box.h
# the factors 1.15 (on the normal approximation to the overflow of a bin) and 1.4 (on the mean load of a bin) are assumed allowances; the session sizes on the page are those of box/bytes.out
from math import *
B=36
def binfit(N,k,w):
    m=N/B/k; s=sqrt(m); best=None
    for z10 in range(0,50,2):
        z=z10/10; ex=s*(exp(-z*z/2)/sqrt(2*pi)-z*erfc(z/sqrt(2))/2)*1.15; c=3*z*s*B*w/8+ex*k*B*11
        if best is None or c<best[0]: best=(c,ex*k*B*11,1+z*s/m)
    return best
def tab(N,Q,S,k,J,sp):
    T=3*Q+sp; g=binfit(N,k,18+29/S+16*J); E=3*N/k*g[2]; c1=E+B*T; lo=26 if k*T<6e4 else 27
    return k*T*(lo+16)/8+J*3*k*2+c1*18/8+ceil(ceil(c1/2048+.5)/S)*2048*29/8+J*(E+2*B)*2+g[1]
def chk(N,Q,k,Q0):
    E=3*N/B/k*1.4; dom=min(61440,8*(E+3*Q0)); r1=(E+3*(Q+1))/dom
    if r1>.6: return 9e9
    c=ceil(40/-log2(1-(1-r1)*7/8)); return c*(2*k+37*32+(log2(dom*k/2)-4)*32)+1024
f=lambda x:('%.2f'%x).lstrip('0')
for name,car in (('circular',((1,47.6),(2,91.6),(4,179.7))),('levelled',((1,513.0),))):
  cost=lambda tabs,ks,J:min(key*1e3+sum(tab(N,Q,S,k,J,4)+chk(N,Q,k,Q0) for (N,Q,Q0),k in zip(tabs,ks)) for S,key in car)/1e6
  un=lambda tabs:min(key*1e3+sum(min(tab(N,Q,S,k,0,0) for k in range(16,4096,16)) for N,Q in tabs) for S,key in car)/1e6
  for rate in (1,10,30,100,1000):
    W=rate*21600*4.2; Nn=rate*21600*.84
    # bin counts are fixed with the table: cheapest at 24 words, and at 136 tags
    kw=min(range(16,4096,16),key=lambda k:cost([(W,24,17)],[k],2)); kn=min(range(16,1024,16),key=lambda k:cost([(Nn,136,137)],[k],2))
    u1=un([(W,16)]); u2=un([(W,16),(Nn,136)]); a=[cost([(W,16,17)],[kw],J) for J in (0,1,2)]; b=[cost([(W,16,17),(Nn,136,137)],[kw,kn],J) for J in (0,1,2)]
    print(name,rate,kw,kn,'un',f(u1),f(u2),'|',[f(x) for x in a],round(a[2]/u1,2),'|',[f(x) for x in b],round(b[2]/u2,2),'| check kB',round(chk(W,16,kw,17)/1e3),round(chk(Nn,136,kn,137)/1e3))
# surplus words in clear lists, 11 bytes each, 4.2 words an aimed payment (assumed): MB a day
print('one aimed payment a second: clear lists %.1f'%(86400*4.2*11/1e6))
p=61441; c=20
print('c',c,'factor on the bias %.4f'%sum((c/(8*p))**(i/2) for i in range(5)),'lg nu_1 at rate 1/8 %.1f'%(c*log2(1-7/8*7/8+1/p)))
print('lg p^-4 8^-5 %.1f'%log2(p**-4*8**-5))
