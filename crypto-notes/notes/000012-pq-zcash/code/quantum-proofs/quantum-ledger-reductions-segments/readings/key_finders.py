#!/usr/bin/env python3
# Collision finders of the searched key on a random function: terms, times and least bytes. Ideal-model readings.
from math import *
lg=log2;P=lambda x:2.0**max(min(x,1000),-1070)
col=lambda t,s:4/3*P(3*lg(t)-s)
def lev(ln,lam,om,wide=512):   # (term, lg time) on cm, on hidden pairs, on two keys; 2^ln transactions of two inputs
    n=P(ln);tK=pi/2*P(lam/2);f=lambda c,t,s:(c*col(t,s),lg(t))
    return f(4*n,2*tK,om),min(f(n*n/2,2*tK,wide),f(4*sqrt(n),2.5*sqrt(n)*tK,wide)),f(16*n,2*tK,wide)
def unsalt(ln,lam,s):   # no salt: g random keys cost <= 2(sqrt n - sqrt(n-g)) tK and hold a given pair with chance g(g-1)/n(n-1)
    n=P(ln);tK=pi/2*P(lam/2)
    return min((n*n/(g*(g-1))*col(2*g/(sqrt(n)+sqrt(n-g))*tK,s),lg(2*g/(sqrt(n)+sqrt(n-g))*tK)) for g in[P(i/4) for i in range(4,4*ln+1)])
r=lambda x:(round(lg(x[0]),1),round(x[1],1))
print('lg of the weights 4N, N^2/2 and 16N at N = 2^38:',lg(4*P(38)),lg(P(76)/2),lg(16*P(38)),'; lg of the depth of one search: %.2f'%lg(pi/2*P(128)))
print('lg transactions, key bits (262: eight units a call), cm bits: (lg term, lg time) on cm, pairs, two keys')
for ln in(34,38):
    for lam,om in((256,456),(256,480),(256,511),(262,456),(262,480)): print(ln,lam,om,[r(x) for x in lev(ln,lam,om)])
for ln in(34,38):
    n=P(ln);tK=pi/2*P(128)
    print(ln,'no salt: cm, pairs',r(unsalt(ln,256,456)),r(unsalt(ln,256,512)))
    for sh in(5,10,20):
        f=lambda g:next(b for b in range(30,90) if g(8*b)<=P(-sh))
        print(ln,'least bytes for 2^-%d: cm, pairs, two keys'%sh,f(lambda s:lev(ln,256,s)[0][0]),f(lambda s:lev(ln,256,456,s)[1][0]),f(lambda s:lev(ln,256,456,s)[2][0]))
    print(ln,'lg time when amplified: cm, pairs, two keys, entry',[round(lg(t),1) for t in(2*sqrt(3*4*n/16)*2*tK,2*sqrt(3*4*sqrt(n)/16)*2.5*sqrt(n)*tK,2*sqrt(3*n)*2*tK,2*sqrt(3*n/64)*tK)])
# amplification by m turns drawn at random: a(1-1.1a) min(1, c s) <= mean success <= a c s for a = (4m^2-1)/3c <= 1/4
w=9
for m in list(range(1,40))+[100,333]:
    for a in(.25,.2,.1,1/16,.01):
        c=(4*m*m-1)/3/a
        for i in range(1,1500):
            th=pi/2*(i/1500)**2;sg=sin(th)**2;sv=sum(sin((2*j+1)*th)**2 for j in range(m))/m
            assert sv<=a*c*sg*(1+1e-9);w=min(w,sv/(a*(1-1.1*a)*min(1,c*sg)))
print('amplification: least ratio to the lower bound %.4f'%w)
for n,g in((10,2),(100,100),(10**6,10**3)): assert sum(j**-.5 for j in range(n-g+1,n+1))<=2*(sqrt(n)-sqrt(n-g))
