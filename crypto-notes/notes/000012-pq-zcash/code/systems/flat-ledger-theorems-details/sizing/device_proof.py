#!/usr/bin/env python3
# Sizes and the bound on theft when the device proves knowledge of its secret instead of signing (S5). Class 2, K = 128, 256, 512.
# On-chain bytes are the version, the stubs, and a share of a block proof of 1,024 slots for 910 payments, from the model in block_proof.py.
from math import log2,ceil,sqrt
from payment_proof import six,eps0
import seven_round_proof as rows
import block_proof as S
lv=lambda n:2**min(n/2,255.5)/sqrt(2)   # work factor for collisions on n bits
def two(t,st=16,k0=256,R=150,J=3):
    "The two-round approval proof: t strata of st points, R polynomials that hold k0 bits each, J+2 masks. hash counts the calls that build the tree"
    n=t*st;k=k0+t;kp=k+J*k0;A=max((n+k+1)//2,kp);assert kp>=2*k+k0-2
    col=2*R+16*(J+2)+32;dep=ceil(log2(st));body=96+8+16*(k+kp)+t*(col+64*dep)
    calls=ceil((104+64*t)/136)+ceil((72+16*(k+kp))/136)+t*(ceil((col+8)/136)+dep)
    return dict(n=n,k=k,kp=kp,A=A,col=col,KB=round(body/1e3,1),calls=calls,nodes=t*dep,eps=[-log2(n/2**128+5/2**128),t*log2(n/(A-1))],hash=n*(ceil((col+8)/136)+1.25))
def ap(e,b,d,l,T):
    "The approval proof's leading terms in Theorem A', from round errors e, grinding bits b, digest bytes d and length l, with prf = 1.5 T^2 2^-256"
    return max(T*2.0**-b[i]*(2**-e[i]+T/lv(8*d[i])+(T*(l+1)/lv(8*62) if i==0 else 0)) for i in range(len(e)))+T*T*2.0**-256*(2.25+3*1.5+2)+T*T*2.0**(2-8*d[0])
def bits(p,a,s0=.5,U=1):
    "Work at which the bound on theft reaches s0, rounded down. U multiplies the approval proof's terms (adaptive revealing); a=None takes one victim's signature, euf = T 2^-128"
    lo,hi=40,130
    for _ in range(30):
        z=(lo+hi)/2;T=2.0**z;lo,hi=(lo,z) if eps0(*p,T)+(U*ap(*a,T) if a else T*2.0**-128)>s0 else (z,hi)
    return int(lo*100)/100
def chain(reg,stub,calls,nodes,n=1024):
    proof=S.front(n,calls,50*calls,12,(4000,4000))+[y for y in S.commit(reg,S.table(calls,nodes)*n,116,32) if y[0]<=.5*calls*S.LAY*n+300][-1][1]
    return round(254+stub+proof/910)
if __name__=='__main__':
    a=two(144);print('two-round approval proof',a);A=(a['eps'],[6,8],[56,56],a['n'])
    print('last round after grinding, bits',int((A[0][1]+A[1][1])*100)/100)
    print('products in the block proof: of two views',144*150,'; with a public word',144*(a['k']+a['kp']+150+4+3*150)+512)
    # The four-round proof of end-to-end-theorem: kB, stub bytes, and an estimate of the hash calls and node calls of its Check (25 columns, paths of 8 nodes).
    KB4,STUB4,CALLS4,NODES4=27,4*56,330,200
    for K in(128,256,512):
        be=1+2*K//64;s=six(be+12,2,8,128);x=six(be,2,8,128,'U',None,64);p=(x['eps'],[19,18,18,18,18,20],[52]*6,57,x['l'],116,'L')
        s7=rows.shape(128*(be+12),2,114,(4,));x7=rows.shape(128*be,2,114,(4,),480)
        print('K',K)
        print(' signature, unique decoding: upload kB',s['KB'],'on-chain bytes',chain('U',312,s['calls'],1279))
        print(' two-round approval: upload kB',round(x['KB']+a['KB']),'on-chain bytes',chain('U',312+112,x['calls']+a['calls'],1279+a['nodes']),'theft bits at 1/2',bits(p,A),'at 2^-20',bits(p,A,2**-20))
        ps=(s['eps'],*p[1:4],s['l'],*p[5:])
        print('  theft bits with a signature, one victim: at 1/2',bits(ps,None),'at 2^-20',bits(ps,None,2**-20))
        print('  theft bits at 1/2, adaptive revealing without secret bytes, U = 2^10, 2^20, 2^30:',*[bits(p,A,U=2**u) for u in (10,20,30)])
        print(' signature, polynomial multipliers: upload kB',round(s7[0]/1e3),'on-chain bytes',chain('O',364,s7[1],388))
        print(' four-round approval: upload kB',round(x7[0]/1e3+KB4),'on-chain bytes',chain('O',364+STUB4,x7[1]+CALLS4,388+NODES4),flush=True)
