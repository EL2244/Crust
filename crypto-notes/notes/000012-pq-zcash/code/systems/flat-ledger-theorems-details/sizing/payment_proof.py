#!/usr/bin/env python3
# Parameters, round errors and sizes of the six-round wallet proof (S1), and the bound on supply integrity for ideal oracles.
# Decoding bounds: U = unique decoding (Ben-Sasson et al., ePrint 2020/654), C = the cube-root bound. beta is the number of row blocks.
# The figure s is a time estimate in seconds, linear in beta. The lines 'SHAKE256' and 'no signature' take beta and the signature's bytes as inputs.
# The lines 'level' use the fourth error of the padded layout in flat-ledger-theorems/payment-proof (m_3 = 128, 118.7 bits), which is above that of every K.
from math import log2,ceil,sqrt,lgamma,log
K0=1664;q=128
LOSS=sqrt(2)      # the work factor for collisions on s bits is 2^(s/2)/LOSS
def eps0(eps,b,d,om,l,kap,rd,T,ln=38,types=2**10):
    "Bound on supply integrity at Q = T. Collisions on s bits of the hash: L = work factor 2^(s/2)/sqrt 2; C = probability n^2/2^(s+1) at every work n, with 2^ln proofs"
    O=T*T*2.0**-256;lv=lambda n:2**min(n/2,255.5)/LOSS;Ws=lv(8*om) if rd=='L' else 2**(4*om)*2*sqrt(2)/3
    v=T*2.0**-kap+4.25*O+(T/lv(254) if rd=='L' else T*T*2.0**-255)+2*T/Ws;m=y=0
    for i,e in enumerate(eps):
        m=max(m,T*2.0**-b[i]*(2**-e+(T*(l+1)/Ws if i==0 else 0)+(T/lv(8*d[i]) if rd=='L' else 0)))
        y+=T*2.0**(ln-b[i])*4*T*(T*(2.0**(-8*d[i]-1)+2.0**-513));v+=types*T/lv(8*d[i]) if rd=='L' else 0
    return v+m+(sqrt(y) if rd=='C' else 0)
def bits(*a,s0=.5):
    lo,hi=40,130
    for _ in range(30):
        z=(lo+hi)/2;lo,hi=(lo,z) if eps0(*a,2.0**z)>s0 else (z,hi)
    return int(lo*100)/100
def six(beta,n,mu,t,reg='U',A=None,sig=17088,m2=None):
    "From 32 row blocks on, the grid is regrouped to m_2 = 64 or 128, unless m2 is given; S1's grid has m_2 = 32"
    k=mu*K0;l=t*mu*(65536//(t*mu));s=7 if reg=='U' else 8
    m2=m2 or (32 if beta<32 else 64 if beta<64 else 128);ms=[64,m2,ceil(128*beta/m2)+1];D=sum(m-1 for m in ms);L=1
    if reg=='U': A=(l+k+1)//2;E=l
    else:
        ka=(A/l)**3;eta=ka-(k-1)/l
        if eta<=0 or 1-A/l<=(1-(k-1)/l)/3: return None
        E=l*(1-sqrt(ka))/eta+2/(eta*(ka**(1/3)-sqrt(ka)));L=l*(A-k+1)//(A*A-l*(k-1))
    assert A>=k+128*mu and ceil(t/mu)<=62 and t<=K0-128 and D<=K0
    M=beta*8192//(16*mu)+ceil(2175/(16*(mu-1)))+2;col=2*(M+s)+32;dep=ceil(log2(l//t));P=[16*(5*(m-1)+1) for m in ms]
    w=[32+sig+64*(2*n+1)+32*(n+1),2*s*k+P[0],P[1],P[2],16*(K0+D),2*(k+128*mu)]
    body=sum(w)+24+t*(col+64*dep);calls=ceil((w[0]+64*t+8)/136)+sum(ceil((x+72)/136) for x in w[1:])+t*(ceil((col+8)/136)+dep)+2*n+1
    eps=[-log2(E/(2.0**(16*s)-1)+L*8*2.0**-q)]+[q-log2(5*(m-1)) for m in ms]+[q-log2(K0),t*log2(l/(A-1))]
    return dict(KB=round(body/1e3),calls=calls,mu=mu,t=t,l=l,k=k,A=A,M=M,ms=ms,D=D,L=L,lgE=round(log2(E),1),eps=eps,alpha=2*s*M,MB=round(col*l/1e6))
def best(beta,n,need,reg='U',e1=96,sig=17088):
    o=[]
    for mu in (4,8,16):
        for t in range(40,400):
            if ceil(t/mu)>62: break
            l=t*mu*(65536//(t*mu));x=six(beta,n,mu,t,reg,int(l*2**(-need/t))+1,sig)
            if x and x['eps'][5]>=need and x['eps'][0]>=e1-.01: o.append(x);break
    return min(o,key=lambda x:x['KB'])
def laid(beta,M3): return 17536+14*13312+16*(316+156+5*(M3-1)+1+1664+94+M3-1)+2*14336+24+128*(90+128*beta+576)
r=lambda e:[round(x,2) for x in e]
if __name__=='__main__':
    for nm,t,b,d,om,kap in(('112',128,[19,18,18,18,18,20],52,57,116),('100',112,[18]*5+[20],46,51,104)):
        for be in(17,21,29): x=six(be,2,8,t);print(nm,be,{k:(r(v) if k=='eps' else v) for k,v in x.items()})
        x['eps'][3]=min(x['eps'][3],q-log2(5*127));a=(x['eps'],b,[d]*6,om,x['l'],kap)
        print(' level',6*d,bits(*a,'L'),bits(*a,'L',s0=2**-20),'om-1',bits(*a[:3],om-1,*a[4:],'L'),'twice',bits(*a,'L',s0=.25),'d+1',bits(a[0],b,[d+1]*6,*a[3:],'L'),'same set on the quadratic collision bound',bits(*a,'C'),bits(*a,'C',s0=2**-20))
        LOSS=2;print(' with work factor 2^(s/2-1)',bits(*a,'L'));LOSS=sqrt(2)
        for dd in range(36,d):
            c=(x['eps'],b,[dd]*6,om,x['l'],kap,'C')
            if bits(*c)>=int(nm): print(' quadratic collision bound',dd,6*dd,bits(*c),bits(*c,s0=2**-20));break
        print(' tries',sum(2**i for i in b))
    print('padded layout, fourth error',round(q-log2(5*127),2))
    print('padded layout, KB',[round(laid(*a)/1e3) for a in((15,64),(17,128),(21,128),(29,128))])
    for be in(17,21,29):
        x=best(be,2,93.6,'C',97);print('cube-root radius',be,{k:(r(v) if k=='eps' else v) for k,v in x.items()},bits(x['eps'],[18]*5+[20],[52]*6,57,x['l'],116,'L'))
    for n,ex in((2,0),(4,0),(8,1),(16,1)):
        for K in(128,256,512):
            be=13+ex+n*K//64;x=best(be,n,93.8);print('class',n,K,'beta',be,x['KB'],x['calls'],'mu',x['mu'],'t',x['t'],'ms',x['ms'],'MB',x['MB'],'s',round(.021*be+.13,2),bits(x['eps'],[19,18,18,18,18,20],[52]*6,57,x['l'],116,'L'),'body on chain',28+57*n+39+32*n*(1+4607/32768))
    for n,ex in((4,0),(8,1),(16,1)): print('class',n,'at mu 8, t 128, m_2 32: KB at K = 128, 256, 512',[six(13+ex+n*K//64,n,8,128,m2=32)['KB'] for K in(128,256,512)])
    for n,ex in((4,0),(8,1),(16,1)): print('class',n,'at mu 8, t 128, m_2 32: bits at 1/2 and 2^-20, K = 128, 256, 512',[[bits(x['eps'],[19,18,18,18,18,20],[52]*6,57,x['l'],116,'L',s0=s) for s in(.5,2**-20)] for x in(six(13+ex+n*K//64,n,8,128,m2=32) for K in(128,256,512))])
    for nm,bs,sg in(('SHAKE256',(21,29,45),17088),('no signature',(5,9,17),0)): print(nm,[(x['KB'],x['calls'],x['mu']) for x in(best(b,2,93.8,sig=sg) for b in bs)])
    lC=lambda n,k:(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
    for nm,mu,t,rho,A,st,d,om,kap in(('seven 112',4,36,1024,10237,8*10+28*11,52,57,116),('seven 100',4,31,1008,10360,30*11+12,46,51,104)):
        k=mu*K0;R=rho-1;th=max(A,k+128*mu+R)-1;assert A>=k+3*R and ceil(t/mu)+52<=64
        e=[rho*(32-log2(3))-lC(65536,k+2*R+1)+lC(A-rho,k+R),125,q-log2(315),q-log2(155),q-log2(580),q-log2(K0+16*R),st-t*log2(th/t)];a=(e,[18]*6+[20],[d]*7,om,65536,kap)
        print(nm,r(e),7*d,bits(*a,'L'),bits(*a,'L',s0=2**-20),[(dd,7*dd,bits(e,a[1],[dd]*7,om,65536,kap,'C')) for dd in range(d-8,d-3)])
