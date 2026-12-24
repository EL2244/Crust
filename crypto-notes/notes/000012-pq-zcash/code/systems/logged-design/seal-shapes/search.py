#!/usr/bin/env python3
# search.py J [LM] : a seal shape for J hash calls that passes rounds.py at 2^-133, by local search on bytes + LM x model seconds.
# The table has 12.5 words a call, laid out in P parts of g bytes a row. Prints bytes, model seconds and the shape's line of seal_shapes.txt.
import sys; from rounds import *; from functools import lru_cache
lam,DW,NBY=133,48,32;Jc=-(-int(sys.argv[1])//16)*16;hn=Jc//16;l=cl(Jc)
fr=16*(DW+2*l+8*(2*l+22)+7)+3+(1+DW//2+l+8*(l+10)+7+14)*2.54/8   # bytes before the opening: DW discharge words, sumcheck messages, nonces
@lru_cache(None)
def leastn(w,lm,H,t,gq,gf,t3,gz,G):
    k=H<<lm;f=lambda n:inner(lam,w,lm,H,n*G,t,gq,gf,t3,gz);lo=max(1,int((k+(4<<lm))*4**((lam-gq)/t))//G-1);hi=lo+1
    while not f(hi):
        lo=hi;hi+=max(1,hi//40)
        if hi*G>1.6*(k+(4<<lm))*4**((lam-gq)/t)+G: return None
    while hi-lo>1:
        m=(lo+hi)//2
        if f(m): hi=m
        else: lo=m
    return hi*G
def lev(l,w,lm,H,LM,cells):
    k=H<<lm;R=cl(w);G=1<<cl(k);np_=R+3+3*(l==0)
    def cost(s):
        t,gq,gf,t3,gz=s;n=leastn(w,lm,H,t,gq,gf,t3,gz,G)
        if not n or n>1<<28: return 1e18,0,0,0
        sb,u=sib(t,n);by=32+u*16*w+NBY*sb+nb(gq)+32*(R+lm)+16*H+(32 if l else 0)+16*np_*(R+1)+64*t3+(R+1)*nb(gf)+nb(gz)
        tm=n*tcol(w,k,l)+33e-9*(2**gq+(R+1)*2**gf+2**gz+(l==0)*1100*2**(lam-128))+np_*cells*.2e-9*(3 if l else 1)+k*(4*t3*1e-9+8*log2(k)*.6e-9);return by+LM*tm,by,tm,n
    g=max(14,min(26,round(log2(500/LM/33e-9))));t=min(range(14,90),key=lambda t:t*(16*w+600)+LM*k*1.07*4**((lam-g)/t)*tcol(w,k,l));s=(t,g,lam-116,9,lam-119);c=cost(s)
    while 1:
        o=[(cost(x),x) for x in [tuple(a+b for a,b in zip(s,d)) for d in ((1,0,0,0,0),(-1,0,0,0,0),(0,1,0,0,0),(0,-1,0,0,0),(-1,1,0,0,0),(1,-1,0,0,0),(0,0,1,0,0),(0,0,-1,0,0),(0,0,0,0,1),(0,0,0,0,-1),(0,0,0,-1,0),(0,0,0,-1,2),(0,0,0,-1,4),(0,0,0,1,-2))] if x[1]<=26 and x[4]<22]
        m=min(o)
        if m[0][0]>=c[0]-.5: return c[:3]+(((w,lm,H,c[3])+s,),)
        c,s=m
@lru_cache(None)
def lastp(w,lm,H,n,t,gq):
    x=last(lam,w,lm,H,n,t,gq);return x and (x['p'],x['gz'])
def lst(cells,LM):
    def cost(s):
        lm,H,t,gq,a=s;H=max(H,2);k=H<<lm;w=-(-cells//(4*k));G=1<<cl(k);n=-(-int(a*k/20*2**((lam-gq)/t))//G)*G
        if w>64 or w<3 or n>1<<26 or k>2048: return 1e18,0,0,0
        x=lastp(w,lm,H,n,t,gq)
        if not x or x[0]>500: return 1e18,0,0,0
        sb,u=sib(t,n);by=64+u*16*w+NBY*sb+nb(gq)+32*(cl(w)+lm)+16*(H+x[0]+(1<<lm))+4*(k-1)+nb(x[1]);tm=n*tcol(w,k,1)+33e-9*2**gq+w*x[0]*(k+G)*1e-9;return by+LM*tm,by,tm,(w,lm,H,n,t,gq)
    k=(cells*6.5)**.5;lm=4 if k<800 else 5;g=max(14,round(log2(120/LM/33e-9)));c,s=min((cost(x),x) for x in [(lm,round(k/2**lm),t,g,a) for t in range(9,20) for a in (34,40,46)])
    while 1:
        o=[(cost(x),x) for x in [tuple(a+b for a,b in zip(s,d)) for d in ((0,1,0,0,0),(0,-1,0,0,0),(0,2,0,0,0),(0,-2,0,0,0),(0,4,0,0,0),(0,-4,0,0,0),(0,0,1,0,-2),(0,0,-1,0,2),(0,0,1,0,0),(0,0,-1,0,0),(0,0,0,1,0),(0,0,0,-1,0),(0,0,0,0,1),(0,0,0,0,-1),(0,0,-1,1,1))]]
        m=min(o)
        if m[0][0]>=c[0]-.5: return c[:3]+((c[3],),)
        c,s=m
add=lambda a,b:(a[0]+b[0],a[1]+b[1],a[2]+b[2],a[3]+b[3])
def up(cells,LM):
    o=[lst(cells,LM)] if cells<450000 else []
    if cells>150000:
        for w in (11,16):
            for H0 in (32,64):
                lm=max(3,int(log2(cells/(4*w*H0))));H=-(-cells//(4*w<<lm));o.append(add(lev(1,w,lm,H,LM,cells),lst((H+4<<lm)+E-1,LM)))
    return min(o)
LAY=[(1,16),(3,32),(1,8),(5,32),(3,16),(7,32),(2,8),(5,16)]
def one(P,g,LM):
    w=-(-200*P//g);k0=g*-(-hn//P);o=[]
    for lm in (4,5,6):
        if 1<<lm<g: continue
        H=-(-k0>>lm);k=H<<lm
        if H>256 or k>2048 or H<6: continue
        def cost(s):
            t,gq,a=s;G=1<<cl(k);n=-(-int(a*k/20*2**((lam-gq)/t))//G)*G
            x=n<=1<<26 and lastp(w,lm,H,n,t,gq)
            if not x or x[0]>500: return 1e18,0,0,0
            sb,u=sib(t,n);by=32+u*16*w+NBY*sb+nb(gq)+32*(cl(w)+lm)+16*(H+x[0]+(1<<lm))+4*(k-1)+nb(x[1]);tm=n*tcol(w,k,1)+33e-9*2**gq+w*x[0]*(k+G)*1e-9;return by+LM*tm,by,tm,(w,lm,H,n,t,gq,x[0])
        g0=max(14,round(log2(120/LM/33e-9)));c,s=min((cost(x),x) for x in [(t,g0,42) for t in range(9,22,2)])
        while 1:
            m=min((cost(x),x) for x in [tuple(a+b for a,b in zip(s,d)) for d in ((1,0,-2),(-1,0,2),(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,2),(0,0,-2),(-1,1,1))])
            if m[0][0]>=c[0]-.5: break
            c,s=m
        o.append(c[:3]+(((P,g)+c[3],),) if c[3] else (1e18,0,0,()))
    return min(o) if o else (1e18,0,0,())
def two(P,g,LM):
    w=-(-200*P//g);k0=g*-(-hn//P);o=[]
    for H0 in (32,64):
        lm=min(14,cl(g)+10,max(5,cl(g),int(log2(k0/H0))));H=-(-k0>>lm);a=lev(1,w,lm,H,LM,4*w*(H<<lm));a=(a[0]-32,a[1]-32,a[2],(((P,g)+a[3][0]),));o.append(add(a,up((H+4<<lm)+E-1,LM)))
    return min(o)
def best(LM):
    o=[]
    if Jc<=9000:
        w0=(Jc*12.5/17)**.5;L=sorted(LAY,key=lambda x:abs(log2(200*x[0]/x[1]/w0)))[:2];o+=[one(P,g,LM) for P,g in L]
    if Jc>4500: o+=[two(P,g,LM) for P,g in [(5,64),(1,16),(3,32)]]
    return min(o)
def words(P,g,S):   # J, P, lg g, levels, then 16 words a level
    o=[Jc,P,cl(g),len(S)]
    for i,s in enumerate(S):
        w,lm,H,n,t,gq=s[:6];lk=min((n&-n).bit_length()-1,20)
        if i+1==len(S): x=last(lam,*s[:6]);o+=[w,n>>lk,t,gq,10,x['p'],0,0,lk,lm,H,x['gz'],10,0,x['A'],x['r']]
        else: x=inner(lam,*s);o+=[w,n>>lk,t,gq,s[6],x['tau'],s[7],0,lk,lm,H,s[8],x['D'],x['a'],x['A'],x['j']]
    return ','.join(map(str,o))
LM=float(sys.argv[2]) if len(sys.argv)>2 else 2000 if Jc<4600 else 700 if Jc<300000 else 1200
r=best(LM);print('calls',Jc,'LM',LM,'bytes %d model seconds %.2f'%(r[1]+fr,r[2]),'|',words(*r[3][0][:2],[x[2:] if i==0 else x for i,x in enumerate(r[3])]))
