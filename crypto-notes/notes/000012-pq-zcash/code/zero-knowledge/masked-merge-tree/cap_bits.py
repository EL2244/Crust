# Ideal-oracle security bits of the masked merge tree, at success 1/2 and 2^-20, with collisions capped at 2^240 and at full widths.
# usage: cap_bits.py [row ...]   (no argument: all rows). Columns: cap 2^240 at 1/2 | cap 2^240 at 2^-20 | full at 1/2 | full at 2^-20.
# 'bridged' rows read the ideal oracles as one hash function, at four times the work.
import numpy as np, math, sys
q=2.0**128
MG=np.concatenate([np.linspace(1.02,3,45),np.geomspace(3.2,60,25)])
def readv(al,k1,k2,cz,cn,ret=False):
    al,cz,cn=[np.atleast_1d(np.array(x,float))[:,None] for x in np.broadcast_arrays(al,cz,cn)]
    ks=(k1,k2,k1*k2); L=[np.ceil(k*MG)[None,:] for k in ks]; P=[l/(l-k+1) for l,k in zip(L,ks)]
    def at(lam):
        c=0;a=0;n=0
        for l,p in zip(L,P):
            A=cn*l; B=cz*p/(2*q); C=lam*.84*p
            x=np.minimum(np.sqrt(C/A),(C/(2*B))**(1/3))
            for _ in range(4):
                g=A+2*B*(x+3)-C/x**2; x=np.maximum(x-g/(2*B+2*C/x**3),x/4)
            nu=np.maximum(6,np.ceil(x+3)); cc=A*nu+B*nu*nu; aa=.84*p/(nu-3)
            i=np.argmin(cc+lam*aa,1)[:,None]
            c=c+np.take_along_axis(cc,i,1); a=a+np.take_along_axis(aa,i,1); n=n+np.take_along_axis(l*nu,i,1)
        return c,a,n
    lo=np.full(al.shape,-260.);hi=np.full(al.shape,20.); best=np.full(al.shape,np.inf); bn=best.copy()
    for _ in range(22):
        m=(lo+hi)/2; c,a,n=at(2.0**m); ok=a<=al
        up=ok&(c<best); bn=np.where(up,n,bn); best=np.where(up,c,best); hi=np.where(ok,m,hi); lo=np.where(ok,lo,m)
    return (best[:,0],bn[:,0]) if ret else best[:,0]
up=lambda S:S-(-S//32)
def So(p):
    s=p*32//33
    while up(s+1)<=p:s+=1
    while up(s)>p:s-=1
    return s
def plist():
    s=set([9,17,25])|{33*k for k in range(1,9)}
    for c in (2**15,2**14,2**13,2**11,2**9,2**7):
        small=[0,8,33,66]
        for a in small:
          for b in small:
            for d in small:
              if c-a-b-d>=9:s.add(up(So(c-a-b-d))); s.add((c-a-b-d)//33*33)
            s.add(up(So((c-a-b)//2)) if (c-a-b)//2>=9 else 9)
          s.add(up(So((c-a)//3)))
        s.add(up(So(c//4)))
    return np.array(sorted(x for x in s if x>=9))
PL=plist(); SO=np.array([So(int(p)) for p in PL])
B4=(10,20,14,14,14,9,18,17); B1=(10,19,14,14,17,20)
def eps(lT,cap,a0,e,R):
    T=2.0**lT; s=R.get('s',1); tf=R.get('tf',1); d=R.get('d',60); j=36
    lv=lambda x:2.0**min(x,cap)/math.sqrt(2)/(s*tf)
    W,Ws,Wd,Wn=lv(255.5),lv(248),lv(4*d),2.0**127/s   # work factors of the main page: collisions on 64, 62 and d bytes, and on names
    v=6593+2*e; wh=1+v/(e+1); l=65536; ch={'seal':2.0**-133}
    for i,(x,b) in enumerate(zip((119.5,125,119.7,120.7,115.6,116,111.5),(18,)*6+(20,))):
        ch['g%d'%i]=2.0**-b*8*(2.0**-x+T/Wd+(i==0)*wh*l*T/W+(i==6)*(v+1)*T/Ws)
    for i,x in enumerate((133.24,125.415,125.836)): ch['a%d'%i]=2.0**-x+T/Wd+(i==0)*1024*T/W+(i==2)*T/Ws
    Xc=1/Ws+1/Wd+(8/Wd+42*wh/W+v/Ws)+(4/Wd+39/W)
    e4=(143.88,126.415,119.70,128-math.log2(5*(4*j+2)),119.075,124.415,114.358,115.52)
    e1=(152.55,126.415,119.70,128-math.log2(5*(4*j+2)),115.788,112.307)
    cache={}
    def tab(k1,rt):
        if (k1,rt) not in cache:
            Ps=a0*SO; al=(1+a0*PL)/(1+Ps)-1
            c=readv(np.append(al,8*a0),k1,13*j,np.append(1+Ps,1),np.append(T*(4+Ps)*rt/W,T*Xc))
            cache[k1,rt]=c
        return cache[k1,rt]
    pp=np.append(np.append(PL,8),0)
    for nm,dd,bs,SM,k1,rt in R['cl']:
        La=2**dd; sw=4*La+a0*SM
        for i,(x,b) in enumerate(zip(e4,bs)):
            if i!=1: ch[nm+'.%d'%i]=2.0**-b*sw*(2.0**-x+T/W+(i==0)*(l*T/W+T*2.0**-256))
        f=np.append(tab(k1,rt)+(1+a0*pp[:-1])*(2.0**-e4[1]+T/W),0)
        S2=(pp[:,None]+pp[None,:]).ravel(); F2=(f[:,None]+f[None,:]).ravel(); o=np.argsort(S2); S2=S2[o];F2=F2[o]
        mx=np.maximum.accumulate(F2); lim=SM//La; ok=S2<=lim
        ix=np.searchsorted(S2,lim-S2[ok],side='right')-1
        ch[nm+'.1']=2.0**-bs[1]*La*np.max(F2[ok]+mx[ix])
    if 'one' in R:   # one-slot node over one content: (bits, k1, alpha or None)
        b1,k1,al=R['one']; al=al or 8*a0
        for i,(x,b) in enumerate(zip(e1,b1)):
            ch['one%d'%i]=2.0**-b*((1+al)*(2.0**-x+T/W+(i==0)*l*T/W)+(readv(al,k1,13*j,1,T*Xc)[0] if i==1 else 0))
    if R.get('baseone'):   # one-slot node of the design without the cap
        f=tab(64,43); m=PL<=2**14
        ch['baseone1']=2.0**-19*max(np.max(f[:-1][m]),f[-1])
        for i,(x,b) in enumerate(zip(e1,B1)):
            if i!=1: ch['baseone%d'%i]=2.0**-b*(1+a0*2**14)*(2.0**-x+T/W+(i==0)*l*T/W)
    wb=max(1+a0*2**15,wh)
    for c in R.get('caps',[]):
        Ps=2*c['ht']*a0*c['S']; X=(44*(4+a0*c['S'])+12*(c['N']+1)+3*(1+Ps))/W+1/Ws
        last=c['t']*math.log2(65536/9493)-.01; er=(119.5,126.4,119.7,120.7,115.6,116,last); nm=c['nm']
        if 'sh' not in c:
            ec=c.get('e',1400); wc=1+Ps; vc=6593+2*ec; whc=1+vc/(ec+1)
            for i,(x,b) in enumerate(zip(er,c['b'])): ch[nm+str(i)]=2.0**-b*(wc*(2.0**-x+T/W+(i==0)*whc*l*T/W+(i==1)*2.0**-119)+(i==6)*T*(vc*X+1/Ws))
            wb=max(wb,wc*whc)
        else:
            al,kk,b1,rr=c['sh']; wc=(1+al)*(1+Ps); ws=(1+al)*wc
            for i,(x,b) in enumerate(zip(er,c['b'])): ch[nm+str(i)]=2.0**-b*(wc*(2.0**-x+T/W+(i==0)*l*T/W+(i==1)*2.0**-119)+(readv(al,64,kk,1+Ps,T*X)[0] if i==1 else 0))
            for i,(x,b) in enumerate(zip(e1,b1)): ch[nm+'s%d'%i]=2.0**-b*(ws*(2.0**-x+T/W+(i==0)*l*T/W)+(readv(al,64,13*31,wc,T*wc*(rr+c['t']+4)/W)[0] if i==1 else 0))
            wb=max(wb,ws)
        ch[nm+'lam']=2.0**-c['lam']*wc*(2.0**-125+T/W); ch[nm+'side']=2.0**-c['bs']*wc*(c['se']/q+T/W)
    k=max(ch,key=ch.get)
    return 4.25*T*T*2.0**-256+2*2.0**46*T*(6*wb/W+2/Wd)+4*T/Ws+T*ch[k]+T/Wn+(2.0**-69 if s>1 else 0),k
def bits(t,*a):
    lo,hi=96,120
    for _ in range(13):
        m=(lo+hi)/2
        if eps(m,*a)[0]<=t:lo=m
        else:hi=m
    return lo,eps(lo,*a)[1]
def cl(x,y,b1=0,ka=1): return [('n%d'%d,d,tuple(b+(y[i_] if i==1 else x[i_]+(b1 if i==0 else 0)) for i,b in enumerate(B4)),2**15,64//ka,44) for i_,d in enumerate((0,2,4,6,8))]
X1=(2,2,3,3,4);Y1=(2,3,4,6,8)
big=dict(nm='c',S=2**15,ht=8,N=1024,b=(19,18,18,17,21,21,16),bs=18,lam=13,se=487,t=44)
bz=dict(big,b=(22,18,18,17,21,21,19))
def k11(kk,db=0,nb=(12,19,14,14,17,20)): return dict(nm='k',S=2**11,ht=5,N=128,b=(14+db,18+db,15,14,18,18,17),bs=16,lam=10,se=906,t=42,sh=(.3,kk,nb,16))
def k12(kk,d1=0,d2=0,nb=(14,20,16,17,19,22)): return dict(nm='m',S=2**12,ht=6,N=256,b=(15+d1,18+d2,16,15,19,19,18),bs=17,lam=11,se=906,t=42,sh=(.3,kk,nb,16))
# base: four-slot and one-slot nodes of the design without the cap
one=(B1,64,None); base=[('base',0,B4,2**14,64,43)]
H=cl(X1,Y1,4,8); L3=cl(X1,[y-3 for y in Y1],0,8)
o21=((10,21,14,14,17,20),64,None)
un=lambda nm,S,ht,N,b,t,bs,lam:dict(nm=nm,S=S,ht=ht,N=N,b=b,bs=bs,lam=lam,se=906,t=t)
u11=un('u',2**11,5,128,(14,18,15,14,18,18,17),42,16,10); u12=un('w',2**12,6,256,(15,18,16,15,19,19,18),42,17,11)
u11e=un('u',2**11,5,128,(16,20,15,14,18,18,17),42,16,10); u12e=un('w',2**12,6,256,(17,21,16,15,19,19,18),42,17,11)
A=[big,k11(1001),k12(1586),u11,u12]
E=[bz,k11(1110,2,(15,21,15,16,18,21)),k12(1800,2,3,(16,22,16,17,19,22)),u11e,u12e]
B1_=cl(X1,Y1); B2_=cl((2,2,2,3,4),(1,3,4,6,7)); f=9/8   # tf=9/8: replays read at 9T/8
R={
'base':dict(cl=base,baseone=1),'base-bridged':dict(cl=base,baseone=1,s=4),
'large-cap':dict(cl=B1_,caps=[big],one=one,tf=2),'large-cap-bridged':dict(cl=B1_,caps=[big],one=one,s=4,tf=2),'large-cap-with-base-nodes':dict(cl=B1_+base,caps=[big],baseone=1,tf=2),
'large-cap-timed':dict(cl=B1_,caps=[big],one=one,tf=f),'large-cap-timed-bridged':dict(cl=B1_,caps=[big],one=one,s=4),
'all-shapes':dict(cl=B1_,caps=A,one=one,tf=f),'all-shapes-bridged':dict(cl=B1_,caps=A,one=one,s=4),
'all-shapes-with-base-nodes':dict(cl=B1_+base,caps=A,baseone=1,tf=f),'all-shapes-with-base-nodes-bridged':dict(cl=B1_+base,caps=A,baseone=1,s=4),
'less-grinding':dict(cl=B2_,caps=A,one=one,tf=f),'less-grinding-bridged':dict(cl=B2_,caps=A,one=one,s=4),
'eight-sums':dict(cl=H,caps=E,one=o21,tf=f),'eight-sums-bridged':dict(cl=H,caps=E,one=o21,s=4),
'eight-sums-three-bits-less':dict(cl=L3,caps=[big,k11(1110),k12(1800),u11,u12],one=o21,tf=f),'eight-sums-three-bits-less-bridged':dict(cl=L3,caps=[big,k11(1110),k12(1800),u11,u12],one=o21,s=4),
'all-shapes-48-columns':dict(cl=B1_,caps=[dict(c,t=48) for c in A],one=one,tf=f),'eight-sums-48-columns':dict(cl=H,caps=[dict(c,t=48) for c in E],one=o21,tf=f),
'all-shapes-40-columns':dict(cl=B1_,caps=[dict(c,t=40) for c in A],one=one,tf=f),
}
def job(a):
    r,ci=a; cap,t=[(240,.5),(240,2.0**-20),(999,.5),(999,2.0**-20)][ci]
    As=(4.5,5,5.5,6,6.5,7,7.5,8) if cap==240 else ((.5,1,1.5,2,2.6,3.3) if t==.5 else (4,5,6,6.8,7.5,8,8.5,9.5))
    if '40-columns' in r: As=tuple(x/2 for x in range(10,29))   # here the best alpha_0=2^-x is smaller
    e=350 if cap==240 else 30
    b=max((bits(t,cap,2.0**-x,e,R[r]),x) for x in As); x=b[1]
    b=max([b]+[(bits(t,cap,2.0**-(x+z),e,R[r]),x+z) for z in (-.375,-.25,-.125,.125,.25,.375)])
    return '%.2f %s a%.2f'%(math.floor(b[0][0]*100)/100,b[0][1],b[1])
if __name__=='__main__':
    from multiprocessing import Pool
    N=sys.argv[1:] or list(R)
    with Pool() as p:
        J=[(n,c) for n in N for c in range(4)]; o=[]
        for i,x in enumerate(p.imap(job,J,1)):
            o.append(x)
            if i%4==3: print(J[i][0],'|',' | '.join(o[-4:]),flush=True)
