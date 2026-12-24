# Exact check of aligned shapes for the 1,466-call wallet-proof verifier, with the bias of 64-bit position sampling.
from fractions import Fraction as Fr
from math import log2,ceil,isqrt
from size_model import sib,b3,FORMS
Q=2**128;nu=18
MODEL=b3(1466,'depth-4')[3];DOUBLE=2*MODEL
# K, gate form, N, U, clear end, units per leaf, row counts
SHAPES=[(20,'depth-8',153600,33536,131,MODEL,[32,30,32,40,32]),(20,'depth-4',153600,41728,163,MODEL,[32,30,32,40,32]),
        (19,'depth-8',143360,33536,131,MODEL,[32,32,28,40,32]),(21,'depth-8',158720,33536,131,DOUBLE,[32,32,31,40,32])]
def shape(K,form,N,U,kl,wk0,rs):
    W,nl=FORMS[1466,form];j=len(nl)
    assert N>=7500*K and N<=2**nu and 128*U>=W
    ks=[];k=N*U
    for r in rs: assert k%r==0;k//=r;ks.append(k)
    assert k==kl and N==rs[0]*rs[1]*rs[2]*rs[3]//8 and U==8*rs[4]*kl and kl<=256
    bits=[ceil(log2(r)) for r in rs]
    def lev(i,n,gf,eta):
        r,k,R=rs[i],ks[i],bits[i];nv=R-1+sum(bits[i+1:])+8
        a0=isqrt(n*(k-1))*(1000+eta)//1000+1;L=n*(a0-k+1)//(a0*a0-n*(k-1));G=2**gf
        d=ceil(n/(.4*G));D=3*G//10;et=Fr(29*G,100*R*Q);s=[]
        for j in range(1,R+1):
            t=1
            while not Fr(Q*L,D)**3*Fr(nv,Q)**t<et**j:t+=1
            s.append(t)
        assert (Fr(n,d)+D+2)/Q+R*et<=Fr(G,Q);a=a0+R*d;assert a-2*R*d>=k
        out=[]
        for q in range(5,70):
            er=(Fr(a-1,n)*(1+Fr(n,2**64)))**q+Fr(1,Q);g=ceil((128+log2(er))*10)/10
            if 20<g<36: assert (er*Q)**10<=2**round(10*g)
            if not 20<g<36:continue
            col=16*r;wk=n*(ceil((col+17)/64)+2+r*log2(k)*.035)+r*k*(2+.07*log2(k))+2**(g+2.2)+(R+.3)*2**(gf+1.2)
            sb=sib(n,q);by=32+16*(2*R+sum(s)+s[-1])+((R+1)*(gf+1.6)+g+1.6)/8+q*col+32*sb
            out.append((by,wk,dict(r=r,k=k,n=n,lgn=round(log2(n),2),a0=a0,L=L,d=d,a=a,nv=nv,s=s,gf=gf,q=q,g=g,sib=round(sb),B=round(by))))
        return out
    B=K*2**35-7500*K*wk0;opt=[]
    for i in range(5):
        o=[x for c in range(16,32) for h in range(21,30) if c*2**h>2*ks[i] for gf in range(22,30) for eta in(2,4,10) for x in lev(i,c*2**h,gf,eta)]
        o.sort(key=lambda x:x[:2]);p=[]
        for x in o:
            if x[1]<B and (not p or x[1]<p[-1][1]*.97):p.append(x)
        opt.append(p)
    cur=[(0,0,[])]
    for p in opt:
        n=sorted(((a[0]+x[0],a[1]+x[1],a[2]+[x[2]]) for a in cur for x in p if a[1]+x[1]<=B),key=lambda x:x[:2]);cur=[]
        for x in n:
            if not cur or x[1]<cur[-1][1]*.995:cur.append(x)
    gr=nu+j*nu+sum(nl);fr=16*(2*gr+3*j+7)+gr//4+108*24+64+64
    for x in cur[0][2]:print(x)
    print('front',fr,'ground',gr,'tail',16*kl,'total',round(cur[0][0]+fr+16*kl),'work/budget',(cur[0][1]+K*2**35-B)/(K*2**35),'TB',sum(x['n']*x['r']*16 for x in cur[0][2])/1e12,'W GB',N*U*16/1e9,'Vcalls',sum(x['q']*(ceil((16*x['r']+17)/64))+2*(x['sib']+x['q']) for x in cur[0][2]))
    l=cur[0][2][0];col=16*l['r'];st=l['n']*(ceil((col+17)/64)+l['r']*log2(l['k'])*.035)*(1-1/ceil(col/64));print('tail',1-st/(K*2**35),'min',(2-st/(K*2**35))*K*1.25+2,2.5*K+2,'stateGB',l['n']*32e-9,'cosetGB',2**ceil(log2(l['k']))*col/1e9,'margin cuts',(8000*K-(cur[0][0]+fr+16*kl))/35)
for s in SHAPES:print('shape',*s);shape(*s)
