# Pareto join of front, opening, keel, nodes and top at a fixed model time of the closer. usage: search.py SET slots T1,T2,.. [linked] [nodes]
# env CHAIN=m: a proof of the chain that lists m others; no top, and layer 2 has the fixed shape BODY. Needs ./keel and top.out.
import os,subprocess,sys,functools,math,json
from math import log2,ceil,lgamma,sqrt
HERE=os.path.dirname(os.path.abspath(__file__));LAM=132;DW=64;HC=33e-9;cache=functools.cache
lc=lambda a,b:(lgamma(a+1)-lgamma(b+1)-lgamma(a-b+1))/math.log(2);W=lambda b:ceil((b+8)/136);nb=lambda g:(max(0,g-7)+2.54)/8;cl=lambda x:(x-1).bit_length()
def par(L):
    o=[]
    for x in sorted(L,key=lambda x:(x[1],x[0])):
        if not o or x[0]<o[-1][0]-.5: o.append(x)
    return o
@cache
def pin(n,mu,sb):
    k=1621*mu;o=[]
    for f in range(4,120):
        r=int(k*f/200);lo,hi=k+3*r,n;ok=lambda ns:lc(n,k+2*r+1)-lc(ns-r-1,k+r)-(8*sb-1)*(r+1)<=-(LAM-14)
        if lo>=hi or not ok(hi-1): continue
        while lo<hi:
            m=(lo+hi)//2
            if ok(m): hi=m
            else: lo=m+1
        o.append((r,max(lo,k+r+128*mu)-1))
    T={}
    for g in range(15,25):
        for r,D in o: T.setdefault((g,ceil((LAM-g+.002)/log2(n/D))),(r,D))
    return T
@cache
def node(C,wide,H,gp,p,every=0):   # Pareto (calls out + bytes/p, s, bytes, calls, text)
    o=[]
    for u in (1,4,8,16,32):
        G=ceil(C/64/u);m=4*G+3*wide
        if m>128 or (G<2 and u>1): continue
        cols=u*4*G+2*wide;gc=W(16*380)+W(16*(5*m-4))+(W(16*(5*u-4)) if u>1 else 0);nd=6+(u>1)
        for mu in (1,2,4):
            k=1621*mu;col=W(8*ceil(cols/mu))
            for n in (16384,32768,65536):
                if n<4*k: continue
                te=64*G*u*13e-6+n*(4*cols/mu*log2(k)*.06e-9+(col+1)*35e-9)+HC*(2**gp+2**19+4*2**14)
                for sb,(g,t),(r,D) in [(sb,)+y for sb in (4,8) for y in pin(n,mu,sb).items()]:
                    if t>90: continue
                    pc,h=min((W(64*2**h)+t*(cl(n)-h),h) for h in range(4,8));c=gc+W(16*(1621+391*H))+W(sb*(k+r))+W(2*(k+128*mu))+t*col+pc;B=nd*DW+16+nb(gp)+nb(g)+nb(19)+(nd-3)*nb(14)
                    o.append((c+B/p,te+HC*2**g,B,c,'N[C%d u%d G%d w%d H%d mu%d n%d r%d D%d t%d g%d h%d s%d gp%d>%d]'%(C,u,G,wide,H,mu,n,r,D,t,g,h,sb,gp,c)))
    return o if every else par(o)
def ip(T,N,i):
    T=sorted(T)
    for a,b in zip(T,T[1:]):
        if N<=b[0] or b is T[-1]: x=(sqrt(N)-sqrt(a[0]))/(sqrt(b[0])-sqrt(a[0]));return a[i]+x*(b[i]-a[i])
tops={}
for l in open(HERE+'/top.out'): l=l.split();tops.setdefault(int(l[1]),[]).append((float(l[0]),float(l[2]),float(l[3])))
frt=lambda l:16*(2+50+2*l+8*(2*l+23)+7)+3+(25+l+8*(l+12)+7+12)*2.54/8
TP=500;CH=os.environ.get('CHAIN','-')!='-';EX=int(os.environ['CHAIN']) if CH else 0;FMAX=1493;CLOSE=(2048,4096,131072)   # FMAX: terms of f in a body; CLOSE: lengths of the closings of step 2, from image.out
BODY=[a for a in node(2304,1,1,17,1,1) if ' u4 G9 w1 H1 mu1 n65536 r437 D3002 t25 g21 h6 s4 ' in a[4]][0]
def last(c,rid):
    N=16*ceil((c+rid)/16);return [(ip(T,N,1)+frt(cl(N)),ip(T,N,2)+.035,'Top[%d t%d]'%(N,x)) for x,T in tops.items()]
@cache
def top(C,wide,gp,rid): return par([(a[2]+f[0],a[1]+f[1],a[4]+f[2]) for a in node(C,wide,1,gp,4.5) for f in last(a[3],rid)])
@cache
def tower(C,rid,L=2):
    if CH: return par([(a[2]+BODY[2]+3*EX,a[1]+BODY[1],a[4]+BODY[4]) for a in node(C,EX,1,22,.5,1) if a[3]<=2304])
    o=list(top(C,0,20,rid))
    if L>1: o+=[(a[2]+f[0],a[1]+f[1],a[4]+f[2]) for a in node(C,0,1,20,.5) for f in top(64*ceil(a[3]/64),1,17,rid)]
    return par(o)
@cache
def grid(b,p,caps=(),M=0):   # M: entries of a per-proof table, 1 ns a product
    if b==0: return (0,0,0,0,())
    o=[]
    for j in range(1,min(b,caps[0] if caps else 6)+1):
        x=grid(b-j,p,caps[1:],M>>j);e=M*(1.5**j-2+2**(1-j)-.5*(j==1))*1e-9;x=(x[0]+TP*e,x[1],x[2],x[3]+e,x[4]);g=4+cl(3*j);B,C=(32+nb(g),0) if j==1 else (DW+nb(g),W(16*(3**j-1)));o.append((x[0]+B+p*C+TP*HC*2**g,x[1]+B,x[2]+C,x[3]+HC*2**g,(j,)+x[4]))
    return min(o)
@cache
def close(m,p):
    o=[(16*m+nb(4),16*m+nb(4),0,0,(m,))] if m<=4 else []
    for b in {2,4,8,16,24,31,32,48,64,91,96,128,240,256,320,480,512,960,1024}:
        if b<=m: x=close(ceil(m/b),p);g=4+cl(3*b);B,C=(32+nb(g),0) if b==2 else (DW+nb(g),W(32*(b-1)));o.append((x[0]+B+p*C+TP*HC*2**g,x[1]+B,x[2]+C,x[3]+HC*2**g,(b,)+x[4]))
    return min(o)
def front(s,C,P,p):
    li,lm,l6=cl(s),cl(C),cl(P)+6
    if not p: return (13021+485*(li-4)-436*(12-lm),0,0,'clear')
    L=12*[grid(li+lm,p,(5,4) if s>32 else (5,)),close(960,p)]+[x for m in CLOSE for x in (grid(li,p,(4,)),close(m,p))]+[grid(lm,p,(),1600*C),grid(l6,p,(),128*P)]
    return (sum(x[1] for x in L)+16+7*16+9*nb(4)+3,sum(x[2] for x in L),sum(x[3] for x in L)+.4e-6*C*(s if s<=64 else 128*ceil(s/128)),json.dumps([L[i][4] for i in (0,1,24,25,27,29,-2,-1)]).replace(' ',''))
def kq(ls): return [(lambda a:(float(a[0]),int(a[1]),int(a[2]),float(a[3]),int(a[4]),int(a[5]),a[6]))(l.split()) for l in subprocess.run(HERE+'/keel',input='\n'.join(ls)+'\n',capture_output=True,text=True,check=True).stdout.splitlines() if len(l.split())>6]
SETS={'W':(3163,72411,366e3)}   # calls, places, upload bytes
def run(st,s,Ts,link=1,L=2):
    C,P,I=SETS[st];K1=s*512*ceil(I/8192)+8192*EX;Kt=s*512*ceil(P/1024)+8192*EX;r0=next(r for r in range(30) if ceil(Kt/2**r)<=1500);K1=ceil(K1/2**(r0+2))*2**(r0+2) if K1%2**(r0+1) or ceil(Kt/2**r0)>1100 else K1;lo,hi=min(Ts),max(Ts);mus=[round(2**(i/3)) for i in range(12,48) if 600/hi<2**(i/3)<(16000 if s>128 else 9000)/lo]
    KS={rb:par([(x[0]+(0 if CH else 5.5)*x[2]+.06*x[1],x[3],x) for x in kq(['k %d %d .06 %g %d 132 %d %d'%(K1,m,0 if CH else 5.5,rb,link,FMAX if CH else 1599) for m in mus])]) for rb in (0,64)};KS={a:[x for x in v if K1%2**x[2][4]==0] for a,v in KS.items()};ks=[x[2] for v in KS.values() for x in v];op={}
    for r in {max(r0,k[4]) for k in ks}: op[r]=par([(x[1]+x[0]/.06,1.6*x[3])+x for x in kq(['o %d %d .06 132 %d'%(ceil(Kt/2**r)*2**r,m,r) for m in (20,40,80,150,300,600,1200,2500,5000)])])
    for nm,ps in (('K0',(0,)),('K1',(.04,.1,.2,.4))):   # K0 clear front, K1 grids
        A=[];ks=[x[2] for x in KS[64 if nm=='K0' else 0]]
        for f in sorted({front(s,C,P,p) for p in ps}):
            for k in ks:
                for o in op[max(r0,k[4])]:
                    N=f[1]+k[1]+o[3]+EX*(BODY[3]+W(16*FMAX))
                    if N>24576: continue
                    b=f[0]+k[0]+o[2]-64*(nm=='K0');t=f[2]+k[3]+o[1]
                    A+=[(b+u[0],t+u[1],f,k,o,u,N) for u in tower(256*ceil(N/256),8*ceil(k[2]/8),L)]
            A=par(A)
        for T in [A[0][1]]+Ts:
            x=[a for a in A if a[1]<=T]
            if x: b,t,f,k,o,u,N=x[-1];print(st,s,nm,'T%.2f'%T,'%.0f B %.2f s front %.0f/%d/%.2f open %.0f/%d/%.2f keel %.0f/%d/%.2f up %.0f/%.2f N %d'%(b,t,*f[:3],o[2],o[3],o[1],k[0],k[1],k[3],u[0],u[1],N),'#',f[3],o[8],k[6],u[2].replace(' ',','),flush=True)
            else: print(st,s,nm,'T%.2f'%T,'none',flush=True)
if __name__=='__main__': run(sys.argv[1],int(sys.argv[2]),list(map(float,sys.argv[3].split(','))),*map(int,sys.argv[4:]))
