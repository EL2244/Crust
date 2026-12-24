# Size model of the seal. One unit of work is 30 ns.
# Encoding is priced at 0.035 log2 k units a 128-bit symbol, or 1.05 ns a 64-bit butterfly; timings.out has the times that this covers.
from math import log2,ceil,sqrt,floor,expm1,log1p
from functools import lru_cache
import os,re
read=lambda f:open(os.path.join(os.path.dirname(os.path.abspath(__file__)),f)).read()
FORMS={(int(c),f):(int(W),list(map(int,nu.split(',')))) for c,f,W,nu in re.findall(r'form (\d+) (\S+) W (\d+) j \d+ nu (\S+)',read('gate_form.out'))}
@lru_cache(None)
def table(): return {tuple(x[:3]):x[3] for l in read('deep_pin_bytes.out').splitlines() if l[0]!='#' for x in[list(map(int,l.split()[:4]))]}
def dpc(lam,lw,lb):
    if lw>22 or lb<28: return None
    DP=table()
    lw=max(lw,17);lb=min(lb,42);w=min(int(lw),21);b=min(max(30,30+4*int((lb-30)//4)),38);x=lw-w;y=(lb-b)/4
    return sum(DP[lam,w+i,b+4*j]*(x if i else 1-x)*(y if j else 1-y) for i in(0,1) for j in(0,1))
def sib(n,q):
    # mean number of sibling digests, q uniform positions, left-filled binary tree on n leaves
    n=int(n);tot=0;h=0
    pw=lambda m:(1-m/n)**q if m<n else 0.
    while 2**h<n:
        s=2**h;full=n//(2*s);rem=n-full*2*s
        if 2*s<n: tot+=full*2*(pw(s))*(-expm1(q*(log1p(-2*s/n)-log1p(-s/n))))
        elif 2*s==n: tot+=2*pw(s)
        if rem>s:
            t=rem-s; tot+=(pw(s)-pw(s+t))+(pw(t)-pw(s+t))
        h+=1
    return tot
@lru_cache(None)
def sibc(l,q): return sib(2**(l/16),q)
class P:pass
def mk(lam,tail):
    p=P();p.lam=lam;p.Q=lam;p.sig=256 if lam==128 else 384;p.tail=tail;p.memo={};p.u=1 if lam==128 else 3;return p
def calls(p,col): return (ceil((col+17)/64)+2) if p.lam==128 else 3*(ceil((col+25)/128)+1)
def par(p,n,k,r,gf,nv,eta):
    R=ceil(log2(r));a0=ceil(sqrt(n*(k-1))*(1+eta));L=n*(a0-k+1)/(a0*a0-n*(k-1))
    e=ceil(n/(.4*2**gf));N=.3*2**gf;lep=log2(.29*2**gf/R)-p.Q
    s=[floor((3*(p.Q+log2(L)-log2(N))-j*lep)/(p.Q-log2(nv)))+1 for j in range(1,R+1)]
    return R,a0,L,e,a0+R*e,s
@lru_cache(None)
def level(p,lw,lb,r):
    Q=p.Q;W=2**lw;k=W/(r*Q);lk=log2(k);R=ceil(log2(r));B=2**lb-2*W/128-W/128*max(lk,1)*.07;best=None
    if B<=0 or lk<4:return None
    col=r*Q//8;per=calls(p,col)+col/16*lk*.035;nv=lw-log2(Q)+5
    for fe in(.6,.72,.82,.89,.94):
      n=B*fe/per
      if n<1.5*k: continue
      for fq in(.7,.9):
        gq=log2(B*(1-fe)*fq/p.u)-2.2;gf=log2(B*(1-fe)*(1-fq)/p.u/(R+.3))-1.2
        if gf<6: continue
        for eta in(.003,.015):
          R,a0,L,e,a,s=par(p,n,k,r,gf,nv,eta)
          if a>=n*.85 or a-2*R*e<k: continue
          bt=log2(n/a);q=ceil((p.lam-gq+.001)/bt);g=p.lam-q*bt+.001
          by=p.sig/8+(2*R+sum(s)+s[-1])*Q/8+((R+1)*(gf+1.6)+g+1.6)/8+q*col+sibc(ceil(log2(n)*16),q)*p.sig/8
          if best is None or by<best[0]: best=(by,dict(lw=lw,lb=round(lb,2),r=r,lgn=round(log2(n),2),lk=round(lk,2),bits=round(bt,2),q=q,g=round(g,1),gf=round(gf,1),e=e,eta=eta,s=s,B=round(by),TB=n*col/1e12,st=n*32/1e9,stream=n*(per-2*p.u)*(1-1/ceil(col/64))),R+2)
    return best
def pcs(p,lw,lb):
    lw=ceil(lw*8-1e-9)/8;lb=floor(lb*4+1e-9)/4;key=(lw,lb)
    if key in p.memo:return p.memo[key]
    best=None
    if lw<=18.5: best=(2**lw/8,[('clear',lw,round(2**lw/8))],0)
    if p.tail=='dp':
        d=dpc(p.lam,lw,lb)
        if d and (best is None or d<best[0]): best=(d,[('DP',lw,lb,round(d))],5)
    if lw>15 and lb>24:
      for r in(8,12,16,24,32,48,64):
        if lw-log2(r)<12: continue
        for lf in(-1.25,-.75,-.5,-.25,0):
            x=level(p,lw,lb+lf,r)
            if not x: continue
            if lf==0:
                if lw-log2(r)>18.5: continue
                w=ceil((lw-log2(r))*8-1e-9)/8;y=(2**w/8,[('clear',w,round(2**w/8))],0)
            else:y=pcs(p,lw-log2(r),lb+log2(1-2**lf))
            if not y: continue
            z=(x[0]+y[0],[x[1]]+y[1],x[2]+y[2])
            if best is None or z[0]<best[0]: best=z
    p.memo[key]=best;return best
def b3(c,form,ms=None):
    # W and the nu_l come from the gate form of the verifier with c calls. The work is ms for 1,466 calls, 42 by default, and scales with c.
    W,nu=FORMS[c,form]
    return ('%s/%d'%(form,c),W,nu,(ms or 42)*c/1466/30e-6,24)
# The merge prover's time for the witness, the sumchecks and the check of one wallet proof of 1,466 calls, in ms (timings.out).
MERGE=sum(map(float,re.search(r'merge jobs 1 witness (\S+) sumchecks (\S+) .* check (\S+)',read('timings.out')).groups()))
def kc(c,j,cp):
    # P2, an estimate. A Keccak call commits 1,150 input bits, cp inner states, and 900 bits for its output and the field products.
    # It runs j rounds forward from each committed state and some rounds back from the inner ones, at two layers a round.
    # A layer has 960 left operands going forward and at most 1,600 going back.
    assert j*(cp+1)+j//2*cp>=24
    return ('K%d/%d'%(j,c),c*(1150+1600*cp+900)+50000,[ceil(log2(c*(960*(cp+1)+1600*cp)))]*j,c*3400+400000,48)
def seal(p,N,lb,leaf):
    nm,w,Ls,wk,fb=leaf;B=2**lb-N*wk
    if B<.1*2**lb:return None
    nu=max(1,ceil(log2(N*1.02)));gr=nu+sum(nu+l for l in Ls);ds=7 if p.Q==128 else 8
    by=(2*gr+3*len(Ls)+ds)*p.Q/8+gr*.25+108*fb+64
    x=pcs(p,log2(N*w*1.04),log2(B))
    if not x:return None
    return dict(B=by+x[0],KB=round((by+x[0])/1000,1),front=round(by/1000,1),leaf=nm,lgW=round(log2(N*w*1.04),2),rounds=gr+len(Ls)+ds+56+x[2],tail=round(1-x[1][0]['stream']/2**lb,2),TB=round(sum(t['TB'] for t in x[1] if type(t)==dict),2),plan=x[1])
def best(p,N,lb,LL):
    c=[x for x in(seal(p,N,lb,l) for l in LL) if x];return min(c,key=lambda z:z['KB']) if c else None
