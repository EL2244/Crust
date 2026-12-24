# shapes.py: the shapes with the fewest verifier calls, by folds and by seeds, at 140 bits a round, within the history proof's
# encoded bytes and grinding. Rows: J groups of 2^LR. Prints arguments for the two programs, the calls counted here, and kB encoded per row.
# shapes.py check SHAPE.. : every round error of a shape with seeds, in bits
import sys,os
from math import ceil,log2,comb
from functools import lru_cache
d=os.path.dirname(os.path.abspath(__file__));sys.path+=[d+'/../prices',d+'/../../../sets/pruned-epoch-nonspend']
from round_errors import lv,opts,lims
from tower_count import seedb
X=140;G0=2**20+2**16+2**18;lg=lambda x:(x-1).bit_length();cd=lambda a,b:-(-a//b)
front=lambda R:481+13*(R-12)  # calls outside the commitment, counted on the verifier; R = log2 of the number of rows
agree=lambda t,d,g:int((t<<d)*2**((g-X-1e-6)/t))+1
def level(w,k,N,lm,rho,r,t,d,g,packed):
    """bits at zeta and the seeds, and the list bound; None outside the hypotheses of Lemma 1 and Theorem 3"""
    n=t<<d;A=agree(t,d,g);de=3<<lm;k1=N-r;a=k1+de+2*r
    if A<N+(1+packed)*(de+r) or A<k1+3*r or A*A<=n*(a-1) or A*A<=1.002*n*N: return None
    L=n*(A-a+1)//(A*A-n*(a-1));h=(1+packed)*(r+3+cd(k1-k-de,1<<lm))
    try: z=seedb(rho,w,N-1,n,A)[0]
    except ValueError: return None
    return -log2(2**-z+L*((k>>lm)+h-1)/2**191.99),L,A
def errors(J,LR,s):
    (t0,d0,g0,m0,p0,lx),(t1,d1,g1,m1,p1,lk)=s;k=26<<LR;w1=cd(k+(3<<m0)+(p0-1<<lx),1<<lk);N0=w1<<lk;N1=(1<<lk)+(3<<m1)+p1-1
    z0,L0,A0=level(16*J,k,N0,m0,p0,p0-1<<lx,t0,d0,g0,1);z1,L1,A1=level(w1,1<<lk,N1,m1,p1,p1-1,t1,d1,g1,0)
    q=lambda t,d,g,A,L,e:g-log2(((A-1)/(t<<d))**t+L*e/2**192)
    return dict(L0=L0,L1=L1,first=192-log2(L0*3*J<<LR+8),ring=161-log2(L0),rounds=191-log2(max(3*L0,L1)),zeta0=z0,early=192-log2(comb(L1,2)*N0),
                points0=q(t0,d0,g0,A0,L1,t0+2),zeta1=z1,points1=q(t1,d1,g1,A1,1,t1+1))
def choices(w,k,lm,lx,pad,packed,ds,Lmax):
    """for each depth and grinding, the fewest points that some number of pairs allows, and at most one more"""
    o=[]
    for d in ds:
        for g in range(12,21):
            found=0
            for t in range(8,65):
                if agree(t,d,g)**2<1.02*(t<<d)*k: continue
                for rho in range(4,17):
                    r=rho-1<<lx;N=cd(k+(3<<lm)+r,pad)*pad;x=level(w,k,N,lm,rho,r,t,d,g,packed)
                    if x and x[0]>=X and x[1]<=Lmax(N): o.append((lv(w,t,d)+cd(rho,4)+cd(3*(k>>lm),8)+lm,(t<<d)*8*w,2**g,N,(t,d,g,lm,rho)));found+=1;break
                if found>1: break
    return o
def seeds(R,lx,bud):
    best={}
    for J in (2,4):
        LR=R-lg(J);k=26<<LR
        for lk in (9,10,11):
            for m0 in range(LR-3,LR+1):
                o0=choices(16*J,k,m0,lx,1<<lk,1,range(LR+3,LR+7),lambda N:min(2**21,2**(184-X)//(3<<R)))
                for N0 in {a[3] for a in o0}:
                    w1=N0>>lk
                    if w1>112: continue
                    for m1 in range(lk-7,lk-3):
                        if LR+5-m0>lg(w1)+m1: continue
                        o1=lower(w1,lk,m1,N0)
                        for a in o0:
                            if a[3]==N0:
                                for b in o1:
                                    kb=(a[1]+b[1])/1024/2**R;c=front(R)+a[0]+b[0]+5+lg(J)+lg(w1)+lg(b[3])+cd(b[3]+1,8)+1
                                    if a[2]+b[2]<=G0:
                                        for B in bud:
                                            if kb<=B and (B not in best or (c,kb)<best[B][:2]): best[B]=(c,kb,'%d %d %s,%d;%s,%d'%(J,LR,','.join(map(str,a[4])),lx,','.join(map(str,b[4])),lk))
    return best
@lru_cache(None)
def lower(w,lk,m1,N0): return choices(w,1<<lk,m1,0,1,0,range(lk+2,lk+7),lambda N:(2**(193-X)/N0)**.5)
def folds(R,bud):
    best={}
    for J in (2,4):
        LR=R-lg(J);k0=26<<LR;m0=LR+5;o0=opts(k0,16*J,64,X,0,lims(R-2,X,0,0,0,0),m0,LR,1)
        for f1 in (3,4,5):
            o1=opts(1<<m0-f1,3*cd(k0,1<<m0-f1),1,X,0,lims(0,X,0,0,1,m0),m0-f1,LR,5)
            if k0%(1<<m0-f1): continue
            for f2 in (3,4,5):
                m2=m0-f1-f2;o2=opts(1<<m2,3<<f2,1,X,0,lims(0,X,0,0,2,m0-f1),m2,LR,8)
                p=[(a[0]+b[0],a[1]+b[1],2**a[2]+2**b[2],a,b) for a in o1 for b in o2]
                for a in o0:
                    for c,by,gr,b,e in p:
                        kb=(a[1]+by)/1024/2**R;c+=front(R)+R+12+cd(3*2**m2+1,8)+a[0]
                        if gr+2**a[2]<=G0:
                            for B in bud:
                                if kb<=B and (B not in best or (c,kb)<best[B][:2]): best[B]=(c,kb,'%d %d 0,%d,%d,%d;%d,%d,%d,%d;%d,%d,%d,%d'%(J,LR,a[3],a[4],a[2],f1,b[3],b[4],b[2],f2,e[3],e[4],e[2]))
    return best
if __name__=='__main__':
    if sys.argv[1:2]==['check']:
        for s in sys.argv[2:]:
            J,LR,s=s.split();e=errors(int(J),int(LR),[tuple(map(int,x.split(','))) for x in s.split(';')])
            print(J,LR,s,'|',*[f'{a} {b:.2f}' if a[0]!='L' else f'{a} {b}' for a,b in e.items()],'| least %.3f'%min(b for a,b in e.items() if a[0]!='L'))
            assert min(b for a,b in e.items() if a[0]!='L')>=X
    else:
        for R,lx,bud in ((12,5,(175,233)),(14,6,(175,233))):
            for name,b in (('folds',folds(R,bud)),('seeds',seeds(R,lx,bud))):
                for B in bud: print(2**R,'rows, at most',B,'kB a row:',name,b[B][2],'| calls',b[B][0],'kB a row %.0f'%b[B][1],flush=True)
