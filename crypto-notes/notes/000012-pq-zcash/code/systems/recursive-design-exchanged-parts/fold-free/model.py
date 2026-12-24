# Calls, bytes and relative proving time of a recursive step that verifies its children in full.
# Regimes: L multiplier test at the last level, P Johnson range with a clear last row, K cube-root radius (the 81, 104 and 128 KB builds of the recursive design). Query bits: J Johnson radius with a fixed slack, O the exponent-7 count.
import numpy as np,itertools
from math import log2,ceil,lgamma,log
C=lambda w:ceil(w/8)
def msg(w): # transcript step(s): 4 state words + <=124 words
    c=0
    while w>0: x=min(w,124); c+=C(x+4); w-=x
    return c
lb=lambda n,k:(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
def qbits(n,k,reg):
    r=k/n
    if reg=='K': return -log2(r)/3
    if reg=='J': return -log2(r)/2-0.003
    m=max(3,int((2**60*3*r**1.5/n**2)**(1/7)-.5)); return -log2(r)/2-log2(1+1/(2*m))
def tq(k,d,g,reg):
    for t in range(4,129):
        if t<<d>2*k and t*qbits(t<<d,k,reg)+g>=132: return t
def pin(k,d,g,w,mu=16):  # last level on the multiplier test: best (t,r)
    o=[]
    for t in range(8,40):
        n=t<<d; A=int(n*2**(-(132-g)/t))+1
        if A>=n//2: break
        for r in range(8,(A-k)//3+1):
            if k+3*mu-1+r<=A and (r+1)*(log2(w)-64)+lb(n,k+2*r+1)-lb(A-r-1,k+r)<=-132: o.append((t,r)); break
        if len(o)>=2: break
    return o
def tail(k0,reg,gs,dmax=14):
    "levels after 0 on a row of k0 elements: (calls, words, encoded words, tries, text)"
    out=[]; m=ceil(log2(k0))
    if reg=='L':
        for ka in (3,4,5):
            k=ceil(k0/2**ka/16)*16
            if k>1400: continue
            for d in range(10,dmax+1):
                for g in gs:
                    for t,r in pin(k,d,g,3<<ka):
                        lf=3<<ka; rd=ka+4+ceil(log2(lf))+ceil(log2(k+r))-4
                        out.append((t*(C(lf+1)+d)+1+1+C(2*r+2)+msg(k+r+1)+msg(3*k//16)+msg(k+48)+2*rd+2, t*(lf+4*d)+4+k+r+1+3*k//16+k+48+6*rd,(t<<d)*lf,2**g,(ka,d,t,g,k,r)))
        return out
    rq={'P':'O','K':'K'}[reg]
    out.append((msg(3*k0+1)+2*m,3*k0+1+6*m,0,0,('clear',k0)))
    for kas in [(a,) for a in (3,4,5)]+[(a,b) for a in (3,4,5) for b in (3,4)]:
        for ds in itertools.product(range(10,dmax+1),repeat=len(kas)):
            for g in gs:
                k=k0;c=w=e=0;tx=[]
                for ka,d in zip(kas,ds):
                    k=ceil(k/2**ka); t=tq(k,d,g,rq)
                    if not t: break
                    lf=3<<ka; c+=t*(C(lf+1)+d)+t//16+3; w+=t*(lf+4*d)+8; e+=(t<<d)*lf; tx.append((ka,d,t,g))
                else: out.append((c+msg(3*k+1)+2*m,w+3*k+1+6*m,e,len(kas)*2**g,(tx,k)))
    return out
def par(o,cost): # pareto calls vs time
    o=sorted(o,key=lambda x:(x[0],cost(x)));r=[];b=1e9
    for x in o:
        if cost(x)<b-1e-4: r.append(x); b=cost(x)
    return r
# the time model has one weight for blocks and one for encoded words, fitted to three variants of the recursive design: blocks, level-0 rows, later encoded words, grinding tries, and the time of a step
# in units of the 81 kB step (short-proofs/self-verifying-proof-coding/times.out)
fit=[(3968,48<<13,(16<<13)*96,2**21+2**16,1.0),(5376,55<<13,(35<<12)*48+(26<<12)*24,2**19*2+2**17,1.20),(6592,63<<14,(44<<13)*48+(33<<13)*24,2**21+2**19,2.28)]
G=3.75e-8  # assumed cost of one grinding try, in steps
A=np.array([[f[0]/1e3,(f[1]*63+f[2])/1e7] for f in fit]);y=np.array([f[4]-G*f[3] for f in fit]);co=np.linalg.lstsq(A,y,rcond=None)[0]
print('fit',co.round(3),'resid',(A@co-y).round(2)); co=co.tolist()
T=lambda B,n0,e,tr,lw=63:co[0]*B/1e3+co[1]*n0*lw/1e7+co[1]*e/1e7+G*tr
base={'L':(1.0,80864,560e3),'P':(1.20,104232,620e3),'K':(2.28,127880,680e3)}  # step time, bytes, estimated words of the matrix key
def main(B,reg,ds,key=0,xmsg=(0,0),R=52): # key: words of a key tree opened at level 0; xmsg: more calls and words
    k0=4*B;b=ceil(log2(B));o=[]
    tt=tail(k0,reg,(16,18,19),13); f=lambda x:co[1]*x[2]/1e7+G*x[3]; tl=par(tt,f)+[(x[1],x[0])+x[2:] for x in par([(x[1],x[0])+x[2:] for x in tt],f)]
    for d in ds:
        for g in (19,20,21):
            t=tq(k0,d,g,{'L':'J','P':'O','K':'K'}[reg])
            if not t or t>64+64*(reg=='K'): continue
            fr=9+25+3+25+2*(b+8+1+8+1+7)+4+ceil(t/16); fw=66+189+18+192+6*(b+8+1+8+7)+3
            for x in tl:
                c=fr+t*(C(R+12)+d)+x[0]; w=fw+t*(R+11+4*d)+x[1]; s=0
                if key: lw=ceil(key/k0); c+=t*(C(lw+1)+d)+3; s=t*(lw+4*d)
                o.append((c+xmsg[0],w+s+xmsg[1],T(B,t<<d,x[2],x[3]+2**g,R+11),s,(d,t,g),x[4]))
    return o
def app(NW,reg,n,lr): # side proof: key rows kr, honest code at rate about 2^-lr; n children
    o=[]
    for kr in (32,64,128,256):
        k0=ceil(NW/kr/256)*256
        for g in (16,18,20):
            t=ceil((132-g)/lr); d=ceil(log2(k0*2**((132-g)/t)/t))
            for x in par(tail(k0,reg,(14,16,18),14),lambda x:co[1]*x[2]/1e7+G*x[3]):
                c=n*(t*(C(kr)+d)+1+4)+x[0]+20*5+(n-1)*10+25+2*(int(log2(kr))+n-1)+6
                o.append((c,co[1]*x[2]/1e7+G*(x[3]+2**g),(kr,k0,d,t,g),x[4],round((t<<d)*kr*8/1e9,1)))
    return par(o,lambda x:x[1])
if __name__=='__main__':
    for reg,B,ds in (('L',3968,(13,)),('P',5376,(13,)),('K',6592,(14,))):
        print('calib',reg,[ (x[0],x[1]*8,round(x[2],2),x[4],x[5]) for x in par(main(B,reg,ds),lambda x:x[2])][:5])
    for reg in 'LPK':
      for lr in (6,8,10):
        a=[x for x in app(base[reg][2],reg,2,lr) if x[1]<.12][0]; a1=[x for x in app(base[reg][2],reg,1,lr) if x[1]<.12][0]
        print(reg,'rate 2^-%d'%lr,'side proof, two children',a[0],round(a[1],3),*a[2:],'one child',a1[0])
        res=[]
        for B in range(4096,10241 if reg=='K' else 8193,128):
            for x in main(B,reg,(12,13,14)):
                zone=64 if x[4][1]<=64 else 128
                if 2*(x[0]+3)+a[0]+60+zone+125<=B: res.append((x[1]*8,x[2],B,x[0],x[4],x[5]))
        for x in par(res,lambda x:x[1])[::3][:9]: print('   wire',x[0],'x%.2f'%(x[0]/base[reg][1]),'main time x%.2f'%(x[1]/base[reg][0]),'B',x[2],'child',x[3],x[4],x[5])
