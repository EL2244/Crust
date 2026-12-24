# joined.py product.c id out.c [product.w out.w] : one circuit with four public words for both statements. A further call hashes the eight public words of a product file, and its output is the statement
import sys,os,array
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/flat-proof'))
from product import rd
from sample_circuit import compress,IK,T,LF,M,K,OUT,FL
F=FL|4<<32
def join(p,id):
    h,S=rd(p); c=1<<h[4]; t=h[5]; n=h[2]+c   # the call is block t; the blocks after it stay aligned to the copies
    def ren(x):
        b,w=x>>8,x&255
        if b==0 and (M<w<M+5 or K<=w<K+4): return t<<8|(w-1 if w<K else w-4)
        return x+(c<<8)*(b>=t)
    S=[[[(ren(e[0]),*e[1:]) for e in r] for r in s] for s in S]
    E=[[(t<<8|T,1)],[(t<<8|LF,1),(M,F)]]+[[(t<<8|K+i,1),(M,IK[i])] for i in range(4)]+[[(t<<8|OUT+i,1),(M+1+i,1)] for i in range(4)]
    S[35]+=[[(x,*[v*(i==j) for i in range(3)]) for j,q in enumerate(E[r:r+3]) for x,v in q] for r in range(0,len(E),3)]
    o=array.array('Q',[id,0,n,h[3],h[4],t+c,1,n])
    for R in S:
        o.extend([len(R),sum(map(len,R))]); k=0
        for r in R: k+=len(r); o.append(k)
        for r in R:
            for e in r: o.extend(e)
    return o.tobytes()
def wit(h,id,x):
    x=array.array('Q',x); nw,t=h[3],h[5]; m=list(x[M+1-T:M+5-T])+list(x[K-T:K+4-T]); d=compress(IK,m,F); z=[0]*(nw<<h[4])
    z[LF-T]=F; z[M-T:K+4-T]=m+IK; z[OUT-T:OUT+4-T]=d; x[M+1-T:M+6-T]=array.array('Q',d+[id]); x[K-T:K+4-T]=array.array('Q',[0]*4)
    return (x[:nw*t]+array.array('Q',z)+x[nw*t:]).tobytes()
if __name__=='__main__':
    a=sys.argv; p=open(a[1],'rb').read(); open(a[3],'wb').write(join(p,int(a[2])))
    if a[4:]:
        h=array.array('Q',p[:64]); f,u=open(a[4],'rb'),open(a[5],'wb')
        while x:=f.read(8*h[2]*h[3]): u.write(wit(h,int(a[2]),x))
