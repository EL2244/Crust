# Rows, body and hash calls of a cap, by the layout and the format of cap/layout.h and cap/cap.h. Run alone, it compares them with the proofs in cap/sizes.out.
import os,re
from math import ceil,isqrt
root=lambda x:isqrt(x-1)+1
LENGTHS=(216,58,193,244,127,64)   # the six vectors of a fold, for slots of 1,984 calls
def cap_size(n,N,t=44):   # bounds on contents and on cards other than the top's
    m=N+1; d0=root(4*m+2); d=root(2*n+2*N+6); cb=ceil(m/64); lb=ceil(n/64); ce=2*n+20*m
    w=[2*x-2 for x in LENGTHS]+[2*d0-2]*2+[126]+[2*d-2]*2
    g=4*(31+13*cb+2*lb+ceil(ceil((64+ce)/136)/64))+2*cb+ceil((2*d0+320+128)/512)*lb+ceil((50+sum(w))/768); m3=g//32+2; g+=2
    ms=[96+ce,16*640,16*(w[0]+w[6]),16*(w[1]+w[7]),16*(w[2]+2),16*w[3],16*w[4],16*(w[5]+w[8]),16*w[9],16*w[10],32,16*316,16*156,16*(5*m3-4),16*(1624+93+m3),2*7008]
    body=sum(ms)+t*(126+2*g+16+640)+64*(64-t)
    calls=t*((2+16*ceil(g/64)+(g-64*ceil(g/64)+67)//4)//17+1+10)+31+sum((x+39+64*(i==0))//136+1+(i>0) for i,x in enumerate(ms))
    return 64*g,body,calls
if __name__=='__main__':
    lines=open(os.path.dirname(os.path.abspath(__file__))+'/cap/sizes.out').readlines(); assert len(lines)==11,'cap/sizes.out has a line for each of eleven blocks'
    for l in lines:
        k,n,N,r,b,c=map(int,re.search(r'batches (\d+).*shape \((\d+), (\d+)\): rows (\d+).*body (\d+) B, Check (\d+)',l).groups()); print(k,'batches, shape',n,N,cap_size(n,N),'as proved' if cap_size(n,N)==(r,b,c) else 'DIFFERS'); assert cap_size(n,N)==(r,b,c)
