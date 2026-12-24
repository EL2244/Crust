# Bits of the last coin and of the multiplier seeds, and transcript steps, for shapes of the BLAKE3 row
from math import comb,log2
for d,t,w,m,rho,gq in [(6,28,5,41,5,8),(7,24,4,49,6,10)]:
    k=t+1+m;dl=rho-1;A=k+3*dl+1;N=t<<d
    print((d,t,w,m,rho,gq),'last %.2f'%(gq-t*log2((A-1)/N)),'seeds %.1f'%(rho*(128-log2(w+2))-log2(comb(N,k+2*dl+1))+log2(comb(A-rho,k+dl))),(A-1)**t<<132<=N**t<<gq,'steps',1+(t+1)//2+-(-(k+dl)//4)+31+(w-1).bit_length()+-(-k//4))
