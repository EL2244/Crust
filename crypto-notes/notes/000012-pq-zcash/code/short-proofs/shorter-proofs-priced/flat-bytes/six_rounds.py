# Six-round payment proof by coding bound: U half the distance, J Johnson lists on the exponent-7 count, T on the cubic count.
# eps_1 <= 2^-111.9 (b_1 = 19), eps_6 <= 2^-110.9, 59-byte digests. Tuples: bytes, mu, s, m, t, A, list, calls, places, MB; then block proofs and kept bytes.
import sys;sys.path[:0]=['../../../shared/flat-counts','../../../shared/ledger-readings']
from joint_set import *
import list_proof as l
from block_bytes import job
def leaf6(bl,ct,mu,reg,s,m,E7=110.9,k0=None,m3=None,t0=None,N=65536,st0=None):
    for t in range(t0 or 40,260):
        kk=k0 or 1604+ceil(t/mu);k=kk*mu
        if reg=='U': A=(N+k+1)//2;E=N;L=1
        else: A,E=l.cnt(reg,k,N,m);L=l.lst(N,k,A)
        if t0 or t*lg(N/(A-1))>=E7: break
    if -lg(E*P(-16*s)+8*L*P(-128))<111.9: return None
    st=st0 or min((x for x in(64,128,256) if x>=t),key=lambda x:t*lg(N/x)+x);pl=sum(bl);wide=ceil(128*17/(16*(mu-1)));Mc=ceil(pl*16/mu);ms=[64,32,m3 or 4*len(bl)+1];lv=ceil(lg(N/st))
    Ps=[16*(5*x-4) for x in ms];msg=[32+1088+ct+64*st,2*s*k+Ps[0],Ps[1],Ps[2],16*kk+16*sum(x-1 for x in ms),2*(k+128*mu)]
    c0=32+2*(wide+2+s);col=c0+2*Mc;body=sum(msg)-64*t+24+t*(col+64*lv);mc=sum((y+32+(64 if i else 0))//136+1 for i,y in enumerate(msg));cc=ceil(c0/128)+ceil(2*Mc/128)
    return body,mu,s,m,t,A,L,mc+t*(cc+lv)+5,25*(mc+5)+t*(ceil(col/8)+9*(cc-1)+16*lv)-48,round(N*col/1e6)
print('base layout',leaf6([32]*21,17088,8,'U',8,0,k0=1664,m3=128,t0=151,N=65232,st0=151))
print('base layout, J',min(x for s in(10,11,12) for m in(4,6,8,12,16,24,32) for x in[leaf6([32]*21,17088,8,'J',s,m,k0=1664,m3=128,N=65448,st0=101)] if x and x[4]<=101))
J=[]
for reg,S in(('U',[(8,0)]),('J',[(s,m) for s in(10,11,12) for m in(4,6,8,12,16,24,32)]),('T',[(s,m) for s in(9,10) for m in(4,6,8,12,16,24,32,64)])):
    for nm,b,ct in(('128f',13,17088),('128s',5,7856),('S0',2,18384)):
        o=[min(x for mu in(8,4,2) for s,m in S for x in[leaf6([23]*(K//32)+[32]*b,ct,mu,reg,s,m)] if x and x[9]<=(200 if K<512 else 250)) for K in(128,256,512)];print(reg,nm,o,flush=True)
        w=[('U',0,16,0),('U',0,20,0)] if reg=='U' else [('J',0,32,1)]
        J+=[(*x,o[1][8],n,130 if reg=='U' else 134,32,ab) for x in w for n,ab in((1024,1),(128,3))]
for kap in(130,134): print('classical',kap,two(dict(ty=[dict(ep=[111.99,119.7,120.7,115.6,117.3,110.9],A=39260,k=12984,l=65536)],b=[19,18,18,18,18,20],d=[472]*6,K=[1]*6,om=480,nb=512,kap=kap,nm=255,sh=0,late=(0,))))
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(2) as p:
        for a,b in p.imap(job,J): print(*a,b,'kept',round(595+b/(910 if a[5]==1024 else 75)),flush=True)
