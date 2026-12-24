# tables.py : writes tables.h, the parameters and constants of format 85 (k = 16, so two points zeta_a = z + om(2 a))
import os,sys
os.chdir(os.path.dirname(os.path.abspath(__file__)));sys.path.insert(0,'../../../shared/aes-signer/device')
from kernels import *  # the shared generator: fields, the symbol basis EP and the constants of the AES relation
p=dict(zip('FMT N HT K JW TB RM ETA SHL LL_ G1 GB CAP NZ_'.split(),next(map(int,l.split()[1:]) for l in open('../reference/formats.txt') if l.split()[1]=='85')))
rows=(31+4+10+2*p['NZ_']+1)//2  # 31 elements of wires and the pads, two to a row
top=p['K']+p['LL_']+p['K']//p['JW']-1+p['TB']  # coefficients in a row
def N(i,x):  # the basis polynomial N_i at x: the product of W_b over the bits b of i, where W_0 = x and W_(b+1) = W_b^2 + W_b
    r=1
    while i:
        if i&1:r=lm(r,x)
        x=lm(x,x)^x;i>>=1
    return r
def basis(U,B):  # the products u b, and the coordinates on them of the powers of X
    V=[km(u,b) for u in U for b in B];s,_=inv(V,64);return V,[s(1<<i) for i in range(64)]
def kinv(a):
    r=1
    for i in range(63):a=km(a,a);r=km(r,a)
    return r
def power(a,n):return km(a,power(a,n-1)) if n else 1
z=1<<64;zeta=[z,z^BE[1]]
TE=G+[km(W,g) for g in G];te,_=inv(TE,16)  # symbols as a + b W over the AES field
C2W,FC=basis([1,BE[16],BE[32],km(BE[16],BE[32])],TE);DI,DC=basis([N(4*q,z) for q in range(4)],EP);PK,CK=basis([1<<j for j in range(8)],G)
XB=[lfr(2,64-8*j) for j in range(8)];XB+=[lm(lfr(z,128-8*j),kinv(power(x,63))) for j,x in enumerate(XB)]
# RH: N_i for i >= 16 as a sum of symbols times N_0 .. N_15 at the points; entries (target | i << 8, symbol), in the order of the symbols
RH=sorted((cmb(DC,N(i&~3,z))>>16*q&65535,i<<8|4*q+i%4) for i in range(16,top) for q in range(4))
row=lambda c,r:sum((x>>r&1)<<b for b,x in enumerate(c))  # row r of the bit matrix with columns c
nib=lambda c:[sum((row(c,r)>>4*q&15)<<8*q+4 for q in range(4)) for r in range(16)]  # rows spread out, a nibble to a byte
br=lambda v:'{'+','.join(map(str,v))+'}';L1=lambda x:'{'+K(x>>32*i&0xffffffff for i in range(4))+'}';Ls=lambda v:br(map(L1,v))
p.update(ROWS=rows,GR=(rows+p['JW']+p['ETA']+31)//32,TT=bk(BE[7]),OMG=bk(BE[1]),NRH=len(RH),NR1=len(RH))
o='enum{%s};\n'%','.join('%s=%d'%x for x in p.items())
o+='static const L TE[]=%s,ZF[]=%s,TZ[]=%s,SW[]=%s,KI[]=%s,XB[]=%s,SQX=%s;\n'%(Ls(TE),Ls(lfr(z,j) for j in range(8)),Ls([N(2,zeta[0]),N(2,zeta[1]),N(4,z),BE[1],BE[2]]),Ls(lm(N(i//2*4,zeta[i&1]),BE[i&1]) for i in range(8)),Ls(map(kinv,BE[:2])),Ls(XB),L1(lfr(2,63)))
o+='static const u64 C2W[]=%s,FC[]=%s,PK[]=%s,DI[]=%s,DC[]=%s,DU[]=%s;\n'%(*map(K,(C2W,FC,PK,DI,DC)),K(lfr(du(1<<8*j),8*i) for i in range(8) for j in range(8)))
o+='static const u32 MU[8][2]=%s;\n'%br('{%du,%du}'%(x&0xffffffff,x>>32) for g in G for x in[cmb(CK,km(g,1<<8))])  # bytes of g X^8
o+='static const u16 DD[16]=%s,RH[][2]=%s;\n'%(br(x for j in range(8) for x in(LC[j],ef(LC[(j+1)%8],7)|ef(LC[(j+7)%8],1)<<8)),br(br((a,s)) for s,a in RH))
o+='static const u8 FR[8][8]=%s;\n'%br(br(ef(1<<i,j) for i in range(8)) for j in range(8))
# TW: products by be_0 .. be_11 and by the basis symbols, then the change from the basis EP to TE. TS: the middle ones again, rows r and r + 8 in one word
o+='static const u32 TW[29][16]=%s;\n'%br(K(nib(c)) for c in[*map(col,BE[:12]+EP),list(map(te,EP))])
o+='static const u16 BS[12]=%s;static const u32 TS[16][8]=%s;\n'%(br(map(co,BE[:12])),br(K(row(c,r)|row(c,r+8)<<16 for r in range(8)) for c in map(col,EP)))
open('tables.h','w').write(o)
