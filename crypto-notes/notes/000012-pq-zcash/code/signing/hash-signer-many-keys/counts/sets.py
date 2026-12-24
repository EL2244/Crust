# sets.py: bytes, calls and row blocks of each signer's circuit in the wallet proof, and the upload that follows.
# A row has 1,600 bits, a place is four rows (one 12-round call), a strip is 32 places and a row block is 64 strips; the rest of a payment takes 7 strips.
# Sets with fixed chains follow the layout of short-proofs/shorter-proofs-priced/payment-build (signer_plain.h, signer_searched.h):
# strips of ten chains, strips of three FORS trees, and strips that hold one leaf, one climb and some calls of the key stream.
import sys; sys.path.insert(0,'..'); import upload; from signer import SETS
ce=lambda a,b:-(-a//b)
def fixed(nm,n,s,v,k,a,h,L,f,sh,b1,b4,z=0):
    body=k*(s+a*n)+L*(v*s+h*n); sig=body+(80 if f==2 else 32+-body%16); se=f==4; ct=32*(2+2*L) if se else sig
    calls=1+k*(a+1)+b4+(f==2)+L*(3*v+b1+h+se)
    # ten chains: address, values (SE: only their XOR), ends, and where s > n the unread bytes of MX; AND rows of 8 lanes for the gates and the digits
    chain=ce(384+(8*s if se else 80*s)+80*n+80*(s-n),1600)+ce(80*n+64,512); assert 30+ce(chain,4)<=32
    fors=ce(384+(8*s if se else 0)+3*(64+8*n+(0 if se else 8*s+8*a*n)),1600); assert 3*(a+1)+ce(fors,4)<=32
    glue=b1+ce(384+8*n*(h+3),1600)+(3 if f==3 else 2)   # blocks of the leaf; address, siblings, message and outputs; adders and their sums
    q=max(q for q in range(32) if b1+h+se+q+ce(glue+q+1,4)<=32); st=ce(ct+40*z,136*q)+1   # one more for the port key's stream
    strips=L*ce(v,10)+ce(k,3)+max(L+2+(f==2),st); be=ce(strips+7,64); c=32 if z else ct
    print('%-7s sig %d ct %d calls %d | rows: chains %d, trees %d; stream calls a strip %d; strips %d blocks %d | kB %s'%(nm,sig,c,calls,chain,fors,q,strips,be,upload.cells(be,c,1024 if z else 1088)),flush=True)
for nm in SETS:
    if SETS[nm][7]!=1: fixed(nm,*SETS[nm])
fixed('S0 Z',*SETS['S0'],1); fixed('P0 +8',16,22,68,30,8,5,13,0,40,9,9)   # P0 for 2^38 keys
# SLH-DSA, as in S1 of flat-ledger-theorems-details: a strip for each chain, two places for each other call, with 15% for copies
for nm,n,h,d,a,k,ct in(('128f',16,66,22,6,33,17088),('128s',16,63,7,12,14,7856)):
    ln=2*n+3;T=lambda m:ce(m*n+n+33,136);o=1+k*(a+1)+T(k)+d*T(ln)+h;assert ct==n*(1+k*(a+1)+h+d*ln)
    s=d*ln+ce(int(o*2*1.15)+ce(ct,136)*2,32);be=ce(s+7,64);print(nm,'calls',o+15*d*ln,'strips',s,'blocks',be,'kB',upload.cells(be,ct))
# mean length of the searches for a counter
def tries(v,d,bits,ok):
    f={0:1}
    for i in range(1,v+1):
        g={}
        for s,x in f.items():
            for a in range(4):
                if ok(i,s+a): g[s+a]=g.get(s+a,0)+x
        f=g
    return 2**bits/f[d]
print('tries: R13 %.1f, A18 %.1f'%(tries(64,72,128,lambda i,s:abs(s-9*i//8)<=8),tries(70,105,144,lambda i,s:1)))
