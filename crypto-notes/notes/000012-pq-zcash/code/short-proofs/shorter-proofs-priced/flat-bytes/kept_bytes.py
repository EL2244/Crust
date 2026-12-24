# On-chain bytes a payment at 910 a block, at a varying load, at 75 and (one row only) at 16. Standard signer (SLH-DSA-128f), then our signer S0.
# The original block proof ("lists") has 1,024 slots at coding time x1, or 128 slots at x3. The one-row block proof is counted by one_row.py,
# except on sets A and U, which take the means of the proofs made for set A.
# The varying load is an estimate that applies W's ratios to every row: (948-673)/(869-673) = 1.403 on lists, 163/118.6 = 1.375 for one row.
import sys;sys.path[:0]=['../../../shared/flat-counts','../../../shared/ledger-readings']
from block_bytes import job
from one_row import sizes
import re
from multiprocessing import Pool
ROW=[('W',673,72411,None,134),('W, layout savings',654,66629,44195,134),('A',654,58034,39484,133),('U',521,58034,39484,133),('C',447,54398,34329,128)]   # own bytes, lanes with each signer, bits
c=lambda fs,a,b,v:'%d; %d; %d'%(round(fs+a/.91),round(fs+v*a/.91),round(fs+b/.075))
if __name__=='__main__':
    J=sorted({('J',0,32,1,p,n,r[4],32,ab) for r in ROW for p in r[2:4] if p for n,ab in((1024,1),(128,3))}); S=sizes()
    means=re.findall(r'^a, keyed.*entry R-61337-(\d+): mean (\d+)',open('../../../shared/keccak-block-proof/means.out').read(),re.M); assert {16,80,912}<={int(n) for n,_ in means}
    for n,b in means: S[58034,int(n)]=(int(b),)
    with Pool(2) as p: D={(a[4],a[5],a[6]):x/1e3 for a,x in p.imap(job,J)}
    for r in ROW: print(r[0],'| lists',[c(r[1],D[p,1024,r[4]],D[p,128,r[4]],1.403)+' (%.1f, %.1f KB)'%(D[p,1024,r[4]],D[p,128,r[4]]) for p in r[2:4] if p],'| one row',c(r[1],S[r[2],912][0]/1e3,S[r[2],80][0]/1e3,1.375)+'; %d'%round(r[1]+S[r[2],16][0]/16),flush=True)
