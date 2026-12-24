# Section G: bytes, linking of addresses, scan times from scan/time.out, and where the bounds end
import re
from math import log2, sqrt
from pathlib import Path
SETS={512:(768,800,138.8),768:(1088,1184,164.8),1024:(1568,1568,174.8)}   # ciphertext, key, -log2 of the failure rate (FIPS 203)
print('bytes: envelope, scan stream, body, body without the memo, two cells, address')
size={}
for s,(ct,ek,_) in SETS.items():
    c=ct+32+16; stream=128+40+c; body=1+stream+48+528+17; size[s]=(stream,body)
    print(' ',s,c,stream,body,body-528,2*body-18+32,32+3+16+32+ek+16)
g=8
print('four addresses share a key: %.3f; addresses that show all keys: %.1f'%(1-7*6*5/g**3,sum(g/i for i in range(1,g+1))))
day=100*86400
print('at 100 cells a second')
for name,n in(('day',day),('year',365*day)): print('  %s: bodies %.1f GB, stream %.1f GB'%(name,n*size[1024][1]/1e9,n*size[1024][0]/1e9))
for s,code,us in re.findall(r"ML-KEM-(\d+), (\w+) code\n  four trials, a stranger's cell +([\d.]+)",(Path(__file__).parent/'scan/time.out').read_text()):
    h=day*float(us)/3.6e9; print('  %s %s: %s us a cell; a day takes %.0f min (%.2f h), a year %.0f h, a day for eight accounts %.1f h'%(s,code,us,60*h,h,365*h,8*h))
print('reading a memo, 10 Keccak permutations, at the rate of the 23 that the trials make outside In')
for s,code,four,alone in re.findall(r"ML-KEM-(\d+), (\w+) code\n.* ([\d.]+) us\n.*\n  In alone +([\d.]+)",(Path(__file__).parent/'scan/time.out').read_text()): print('  %s %s: %.1f us'%(s,code,(float(four)-float(alone))*10/23))
nW,n,qD,qS,sigma=2**30,2**40,2**74,2**80,2**-248; nK=g*nW
print('queries (log2) at which a term reaches 1')
print('  collisions and Twin: Theorem 2 %.2f, Theorem 3 %.2f'%(-log2(3/2**256+sigma/2)/2,-log2(1/2**257+sigma/2)/2))
print('  part of the KEM term for G\' %.1f, guessing a key %.1f'%(256-log2(4*nK*n),256-log2(4*n)))
print('fixed terms (log2): memos %.1f, nonces %.1f, trials %.1f, nullifier tests %.1f'%(log2(n)-128,2*log2(n)-193,log2(qD*(9*g*sigma+2**-232)),log2(qS)-256))
for s,(_,_,d) in SETS.items(): print('  failures,',s,': one wallet %.1f, all fixed wallets %.1f, all payees %.1f, honest payments %.1f'%(d-log2(g),d-log2(nK),(d-log2(g/2))/2,log2(n*nK)-d))
print('factor on the Module-LWE advantage: 2^%.1f'%log2(24*nK*n))
