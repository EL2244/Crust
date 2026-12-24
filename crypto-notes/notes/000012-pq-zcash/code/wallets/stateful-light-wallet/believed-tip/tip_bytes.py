# Byte counts and waits of Section 4, at ten payments a second with five leaves each.
from math import ceil,log2
E,LAG,DAY=4096,511,86400//75          # blocks an epoch; lag of an anchor's epoch; blocks a day
PER=750; LEAVES=5                     # payments a block; leaves a payment
print('headers, 1,500 B each: %.2f MB a day'%(DAY*1500/1e6))
print('digests, 64 B a block, three tables of 1,024 blocks: %.2f MB a day'%(3*1024*64/1e6))
print('leaves of the open blocks: %.0f to %.0f MB (%d to %d blocks); longest wait for the epoch tree %.1f days'%(LAG*PER*LEAVES*32/1e6,(E+LAG)*PER*LEAVES*32/1e6,LAG,E+LAG,(E+LAG)/DAY))
print('tie: %d B (a path over %d bodies, and the hash of the transparent part)'%(32*(ceil(log2(PER))+1),PER))
print("path from an epoch's digests to the digest root: at most %d B (a tree of depth 32)"%(32*(32-12)))
for rate in(1,.97):
    age=90*DAY; cap=1.06*age+64
    print('checkpoint 90 days old, chain at %.2f of the nominal rate: cap less length, plus an anchor 15 deep: %.2f epochs'%(rate,(cap-rate*age+15)/E))
