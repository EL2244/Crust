# power sums with a witness: one upload, at most 61,440 rows, a path of 240 symbols a row, seeded r'; MB
from math import ceil
key=lambda S:2*2048*50/8+(2*S-1)*2*2048*43/8
def tab(by,Q,J,S):
    N=by*8/15.875; best=9e9
    for b in range(320,524289,64):
        a=ceil(N/(b-(240 if J else 0)))
        if a>61440: continue
        lo=26 if a<=6e4 else 27
        best=min(best,a*(lo+16)/8+Q*b*(18+29/S)/8+((Q+J-1)*b*2 if J else 0)+3712)
    return best
def ses(tabs,J): return min(key(S)+sum(tab(by,Q,J,S) for by,Q in tabs) for S in (1,2,4,8))/1e6
for Q in (1,4,16): print('Q',Q,'64 / 256 / 1,024 MiB, J = 0, 5:',[tuple('%.2f'%ses([(by,Q)],J) for J in (0,5)) for by in (2**26,2**28,2**30)])
# four sessions a day; assumed load: two tables of 1,210 B (4 needs) and 560 B (2 needs) a payment, covering 1.39 session ranges of 288 blocks (recent blocks) or 14.2 (an epoch of 4,096)
for r in (10,100):
    for nm,cov in (('recent blocks',1.39),('epochs',14.2)):
        t=[(r*21600*cov*1210,4),(r*21600*cov*560,2)]
        print('rate',r,nm,'a day:',' | '.join('J %d one key set %.1f, one a table %.1f'%(J,4*ses(t,J),4*sum(ses([x],J) for x in t)) for J in (0,5)))
