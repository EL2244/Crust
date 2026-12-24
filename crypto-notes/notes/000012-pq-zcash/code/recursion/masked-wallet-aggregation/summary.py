# summary.py levels.out : fewest bits by class of level, the check A > k + 2e, rounds of Pi, cost of locating errors row by row, table of levels.
# The line "cited bound only" is what the closed form of Theorem 5.12 of ePrint 2026/2056 guarantees for the sampled levels, with no list charged.
import re,sys
from math import log2,sqrt
n=0; C={}; pr=[]; det={}; rows={}; pi=[]
def m(k,v): C[k]=min(C.get(k,999),v)
for s in open(sys.argv[1]):
    x=re.match(r'n(\d+) .*PB(\d+) .*pads(\d+) draws(\d+)',s)
    if x: n=int(x[1]); LN=(n-1).bit_length(); pi.append(1+5*(LN+1)+61+11+24*(LN+22)+1+21+2+8); rows[n]=[]; det[n]=0
    x=re.match(r' +L(\d) R(\d) N(\d+) k(\d+) t(\d+) g(\d+),(\d+) a(\d+) j(\d+) D(\d+) J(\d+) smp (\S+) fold (\S+) \S+ pts (\S+)',s)
    if x:
        l,R,N,k,t,gq,gf,a,j,D,J=map(int,x.groups()[:11]); c='0' if l==0 else 'mid'; m(c+' samples',float(x[12])); m(c+' folds',float(x[13])); m(c+' points',float(x[14])); e=R*j; assert a+(R-1)*j>k+2*e
        w=32 if l==0 else 2**R; M=2**(N-1).bit_length(); det[n]+=w*(2*e*e+e+M*((2*e).bit_length()+1))
        pr.append((max(min(128+gf-log2(8/3*N*N*(o+.5)**3/(k-1)+2),gq-t*log2((1+.5/o)*sqrt((k-1)/N))) for o in range(3,400)),n,l)); rows[n].append(f'{R}, {N>>10}, {k}, {t}; {gf}, {gq}; {a}, {j}, {D}')
    x=re.match(r' +L(\d) R(\d) N(\d+) k(\d+) t(\d+) g(\d+),(\d+) r(\d+) A(\d+)',s)
    if x: l,R,N,k,t,gq,gf,r,A=map(int,x.groups()); assert A>k+3*r; det[n]+=2**R*(2*r*r+r+2**(N-1).bit_length()*8); rows[n].append(f'{R}, {N>>10}, {k}, {t}; {gf}, {gq}; {A}, {r}')
print(C); print('rounds of Pi',min(pi),max(pi),'step 1',137-log2(27)); print('row-by-row locating, lg products',{k:round(log2(v),2) for k,v in det.items()}); print('cited bound only, sampled levels',min(pr),max(pr)); print('e/q',128-log2(46784))
for k,v in rows.items(): print('|',k,'|',' | '.join(v[:-1]+['']*(4-len(v))+v[-1:]),'|')
