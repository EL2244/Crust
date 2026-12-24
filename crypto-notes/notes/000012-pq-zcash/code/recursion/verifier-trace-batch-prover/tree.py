#!/usr/bin/env python3
# Derives the comparisons and estimates of the cost table and of Sections J and K from the measured times in
# wide.out, witness.out and baseline.out, and the call counts in counts.out. Times per wallet proof are in milliseconds.
import re
def read(f,key):
    o={}
    for l in open(f):
        m=re.match(key,l)
        if m: o[m.groups()]={k:float(v) for k,v in re.findall(r' (?:m?s )?([a-z][a-z ]*?) ([0-9.]+)',l[m.end():].split('steps:')[0])}
    return o
W=read('wide.out',r'(\d+ \w+): shape (\d+)'); P=read('witness.out',r'(\d+ \w+):'); B=read('baseline.out',r'(\S+) tier (\d)'); C=read('counts.out',r'(\d+ \w+):')
steps={k.strip():float(v)/1e3 for k,v in re.findall(r'([^;:]+?) ([0-9.]+) ms',[l for l in open('wide.out') if l.startswith('112 small: shape 1')][0].split('steps:')[1])}
ns=float(re.search(r'grinding trial ([0-9.]+) ns',open('wide.out').read())[1])*1e-9
G={'1':[17,15,14,12],'2':[17,15,14,12],'3':[16,14,14],'4':[22,15,14,12],'6':[17,15,14,12]}
# a proving time with the grinding of the timed run replaced by its mean
def prove(b,s): w=W[b,s]; return w['prove']-w['grinding']+ns*sum(2**g for g in G[s])
n=lambda b:int(b.split()[0]); tuned=lambda b:P[b,]['tuned']/n(b); base=lambda r,t,k='total':B[r,str(t)][k]
# Row 4 grinds more than row 1, and its level-0 code is shorter by four strata of 214. The difference is below the spread of the timed runs, so we compute it.
ROW4=ns*(2**22-2**17)-4/214*steps['trace and commitment']
print('mean grinding: row 1 %.1f ms, row 4 %.1f ms; row 4 less row 1 in all: %.1f ms'%(1e3*ns*sum(2**g for g in G['1']),1e3*ns*sum(2**g for g in G['4']),1e3*ROW4))
print('112 small, us per block: '+', '.join('%s %.2f'%(k,1e6*v/131072) for k,v in steps.items()))
# The parts of an upper merge that are only sketched. The column step has the form of step 3, a sumcheck on a committed table against weights,
# and needs two passes over the message bits, 4 of a block's 104 slots, each like the pass that gives f0.
COLUMN=steps['step 3']+2*4/104*steps['f0']
# Four wide children take more calls to verify than four of the baseline's. We charge these at the tuned witness phase's time per call.
EXTRA=(4*W['112 small','4']['calls']-base('four',2,'calls'))*P['112 small',]['tuned']/C['112 small',]['calls']
print('allowances for an upper merge: column step %.3f s, further calls in the witness phase %.3f s'%(COLUMN,EXTRA))
# the witness phase of an upper merge: the base system's, for four children at tiers 2 and 3, scaled for large proofs as in the baseline's table
up={'small':[base('four',t,'witness')+EXTRA for t in (2,3)]}
for k,r in (('large','large44'),('large148','large148-36')): up[k]=[(u-EXTRA)*base(r,t,'witness')/base('small56',t,'witness')+EXTRA for u,t in zip(up['small'],(2,3))]
for b,s,s2,r,nb,c in (('112 small','1','4','small56',56,4),('88 large','1','4','large44',44,4),('72 large148','6','6','large148-36',36,3)):
    k=b.split()[1]; p=prove(b,s); p2=p+(ROW4 if s2=='4' else 0); w=tuned(b); bp=base(r,1)-base(r,1,'witness'); calls=C[b,]['calls']
    print('\n'+b,'against',r)
    print(' proof MB %.2f / %.2f; kB per wallet proof %.1f / %.1f; verifier calls per wallet proof %.0f / %.0f'%(W[b,s]['bytes']/1e6,base(r,1,'bytes')/1e6,W[b,s]['bytes']/1e3/n(b),base(r,1,'bytes')/1e3/nb,W[b,s]['calls']/n(b),base(r,1,'verifier calls')/nb))
    print(' first tier, proving alone %.2f / %.1f, gain %.1f; with the witness phase %.2f / %.1f, gain %.1f'%(1e3*p/n(b),1e3*bp/nb,bp/nb/(p/n(b)),1e3*(p/n(b)+w),1e3*(bp/nb+w),(bp/nb+w)/(p/n(b)+w)))
    print(' us per call: proving alone %.2f / %.1f; wide with the witness phase %.2f'%(1e6*p/calls,1e6*bp/base(r,1,'calls'),1e6*(p+w*n(b))/calls))
    own=(base(r,1)+base(r,2)/8+base(r,3)/56)/nb; bt=own-base(r,1,'witness')/nb+w
    print(' baseline tree %.1f with its own witness phase, %.1f with the tuned one'%(1e3*own,1e3*bt))
    f=1/(c-1); parts=[p2*(1+f)/n(b),w,(P[b,]['conversion']+COLUMN)*f/n(b)]; s_=[sum(parts)+u*f/n(b) for u in up[k]]
    print(' wide tree, %d children: proving %.1f, first witness phase %.1f, conversion and column step %.1f, upper witness phases %.1f-%.1f (%.2f-%.2f s each), sum %.1f-%.1f, gain %.1f-%.1f'%(c,*[1e3*x for x in parts],*[1e3*u*f/n(b) for u in up[k]],*up[k],*[1e3*x for x in s_],bt/s_[1],bt/s_[0]))
    print(' wide tree, us per call of the first tier %.1f-%.1f'%tuple(1e6*x*n(b)/calls for x in s_))
    print(' cores at 50,000 per second: wide %.0f-%.0f, baseline %.0f-%.0f, checks on arrival %.0f (%.0f with the tuned check)'%(*[5e4*x for x in s_],5e4*bt,5e4*own,50*P[b,]['check'],50*P[b,]['tuned check']))
print('\nthree children of row 1 at 128 bits, with the same allowances')
for b,r,nb in (('112 small','small56',56),('88 large','large44',44)):
    w=tuned(b); bt=(base(r,1)-base(r,1,'witness')+base(r,2)/8+base(r,3)/56)/nb+w
    s_=[(1.5*prove(b,'1')+(P[b,]['conversion']+COLUMN+u)/2)/n(b)+w for u in up[b.split()[1]]]
    print(' %s: sum %.1f-%.1f, gain %.1f-%.1f'%(b,*[1e3*x for x in s_],bt/s_[1],bt/s_[0]))
print('\nequal batches')
for b,s,r in (('14 small','3','small14'),('56 small','2','small56')):
    bp=base(r,1)-base(r,1,'witness'); print(' %s: gain %.1f, proof %.1f times as long, saving %.1f ms per wallet proof, or one second in %.0f'%(b,bp/prove(b,s),W[b,s]['bytes']/base(r,1,'bytes'),1e3*(bp-prove(b,s))/n(b),n(b)/(bp-prove(b,s))))
c4=W['112 small','4']['calls']; c=C['112 small',]; over=c['calls']-112*c['calls per wallet proof']; pad=c['blocks']-c['calls']
print('four children of row 4: %d of 131072 blocks; overhead %d calls and %d blocks of padding; left %d-%d, or %d-%d per child'%(4*c4,over,pad,131072-4*c4-over-pad,131072-4*c4-over,(131072-4*c4-over-pad)//4,(131072-4*c4-over)//4))
print('blocks left per wallet proof in the merge of 112: %d'%((131072-c['blocks'])//112))
# a wide merge of two at nu = 14: the column step scaled by the number of blocks, and the base system's witness phase for two children
t=prove('14 small','3')+COLUMN/8+P['14 small',]['conversion']+base('two',2,'witness')*2*W['14 small','3']['calls']/base('two',2,'calls')
print('merge of two: wide %.2f s, %d of 16384 blocks, %.0f kB; base system %.2f s, %.0f kB'%(t,2*W['14 small','3']['calls'],W['14 small','3']['bytes']/1e3,base('two',2),base('two',2,'bytes')/1e3))
