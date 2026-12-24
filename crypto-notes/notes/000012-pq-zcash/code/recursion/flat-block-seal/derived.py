# Figures that follow by a line of arithmetic from the outputs in this folder.
from math import exp, factorial
from size_model import *
rows={tuple(f[:3]):f for f in map(str.split,read('least_blocks.out').split('\n')) if len(f)>4 and f[3]=='K'}
val=lambda f,k,i=1:float(f[f.index(k)+i])
info={(int(c),f):(list(map(int,l.split(', '))),int(k)) for c,f,l,k in re.findall(r'form (\d+) (\S+) W.*\n.*\n  left operands \[(.*?)\].*check wires (\d+)',read('gate_form.out'))}
print('main case: transactions, K, kB, bytes and core-seconds a transaction, delay saved by streaming, room for entry cuts and its share, deadlines missed with a quarter in reserve')
for n in 10,100,1000,7500:
    f=rows['base',str(n),'35'];K=int(f[4]);c=int(val(f,'cuts'));t=.75*K
    print(' ',n,K,f[6],round(float(f[6])*1e3/n/K,1),round(2**35*30e-9/n,2),'%.0f%%'%(100-100*val(f,'min')/val(f,'min',2)),c,'%.2f%%'%(100*c/n/K),'%.0f%%'%(100*(1-sum(exp(-t)*t**i/factorial(i) for i in range(K)))))
m=ceil(n*K/1024);print('segments in use',m,'hit by that many scattered cuts',round(m*(1-(1-1/m)**c)))
rng=lambda k,sel:(min(val(f,k) for r,f in rows.items() if sel(r)),max(val(f,k) for r,f in rows.items() if sel(r)))
print('hash state, GB: middle',rng('state',lambda r:r[0]=='base' and r[2]=='35'),'high',rng('state',lambda r:r[0]=='base' and r[2]=='38'))
print('all cases: tail',rng('tail',lambda r:1),'rounds in P1',rng('rounds',lambda r:r[0]!='p2'))
g=[float(x) for x in re.findall(r'(?:1|512), ([0-9.]+)',re.search('grow 35 .*',read('least_blocks.out'))[0])];print('growth per doubling of K, kB',round((g[-1]-g[0])/9,1))
x=rows['base','10','35'];BP=17.732;print('Tachyon: 17.7 kB over',x[4],'blocks',round(BP/int(x[4]),2),'; seal over it',round(float(x[6])/BP,1))
print('drop-outs at q = 36:',round((64/63)**36,2),round(.9**-36,1))

KN=dict(re.findall(r'jobs (\d+), median: ns per instance.* all (\S+)',read('kernels.out')))
for form in 'depth-4','depth-8','gates':
    e=sum(info[1466,form][0]);print(form,': left operands',e,'; kernel, ms a wallet proof',*(round(e*float(t)*1e-6,1) for t in KN.values()))
print('merge prover, ms a wallet proof',round(MERGE,1),'; middle budget at 7,500:',round(2**35*30e-6/7500))
J={int(j):float(a) for j,a in re.findall(r'merge jobs (\d+) .* all (\S+)',read('timings.out'))}
print('core time against one job alone: merge',*('%d jobs %.2f'%(j,a/J[1]) for j,a in J.items() if j>1),'; kernel %.2f'%(float(KN['16'])/float(KN['1'])))
print('P2: ns per left operand at depth 10',round(3400*30/(10*960*2+8*1280),1))

for K,form,N,body,w,st,co in re.findall(r'shape (\d+) (\S+) (\d+) .*\n((?:{.*\n)+).*W GB (\S+).*\n.*stateGB (\S+) cosetGB (\S+)',read('certified_shapes.out')):
    w,st,co=map(float,(w,st,co));t=int(N)*max(info[1466,form][0])*32/1e9;peak=w+max(co,t/32);g=float(re.findall(r"'g': ([0-9.]+)",body)[-1])
    print('shape',K,form,': GB committed',round(w),'piece of the codeword',round(co),'two tables of a layer',round(t),'after five rounds',round(t/32),
          'peak',round(peak),'hash state',round(st),'peak when streaming',round(peak+w+st),'; core-seconds to grind the last round',round(2**g*30e-9))
for (c,form),(_,k) in info.items():
    if c>1143 and form!='gates-deep-products': print('check wires',c,form,k,'compressions for their weights, at two weights each',ceil(k/256))
T={(int(c),f):int(t) for c,f,t in re.findall(r'pass (\d+) (\S+) (\d+)',read('timings.out'))}
K=[int(rows['calls1679',str(n),'35'][4]) for n in(10,7500)];t=[3*(T[1679,f]/1e3+FORMS[1679,f][0]*20e-9)+.1 for f in('depth-4','depth-8')]  # the pass, 20 ns a value of the additive map, and the matrix
print('three passes at 1,679 calls: %.1f to %.1f s a seal, %.2f to %.2f s a block'%(min(t),max(t),min(t)/K[1],max(t)/K[0]))
print('cover of 32 blocks: wallet proofs, GB',round(32*7500*88944/1e9,1))
print('a third claim: 53 variables in 16 groups, and the Lagrange vector as one group, committed kbit',round((5*11+11*4+57)*192/1e3))
chi=lambda x:[x[i]^(1^x[(i+1)%5])&x[(i+2)%5] for i in range(5)]
inv=lambda y:[y[i]^(1^y[(i+1)%5])&(y[(i+2)%5]^(1^y[(i+3)%5])&y[(i+4)%5]) for i in range(5)]
print('the inverse of chi in two layers:',all(inv(chi(x))==x for x in([v>>i&1 for i in range(5)] for v in range(32))))
