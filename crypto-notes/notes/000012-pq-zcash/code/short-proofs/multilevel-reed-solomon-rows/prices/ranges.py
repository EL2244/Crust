# ranges.py: all cells (both last levels) and parameter ranges from sizes.out, tower_count.out and towers.txt; mixed is shown where a named level lies below outside values
import math, re
C={}
for ln in open('sizes.out'):
    a,b=ln.split('|');W,*t=a.split()
    for x in b.split():
        T,v=x.split(':');C[W,' '.join(t),T]=float(re.match(r'[\d.]+',v)[0])
R=[('23.0','0.1'),('24.0','0.3'),('24.0','3'),('26.585','0.28'),('29.585','0.4'),('29.585','1.09'),('29.585','4'),('31.585','4'),('31.585','16')]
cols=['base=1','named=-1 dtree=2','mlev=1','kv=1','jp=1','named=1 jp=1 mix=1 orc=1','named=1 orc=1','ideal=4']
G={k:[] for k in 'ob0 ob1 bu on0 on1 jb0 jb1 mb1 kb1 xb0'.split()}
print('| bits; seconds | folds F | folds B | trees | quotient | long | seeds | outside | mixed | named | free |  (last level: multipliers; best of both)')
for W,T in R:
    g=lambda c,d:C.get((W,f'{c} deep={d}',T))
    v={}
    for c in cols:
        a,b=g(c,0),g(c,1)
        if 'mix' in c and a==g('jp=1',0): a=None
        if a and b: b=min(a,b)
        v[c]=(a,b)
    dp=min(x for k,x in C.items() if k[0]==W and k[2]==T and 'named=2' in k[1] and 'CM' not in k[1]);bu=C[W,'lastG=0',T]
    print(f"| 2^{float(W):.3g}; {T} | {bu} | "+' | '.join(f"{a}; {b}" for a,b in list(v.values())[:2])+f" | {dp} | "+' | '.join(f"{a}; {b}" if a else '-' for a,b in list(v.values())[2:])+' |')
    o=v['named=1 orc=1'];p=lambda x,y:round(100*(1-x/y))
    G['ob0'].append(p(o[0],v['base=1'][0]));G['ob1'].append(p(o[1],v['base=1'][1]));G['bu'].append(p(o[0],bu));G['xb0'].append(p(o[0],v['base=1'][1]))
    G['on0'].append(p(o[0],min(v[c][0] for c in cols[:5])));G['on1'].append(p(o[1],min([v[c][1] for c in cols[:5]]+[dp])))
    G['jb0'].append(p(v['jp=1'][0],v['base=1'][0]));G['jb1'].append(p(v['jp=1'][1],v['base=1'][1]));G['mb1'].append(p(v['mlev=1'][1],v['base=1'][1]));G['kb1'].append(p(v['kv=1'][1],v['base=1'][1]))
print('savings in %: o named, j outside, m long, k seeds; b on folds B, bu on folds F, n on the best other; 0, 1 last level; xb0 named 0 on folds 1')
print(G)
S={}
def put(k,x): S.setdefault(k,[]).append(x)
for ln in open('tower_count.out'):
    m=re.match(r'  (\w)\S* w (\d+)\+\d+ k (\d+) n (\d+) t (\d+) g (\d+) rate \S+ Th/k ([\d.]+)',ln)
    if not m: continue
    c,k,n,th=m[1],int(m[3]),int(m[4]),float(m[7])
    if c in 'MVKJ': put(c+' A/sqrt(nk)',round(th*k/(n*k)**.5,3));put(c+' H',int(re.search(r"'h': (\d+)",ln)[1])//16+1 if c!='J' else 0)
    for key in ('nu0','logL','gr','gz','rho','m'):
        x=re.search(' '+key+r' ([\d.]+)',ln)
        if x and c in 'MV': put(c+' '+key,float(x[1]))
    x=re.search(r' e (\d+) rho \d+ md (\d)',ln)
    if x and c=='M': put('M e/k md'+x[2],round(int(x[1])/k,3))
    if c in 'NO' and 'name/J' in ln: put('name/J',float(re.search(r'name/J ([\d.]+)',ln)[1]));put('cells/k s'+re.search(r' s (\d) resp',ln)[1],float(re.search(r'cells/k ([\d.]+)',ln)[1]))
    if c in 'NO' and 'name/J' in ln: put('named Th/k',th);put('greedy/J',round(float(re.search(r'greedy (\d+)',ln)[1])/float(re.search(r'logJ ([\d.]+)',ln)[1]),2));put('logJ/k',round(float(re.search(r'logJ ([\d.]+)',ln)[1])/k,1))
    x=re.search(r'oracle ov (\d).* Th/k ([\d.]+) b/q ([\d.]+)',ln)
    if x: put('oracle Th/k',float(x[2]));put('oracle bytes',sum(int(y) for y in re.findall(r"'o\w+': (\d+)",ln)))
for k,x in S.items(): print(k,min(x),max(x),end='; ')
print()

# exact bytes, challenges and verifier time of each counted tower
B = {}
for ln in open('tower_count.out'):
    m = re.match(r'W 2\^(\S+) (.*?) QN=.* T (\S+) \| model', ln)
    if m:
        key = (float(m[1]), m[2], m[3])
    m = re.match(r'W 2\^\S+: (\d+) B, .* coins (\S+) MB, .* V about (\S+) ms', ln)
    if m:
        B[key] = (int(m[1]), float(m[2]), float(m[3]))
best = lambda W, T, ok: min(x[0] for k, x in B.items() if k[0] == float(W) and k[2] == T and ok(k[1]))
mine = [f'named=1 orc=1 deep={d}' for d in (0, 1)]
rest = [f'{c} deep={d}' for c in cols[:5] for d in (0, 1)]
gain = [100 * (1 - best(W, T, lambda o: o in mine) / best(W, T, lambda o: o in rest or 'named=2' in o)) for W, T in R]
print('on1 from exact bytes, %:', *[f'{x:.1f}' for x in gain])
for o in ('named=1 orc=1 deep=0', 'jp=1 deep=0'):
    print(o, '(B, MB of challenges, ms):', *[B[float(W), o, T] for W, T in R])

# named levels of the counted towers: grinding at zeta for an error of 2^-132, and beta
z, beta = [], []
for ln in open('towers.txt'):
    if not re.search(r'circ=|fo=|frs=|ideal=|CM=|X3=', ln):
        for k, rho, mu, dd in re.findall(r'[NO]\(w\d+ k(\d+) [^)]*? rho(\d+) Th\d+ mu(\d+) dd(\d+)', ln):
            z.append(math.ceil(4 + math.log2(int(k) // int(mu) + int(rho) - 1) + 1e-9))
            beta.append(int(dd))
print('named levels', len(z), 'grinding at zeta', min(z), max(z), 'beta', min(beta), max(beta))

# lower bound on a name at the top level of case 6, on points that s_5 maps 32 to 1 into GF(2^16)
k, A, n = 233472, 298025, 1892352
m, b, d = n // 32, -(-A // 32), k // 32
bits = (math.comb(m, b) >> 16 * (b - d)).bit_length() - 1
print(f'name at least: points {m}, sets of {b}, degree {d}, shared coefficients {b - d}, bits {bits}, log2(n/A) {math.log2(n / A):.1f}')
