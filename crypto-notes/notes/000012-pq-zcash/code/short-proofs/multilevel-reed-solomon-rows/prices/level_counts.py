# level_counts.py: from tower_count.out and towers.txt: towers, least round, grinding on outside-value levels under the proximity gap of 2026/2056, shapes below one-row levels
import re,math
l2=math.log2;txt=open('tower_count.out').read();rows=open('towers.txt').read().split('\n')
w=[float(x) for x in re.findall(r'least round ([\d.]+)',txt)];print('towers',len(w),'least',min(w))
g=[];z=[];sh=[0,0,0];p2=lambda x:x&(x-1)==0
for ln in txt.split('\n'):
    m=re.match(r'  (\w)\S* w (\d+)\+\d+ k (\d+) n (\d+) t ',ln)
    if not m:
        if 'model' in ln: hd=ln.split('|')[0].strip();P=iter(re.findall(r'[A-Za-z]\(([^)]*)\)',next(r for r in rows if r.startswith(hd+':'))));prev=None
        continue
    c=m[1];wd,k,n=map(int,m.groups()[1:]);p=next(P);A=int(re.search(r'Th(\d+)',p)[1])+1;mu=re.search(r'mu(\d+)',p);mu=int(mu[1]) if mu else 0
    if prev in('M','V','K') and mu and 'named' not in hd: sh[0 if p2(wd) else 1 if p2(k//mu) else 2]+=1
    prev=c
    if c=='V': z.append((float(re.search(r' z ([\d.]+)',ln)[1]),int(re.search(r' rho (\d+)',ln)[1])))
    if c=='K':
        x=(A-11+(-n//65536))/math.sqrt(n*(k-1))-1;om=max(3,math.ceil(1/(2*x)));g.append((round(l2(8/3*n*n*(om+.5)**3/(k-1))+4,1),k,n))
print('seed levels',len(z),'least bits at zeta and z',min(z),'pairs',min(x[1] for x in z),max(x[1] for x in z))
print('outside-value levels',len(g),'grinding',min(g),max(g),'at 2^29.6 bits, 1.09 s',sorted({x for x in g if x[1:] in((397312,3334144),(13568,1179648))}))
print('levels below a one-row level: w a power of 2, else H, neither',sh)
