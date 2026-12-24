# savings.py: opening sizes at equal modelled time and savings, from sizes.out
import re
C={}
for ln in open('sizes.out'):
    a,b=ln.split('|');W,*t=a.split()
    for x in b.split():
        T,v=x.split(':');v=float(re.match(r'[\d.]+',v)[0]);k=(W,' '.join(t),T);C[k]=min(v,C.get(k,v))
R=[('23.0','0.1'),('24.0','0.3'),('24.0','3'),('26.585','0.28'),('29.585','0.4'),('29.585','1.09'),('29.585','4'),('31.585','4'),('31.585','16')]
cols=[('FoldsB','base=1'),('Long','mlev=1'),('Seeds','kv=1'),('Outside','jp=1'),('Trees','named=-1 dtree=2'),('Named','named=1 orc=1'),('Free','ideal=4')]
p=lambda x,y:round(100*(1-x/y))
for d in (0,1):
    print('last level:',('multipliers','quotients')[d],'| FoldsF',*[c for c,_ in cols],'| % on FoldsB: Long Seeds Outside Named | Named on the best to its left')
    for i,(W,T) in enumerate(R):
        v=[min(C[W,f'{o} deep={e}',T] for e in range(d+1)) for _,o in cols]
        print(i+1,W,T,C[W,'lastG=0',T],*v,'|',*[p(v[j],v[0]) for j in (1,2,3,5)],'|',p(v[5],min(v[:5])))
print('cited radii, multipliers last: first derivative, folded (% on FoldsB); folded under outside values (% on Outside)')
for W,T in R:
    g=lambda o:C.get((W,o,T));b,j=g('base=1 deep=0'),g('jp=1 deep=0')
    print(W,T,*[p(x,y) if x else '-' for x,y in ((g('base=1 fo=1 deep=0'),b),(g('base=1 frs=1 deep=0'),b),(g('jp=1 frs=1 deep=0'),j))])
