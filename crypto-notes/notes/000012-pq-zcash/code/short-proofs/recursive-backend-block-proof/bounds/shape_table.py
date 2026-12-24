# shape_table.py shape.. : one row a layer (L, D | s | k | kappa | n | t | t0 | a | q | g_q | cap | g_gamma | bits of the last round); first levels with the bits of probe, fold and query rounds
import sys,os,math
def lC(n,k): return (math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1))/math.log(2)
for a in sys.argv[1:]:
    nm=os.path.basename(a)[:-4]; f=a; L=[l for l in open(f) if l.startswith('layer')]
    for i,l in enumerate(L):
        d=dict(x.split('=') for x in l.split() if '=' in x); dp,m=map(int,(d['dep']+'x1').split('x')[:2]); last=i==len(L)-1
        n=m*(2 if last else 5)**dp; g=64-math.log2(int(d['thrq'])); q=int(d['q']); A=int(d['a'])
        bits=g+lC(n,q)-lC(A-1,q)
        lab=nm+((': second level' if 'jk' in d else ': node') if i==0 else ': last' if last else ': hidden')
        print('| %s | %s, %s | %s | %s | %s | %s·%d^%d | %s | %s | %s | %d | %.2f | %s | %.1f | %.2f |'%(lab,d['L'],d['D'],128 if i==0 else d['s'],format(int(d['k']),','),d['k2'],m,2 if last else 5,dp,format(int(d['t']),','),format(int(d['t0']),',') if 't0' in d else 'st',format(A,','),q,g,d.get('nodes') or int(d['maxpath'])//256,64-math.log2(int(d['thrgam'])),bits))
    d=dict(x.split('=') for x in L[0].split() if '=' in x)
    if 'jk' in d:
        ex=lambda t:[int(u.partition('x')[0]) for u in t.split(',') for _ in range(int(u.partition('x')[2] or 1))]
        w=ex(d['ja']); h,m=map(int,(d['jdep']+'x1').split('x')[:2]); n=m*5**h; k,a0,de,D,l,q=[int(d[x]) for x in 'jk ja0 jd jD jnp jq'.split()]; lg=math.log2; g=lambda x:64-lg(int(d[x]))
        Ls=n*(a0-k+1)/(a0*a0-n*(k-1)); nu=k+sum(w)-len(w); th=[((x+1)*(128+lg(Ls/(D-x)))+l*(lg(nu)-128))/(i+1) for i,x in enumerate(w)]
        kap=int(d['L'])*int(d['D']); A=a0+len(w)*de; assert A>=k+2*len(w)*de
        r=(g('thrjp')-lg(sum(2**t for t in th)), min(g('thrjf')-lg(((x-1)*(n/de+2)+D)/2**128+sum(2**t for t in th[i+1:])) for i,x in enumerate(w)), g('thrjq')-lg(2**(lC(A-1,q)-lC(n,q))+2**-kap+2**-128))
        print('first level | %s | %d·5^%d | %s | %s | %d | %s | %s | %s | %d | %.0f, %.0f, %.2f | %s | %.1f, %.1f, %.2f |'%(nm,m,h,format(k,','),', '.join(map(str,w)),l,format(a0,','),format(de,','),format(D,','),q,g('thrjp'),g('thrjf'),g('thrjq'),d['jnodes'],*r))
