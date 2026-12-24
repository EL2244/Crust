# johnson_baseline.py BITS: the smallest proof of the same statement with its upper levels at the Johnson bound, for two shapes.
# BITS is the program bits of ../../shared/cell-prototype/prover, which counts bits and bytes of a shape.
import subprocess,re,itertools,sys
def run(s):
    o=subprocess.run([sys.argv[1],s],capture_output=True,text=True).stdout
    m=re.search(r'([\d.]+) bits, (\d+) blocks, (\d+) B',o); return (float(m[1]),int(m[2]),int(m[3])) if m else None
for nm,h,l0,dim,up,G,last in (('set 1','8,25,1,1,8,1','5,12,35,19',200<<3,(17<<11)*(24+16),19,'200,5,12,35,19,3,11,17,18/38,325,3'),('set 2','11,52,1,0,0,1','6,14,36,18',448<<4,(16<<13)*(48+16),18,'448,6,14,36,18,4,13,16,14/93,781,4')):
    res=[]; x=run(f'{h},{last}'); built=x[2]; print(nm,'with multipliers: bits',x[0],'bytes',built)
    def mint(pre,nf,post,kk,d,g):
        lo,hi=10,60
        f=lambda t:run(f'{h},{nf},{l0},{pre}{kk},{d},{t},{g}{post}')
        x=f(hi)
        if not x or x[0]<132: return None
        while lo<hi:
            m=(lo+hi)//2; x=f(m)
            if x and x[0]>=132: hi=m
            else: lo=m+1
        return lo
    for ks in [(a,) for a in (2,3,4,5)]+list(itertools.product((2,3,4),repeat=2)):
        nf=dim>>sum(ks)
        if nf<<sum(ks)!=dim or nf>900: continue
        if len(ks)==1:
            for d in range(9,15):
                t=mint('',nf,'',ks[0],d,G)
                if t: s=f'{h},{nf},{l0},{ks[0]},{d},{t},{G}'; res.append((run(s)[2],((t<<d)*((3<<ks[0])+16))/up,s))
        else:
            T1={d:mint('',nf,f',{ks[1]},13,60,{G}',ks[0],d,18) for d in range(9,15)}
            T2={d:mint(f'{ks[0]},14,60,18,',nf,'',ks[1],d,G) for d in range(7,15)}
            for (d1,t1),(d2,t2) in itertools.product(T1.items(),T2.items()):
                if t1 and t2:
                    s=f'{h},{nf},{l0},{ks[0]},{d1},{t1},18,{ks[1]},{d2},{t2},{G}'; x=run(s)
                    if x and x[0]>=132: res.append((x[2],((t1<<d1)*((3<<ks[0])+16)+(t2<<d2)*((3<<ks[1])+16))/up,s))
    for cap in (1.0,2.0,4.0):
        b=min(r for r in res if r[1]<=cap); print(nm,'upper oracles at most',cap,'times as large: bytes',b[0],'ratio %.2f'%b[1],'shape',b[2],'gain %.1f%%'%(100-100*built/b[0]),flush=True)
