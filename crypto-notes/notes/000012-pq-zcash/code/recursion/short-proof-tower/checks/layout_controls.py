# controls: a cell names its own class, or a class is named twice; the densities of the pinching sets then grow
import itertools
N=4;B=N;M=4
def test(cls,names,root):
    def match(z,nm): return next((x for x in range(M) if cls[x]==nm[0] and z[x]==nm[1]),None)
    def walk(z):
        seen=set(); st=[root]; nms=[]
        while st:
            nm=st.pop(); nms.append(nm); x=match(z,nm)
            if x is not None and x not in seen: seen.add(x); st+=names.get(x,[])
        return nms
    bad=0; dens=0; d1=0
    for z in itertools.product(range(N+1),repeat=M):
        for x in range(M):
            zp=z[:x]+(B,)+z[x+1:]; w=walk(zp); dens=max(dens,len({y for c,y in w if c==cls[x]}))
            if z[x]!=B and (((cls[x],z[x]) in w)!=((cls[x],z[x]) in walk(z))): bad+=1
            for u in range(M):
                if u!=x and z[u]!=B: d1=max(d1,len({z[u]} if cls[u]==cls[x] else set())+len({y for c,y in names.get(u,[]) if c==cls[x]}))
    return "L!=Omega cases",bad,"max names of one class on the walk",dens,"max digests an entry gives",d1
print("ranked      ",test([0,0,1,1],{2:[(0,0)],3:[(0,1)]},(1,0)))
print("own class   ",test([0,0,0,0],{0:[(0,1)],1:[(0,2)],2:[(0,2)]},(0,0)))
print("named twice ",test([0,0,1,1],{2:[(0,0),(0,1)],3:[(0,1),(0,2)]},(1,0)))
