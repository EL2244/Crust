# pinching on repeats: error L^H(S-1), carried by steps pinched on L1, grouped by visible hits after it
src=open('error_groups.py').read().split("for prog in ('qccc'")[0]; exec(src)
def LH(x,ent): return {y for u,y0 in ent for y in range(N) if u!=x and ((cls[u]==cls[x] and y0==y) or names.get(u)==(cls[x],y))}
def hits(h):
    out=[]; ent=[]
    for x,y in h:
        out.append(y not in(-1,B) and y in LH(x,ent))
        if y not in(-1,B): ent.append((x,y))
    return out
for prog in ('cqcc','qccc','qqccc','cqcqc'):
    Us={}; psi=np.zeros((M,Wd)+sh,complex); psi[(0,0)+(B,)*M]=1; br={():(psi,frozenset())}; terms={}; ci=0; q=prog.count('q')
    for i,s in enumerate(prog):
        if s=='c':
            e={h:v for h,v in step(br,i,s,'err',Us,L1).items() if hits(h)[ci]}
            for i2 in range(i+1,len(prog)): e=step(e,i2,prog[i2],'pinch',Us,L1)
            for h,(v,H) in e.items(): terms.setdefault((sum(hits(h)[ci+1:]),ci),{})[h]=v
            ci+=1
        br=step(br,i,s,'plain',Us,None)
    same=max([abs(ip(terms[a],terms[b])) for a in terms for b in terms if a<b and a[0]==b[0]]+[0])
    diff=max([abs(ip(terms[a],terms[b])) for a in terms for b in terms if a[0]!=b[0] and a[1]!=b[1]]+[0])
    print("repeats",prog,"max hits after",max(a[0] for a in terms),"<= q",q,"inside",f"{same:.1e}","across",f"{diff:.1e}",flush=True)
