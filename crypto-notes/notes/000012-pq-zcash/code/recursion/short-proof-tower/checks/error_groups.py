# orthogonality of the error groups: pinching on walks, the look-up step (parts T.Pi and Pi.T)
import sys; sys.argv=['x','3','5']
src=open('pinched_runs.py').read().split("for prog in (")[0]; exec(src)
Om=mk(lambda x,z: z[x]!=B and (cls[x],z[x]) in walk(z,(1,0))[0])
print("e in L iff e in Omega(Z'+e):",(Om==Lw).all())
def step(br,i,s,mode,Us,L):   # mode: 'plain','pinch','err' (err: L(S-1) at a call)
    nb={}
    for h,(v,H) in br.items():
        if any(e[1]==B for e in h):
            if mode!='err': nb[h]=(v,H)
            continue
        if s=='q':
            k=(i,h); Us.setdefault(k,UG.rvs(M*Wd,random_state=rng)); v=(Us[k]@v.reshape(M*Wd,-1)).reshape(v.shape)
            nb[h]=(query(v,H,None if mode=='plain' else L),H); continue
        for x in range(M):
            u=np.zeros_like(v); u[x]=v[x]
            if (abs(u)**2).sum()<1e-20: continue
            if x in H:
                if mode!='err': nb[h+((x,-1),)]=(u,H)
                continue
            u=call(u,x,None) if mode=='plain' else call(u,x,L) if mode=='pinch' else (call(u,x,None)-u)*L[x]
            for y in range(N+1):
                t=u*(Za[:,x]==y).reshape(sh)
                if (abs(t)**2).sum()<1e-20: continue
                k=(i,'c',h+((x,y),)); Us.setdefault(k,UG.rvs(M*Wd,random_state=rng))
                nb[h+((x,y),)]=((Us[k]@t.reshape(M*Wd,-1)).reshape(t.shape),H|{x})
    return nb
def ip(A,Bq): return sum(np.vdot(A[k],Bq[k]) for k in set(A)&set(Bq))
for prog in ('qccc','qcqc','qqcc','cqcc'):
    Us={}; psi=np.zeros((M,Wd)+sh,complex); psi[(0,0)+(B,)*M]=1; br={():(psi,frozenset())}; terms={}; ci=0; q=prog.count('q')
    for i,s in enumerate(prog):
        if s=='c':
            e=step(br,i,s,'err',Us,Lw)
            for i2 in range(i+1,len(prog)): e=step(e,i2,prog[i2],'pinch',Us,Lw)
            for h,(v,H) in e.items():
                cnt=sum((Om[x].astype(int) for x,y in h[ci+1:] if y not in (-1,B)),np.zeros(sh,int))
                for j in range(4):
                    t=v*(cnt==j)
                    if (abs(t)**2).sum()>1e-20: terms.setdefault((j,ci),{})[h]=t
            ci+=1
        br=step(br,i,s,'plain',Us,None)
    same=max([abs(ip(terms[a],terms[b])) for a in terms for b in terms if a<b and a[0]==b[0]]+[0])
    diff=max([abs(ip(terms[a],terms[b])) for a in terms for b in terms if a[0]!=b[0] and a[1]!=b[1]]+[0])
    print(prog,"max hits after error",max(a[0] for a in terms),"<= q",q,"overlap inside a group",f"{same:.1e}","across groups",f"{diff:.1e}",flush=True)
# look-up step: one key, m=3 points, N=3; forward queries, backward calls at a measured y
m=3; sh2=(N+1,)*m; Z2=np.array(list(itertools.product(range(N+1),repeat=m))); W=m*N
def S2(v,H):
    for x in range(m):
        if x not in H: v=np.moveaxis(np.tensordot(S,v,axes=([1],[x+1])),0,x+1)
    return v
first=lambda y:np.array([next((u for u in range(m) if z[u]==y),m) for z in Z2]).reshape(sh2)
def Tm(v,y,H,up):  # T (up) or T*
    J=first(y); return sum(S2(v*((J>u) if up else (J<u)),H)*(J==u) for u in range(m+1))
def st2(br,i,s,mode,Us):   # states kept compressed
    nb={}
    for h,(v,H) in br.items():
        if any(e[2]==B for e in h):
            if mode in('lu','ex'): nb[h]=(v,H)
            continue
        k=(i,h); Us.setdefault(k,UG.rvs(W,random_state=rng)); v=(Us[k]@v.reshape(W,-1)).reshape(v.shape)
        if s=='q':
            u=S2(v,H).reshape((m,N)+sh2).copy()
            for x in range(m):
                for y in range(N):
                    ix=[x,slice(None)]+[slice(None)]*m; ix[x+2]=y; u[tuple(ix)]=np.roll(u[tuple(ix)],y,axis=0)
            nb[h]=(S2(u.reshape(v.shape),H),H); continue
        for y in range(N):
            u=np.zeros_like(v); u[y::N]=v[y::N]; J=first(y)
            for j in range(m+1):
                P=J==j
                t={'lu':lambda:S2(u*P,H),'ex':lambda:S2(u,H)*P,'TP':lambda:Tm(u*P,y,H,1),'PT':lambda:Tm(u,y,H,1)*P}[mode]()  # uncompressed
                if (abs(t)**2).sum()<1e-20: continue
                if j==m or j in H: nb[h+((y,j,-1),)]=(S2(t,H),H); continue
                for w in range(N+1):
                    r=t*(Z2[:,j]==w).reshape(sh2)
                    if (abs(r)**2).sum()>1e-20: nb[h+((y,j,w),)]=(S2(r,H|{j}),H|{j})
    return nb
for prog in ('qcc','qccc','cqcc'):
    Us={}; psi=np.zeros((W,)+sh2,complex); psi[(0,)+(B,)*m]=1; br={():(psi,frozenset())}; ex=dict(br); TP={}; PT={}; ci=0; q=prog.count('q'); c=prog.count('c')
    for i,s in enumerate(prog):
        if s=='c':
            for md in('TP','PT'):
                e=st2(br,i,s,md,Us)
                for i2 in range(i+1,len(prog)): e=st2(e,i2,prog[i2],'ex',Us)
                for h,(v,H) in e.items():
                    if md=='TP': TP.setdefault(ci,{})[h]=v
                    else: PT.setdefault((sum(1 for t in h[:ci] if t[2]!=-1),ci),{})[h]=v
            ci+=1
        br=st2(br,i,s,'lu',Us); ex=st2(ex,i,s,'ex',Us)
    o1=max(abs(ip(TP[a],TP[b])) for a in TP for b in TP if a<b); o2=max([abs(ip(PT[a],PT[b])) for a in PT for b in PT if a<b and a[0]==b[0]]+[0])
    o3=max([abs(ip(PT[a],PT[b])) for a in PT for b in PT if a[0]!=b[0]]+[0])
    print("look-up",prog,"T.Pi overlap",f"{o1:.1e}","Pi.T inside",f"{o2:.1e}","across",f"{o3:.1e}","groups",1+max(a[0] for a in PT),"<=",q+1,"dist",round(dist(br,ex),3),flush=True)
