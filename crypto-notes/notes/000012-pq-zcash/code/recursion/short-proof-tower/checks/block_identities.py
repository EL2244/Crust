# per-block identities of the quantum database bound and the validity step after measuring walks. Argument: N
import sys; sys.argv=['x',sys.argv[1],'7']
exec(open('pinched_runs.py').read().split("for prog in (")[0])
def gz(c,z):
    m=match(z,names[c]); return z[c]!=B and m is not None and z[c]==N-1-m
G={c:np.array([gz(c,z) for z in Z]).reshape(sh) for c in (2,3)}
v=rng.normal(size=(Wd,)+sh)+1j*rng.normal(size=(Wd,)+sh); v/=np.linalg.norm(v); err=0
for x in range(M):
    l=L1[x]; Vq=lambda u:apO(u*l,x)+apS(apO(apS(u*~l,x),x),x)*~l; Vc=lambda u:u*l+apS(u*~l,x)*~l
    for c in (2,3):
        g=G[c]
        if c!=x: err=max(err,np.linalg.norm(Vq(v)*g-Vq(v*g)),np.linalg.norm(Vc(v)*g-Vc(v*g)))
        else:
            u=v*~l; Yp=g&~l
            err=max(err,np.linalg.norm(Vq(v)*g-apO(v*g,x)-(apS(apO(apS(u,x),x),x)-apO(u,x))*Yp),np.linalg.norm(Vc(v)*g-v*g-(apS(u,x)-u)*Yp))
print("identities, max error",f"{err:.1e}")
lab=sum(j*P for j,P in enumerate(Wp)); R=np.eye(N+1)-np.outer(phi,phi); w=0
for x in range(M):
    A=np.moveaxis(lab,x,-1).reshape(-1,N+1)
    for row in {tuple(r) for r in A}:
        K=np.array([(phi*(np.array(row)==j))@R for j in set(row)]); w=max(w,np.linalg.norm(K,2))
print("N",N,"phi* M chi max",round(w,3),"bound 2sqrt(v)",round(2/np.sqrt(N),3))
