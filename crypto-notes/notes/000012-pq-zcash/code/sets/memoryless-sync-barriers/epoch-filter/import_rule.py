# rule for importing a child proof into a run of reads, with hashed trees. Two branches fork at epoch f; the note is spent at epoch sp on A only. The prover may use any path of either branch.
import hashlib
H=lambda *a:hashlib.sha256(repr(a).encode()).hexdigest()[:24]; DP=4
def levels(L):
    L=L+[H('empty')]*(3**DP-len(L)); o=[L]
    for d in range(DP): L=[H('n',d,*L[i:i+3]) for i in range(0,len(L),3)]; o.append(L)
    return o
def paths(L):
    o=levels(L); return o[-1][0],[(i,[o[d][i//3**d//3*3:i//3**d//3*3+3] for d in range(DP)]) for i in range(len(L))]
def ok(root,x,p):
    i,s=p
    for d in range(DP):
        c=list(s[d]); c[i//3**d%3]=x; x=H('n',d,*c)
    return x==root
def chain(name,f,sp,N):
    L=[];recs=[];snaps=[]
    for y in range(N):
        for k in (0,1)[:1+(y%2==0)]:
            r=(name if y>=f else '',y,k,sp is not None and y-k<=sp<=y); recs.append(r); L.append(H('rec',r))
        snaps.append(paths(L)); L.append(H('yr',snaps[-1][0])); snaps.append(paths(L))
    return recs,snaps
def run(z,root,recs,P,kids,mut):
    inn=lambda x:any(ok(root,x,p) for p in P); R=[r for r in recs if not r[3] and inn(H('rec',r))]; K=[k for k in kids if mut or inn(H('yr',k[2]))]
    while True:
        z2=max([z]+[y+1 for _,y,k,_ in R if y<=z+k]+[c for s,c,_ in K if s<=z])
        if z2==z: return z,len(K)
        z=z2
N=7
for mut in (0,1):
    bad=n=used=0
    for f in range(N):
        for sp in range(f,N-1):
            ra,sa=chain('A',f,sp,N); rb,sb=chain('B',f,None,N); recs=ra+rb; kids=[]
            for dep in range(2):
                kids=kids+[(s,run(s,rt,recs,P,kids,mut)[0],rt) for rt,P in (sa+sb)[::2] for s in range(0,N,2)]
            P=sa[-1][1]+sb[-1][1]; z,u=run(0,sa[-1][0],recs,P,kids,mut); n+=1; bad+=z>sp; used+=u
    print('lookup of the child root','OFF' if mut else 'ON','cases',n,'pointer passes the spend',bad,'children importable',used)
