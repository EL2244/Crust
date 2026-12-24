# Scripted plays on rosters and replayed coins, read on values and coupled with Leak; a fault raises.
from leak import *
def replay(seed,side,br):   # one z, one req, other signers (side 0) against a fresh z (side 1); releases at e=0 and e=2
    B=Both(seed); B.mv('name',0,0,2,[0,1,2],5); pk=B.mv('address',0,0)[0]; nt=('w',pk,5,1<<52,1<<53); c=chain([B.H('cm',B.H('own',nt[4],pk),nt[3],5)])
    B.mv('plan',1,0,('f',1),br,[(0,nt)],[(0,1)],3,0,[0,1],0,set()); B.mv('plan',2,0,('f',1+side),br,[(0,nt)],[(0,1)],3,0,[0,2],0,set())
    a,b=B.mv('release',1,c,0,0),B.mv('release',2,c,2,0); nf=lambda e:{B.hr.nf(0,0,nt[1:],e),B.hr.nf(0,0,nt[1:],e+1)}
    sg=lambda p:[sign(B.hr.P[p].K.pl[x]['r'],B.hr.P[p].msg) for x in B.hr.P[p].sg]
    return a[8]==b[8], bool(nf(0)&nf(2)), sg(1)!=sg(2)
for br in(1,3,4,5):
    for side in(0,1):
        r=[replay(s,side,br) for s in range(200)]; print('replayed coins, mode',ROWS[br],'side',side,'A_0 repeats',sum(x[0] for x in r),'nf repeats',sum(x[1] for x in r),'slots differ',sum(x[2] for x in r),'of 200')
def copied(seed,fresh):   # vr of an all-honest roster opens; it is never shown; z is chosen (control: z is fresh and secret)
    B=Both(seed); J=lambda i:(1<<45)+i
    B.mv('name',0,0,2,[0,1],5)                                   # the victim: no hostile place, no key move, ever
    o=B.mv('name',1,0,2,[1,(J(1)|1,J(2),J(3))],5); rb,ub=o[0],o[1]   # one label, equal keys
    o=B.mv('name',2,0,2,[0,(pub(rb),ub,J(4))],5); ra,ua=o[0],o[1]; pa=[x for x in o[-3:-1] if x!=J(4)][0]
    o=B.mv('name',3,0,2,[(pub(ra),ua,J(5)),1],5); pb=[x for x in o[-3:-1] if x!=J(5)][0]
    vr=B.H('vr',0,5,*([pa,pb] if pub(ra)<pub(rb) else [pb,pa])); hit=vr==B.hr.A[0].vr; shown=B.hr.A[0].vr in B.shown
    pk=B.mv('address',0,3)[0]; z=J(9); pay=[(J(7),1),(0,0),(0,0),(0,0)]
    B.mv('plan',1,0,('f',1) if fresh else ('c',z),1,[],pay,3,77,[0,1],0,set()); x=B.mv('release',1,chain([]),0,0); pr=x[10:18]
    hk=B.H('key',vr,3); rq=[1,77,0,pk,0,0]+[y for p in pay for y in p]; co=lambda j:B.H('co',hk,z,0,*rq,j)
    pad=B.H('pad',B.H('rho',co(54),B.H('pub',77)),co(100))==pr[1]      # a pad opens with no job
    od=sorted(range(4),key=co); true=[u for u in range(4) if pr[2*u+1]==B.hr.P[1].outs[0][2]][0]
    return hit,shown,pad,od.index(0)==true
for p in(0,1):
    r=[copied(s,p) for s in range(400)]; print('copied keys,','fresh z (control)' if p else 'real','vr computed',sum(x[0] for x in r),'vr shown',sum(x[1] for x in r),'pad opened',sum(x[2] for x in r),'place predicted',sum(x[3] for x in r),'of 400')
def shared(seed,mut):   # two accounts, one vr: each malicious seat writes the other roster's honest part
    B=Both(seed,mut); J=lambda i:(1<<45)+i; hi,lo=(M,J(1)),(1<<41|1,J(2))
    pa=B.mv('name',1,0,2,[0,hi+(J(3),)],5)[-3]; pb=B.mv('name',2,0,2,[lo+(J(4),),1],5)[-2]
    B.mv('name',3,0,2,[0,hi+(pb,)],5); B.mv('name',4,0,2,[lo+(pa,),1],5); A=B.hr.A
    return A[3].vr==A[4].vr, A[3].avk!=A[4].avk
r=[shared(s,()) for s in range(200)]; print('two accounts: vr equal',sum(x[0] for x in r),'avk differ',sum(x[1] for x in r),'of 200')
def label(seed):   # one label, three pairs: kr of {b,c} opens with no key move on it
    B=Both(seed); [B.mv('name',i,0,2,m,5) for i,m in enumerate([[0,1],[0,2],[1,2]])]; B.mv('view',0); one=[p['tk'].kn for p in B.hl.A[2].pl]; B.mv('view',1); a=B.hl.A[2]; return sorted(one)==[False,True],a.kr.kn,a.avk.kn
r=[label(s) for s in range(200)]; print('one label: one place of two known',sum(x[0] for x in r),'kr open',sum(x[1] for x in r),'avk open',sum(x[2] for x in r),'of 200')
def jobs(seed,br,same):   # jobs on a second plan with the same coins open the descriptors of the first
    B=Both(seed); B.mv('name',0,0,2,[0,1,2],5); pk=B.mv('address',0,0)[0]; nt=('w',pk,5,1<<52,1<<53)
    B.mv('plan',1,0,('f',1),br,[(0,nt)],[(0,1)],3,0,[0,1],0,set()); B.mv('plan',2,0,('f',1 if same else 2),br,[(0,nt)],[(0,1)],3,0,[0,2],0,set())
    for j in range(B.hl.P[2].c): B.mv('job',2,j)
    return all(a.op for a in B.hl.P[1].As)
for br in (1,3,4,5):
    print('mode',ROWS[br],'descriptors of P open by jobs on another Plan move: same z',sum(jobs(s,br,1) for s in range(60)),'fresh z',sum(jobs(s,br,0) for s in range(60)),'of 60')
def wide(by,rs):   # wide plan, one z replayed, two signer sets, named by member or by place
    cp=Coup(1,rs); re=Real(cp); si=Sim(cp,()); lk=Leak(cp,si,re,()); h=Hon(lk,()); Hq=lambda *p:si.H(p)
    h.name(0,0,3,[0,1,2,3],5); pk=h.address(0,0)[0]; nt=('w',pk,5,1<<52,1<<53); c=O(); c.lv,c.t0,c.F,c.an=[Hq('cm',Hq('own',nt[4],pk),nt[3],5)],[],[],1<<54
    o=[]
    for p,sg in((1,[0,1,2]),(2,[0,1,3])):
        h.plan(p,0,('f',1),5,[(0,nt)],[(0,1),(0,0),(0,0)],3,0,[('m',x) for x in sg] if by else sg,0,set()); o.append(h.release(p,c,0,0))
    return o
for by in(1,0): print('wide plan,','by member' if by else 'by place','first cells equal in',sum(wide(by,r)[0][8]==wide(by,r)[1][8] for r in range(300)),'of 300')
