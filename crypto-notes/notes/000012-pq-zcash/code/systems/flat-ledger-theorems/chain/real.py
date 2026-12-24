# real.py neg|cut|bad|two dir out k n : real proofs on exported files; false witnesses at forcing 1-4; second verifier
from chain import *
import glob,subprocess,sys
md,d,o,k,n=sys.argv[1:4]+list(map(int,sys.argv[4:6])); rd=lambda f:open(f,'rb').read(); P=PF
for f in sorted(glob.glob(d+'/*.stm'))[k::n]:
    s=rd(f); s=s if md=='two' else s[:176]+ty(BRANCH)+s[208:]; b=os.path.basename(f)[:-3]
    if md=='neg': w=rd(f[:-3]+'wit'); print(b,'honest prover:','RELEASES' if P.prove(s,w,Z,rd(f[:-3]+'po'))[0] else 'refuses',[P.code(s,*P.prove(s,w,Z,rd(f[:-3]+'po'),forcing=p)) for p in(1,2,3,4)],flush=True)
    if md=='cut':      # fields out of range: the honest prover refuses
        w=rd(f[:-3]+'wit'); q=[(WH,2),(WH+5,1),(WH+9,16),(WH+12,1),(WH+22,8),(WH+28,128),(WH+IH,2),(WH+IH+4,4),(WH+IH+11,16),(WH-24-128-16+6,8),(WH-128-16-1,1),(WH-2,8)]; print(b,'released',sum(bool(P.prove(s,w[:a]+bytes([w[a]^x])+w[a+1:],Z)[0]) for a,x in q),'of',len(q),'control',bool(P.prove(s,w,Z)[0]),flush=True)
    if md=='bad':      # false bodies whose digests follow, named by libpay's verdict
        import random; r=random.Random(b); w=rd(f[:-3]+'wit'); z=(C.c_uint64*11)(); P.L.pay_offsets(z); z=list(z)
        p=r.randrange(11); i,a,e=[(0,z[0],z[1]),(1,z[1],z[2]),(1,z[2],z[3]),(2,z[3],z[4]),(3,z[4],z[5]),(4,z[5],z[5]+1024),(4,z[5],z[6]),(4,z[6],z[7]),(5,z[7],z[8]),(6,z[8],z[9]),(6,z[9],P.n)][p]; a=r.randrange(a,e); P.flip=i,a,1<<r.randrange(8); st,bd=P.prove(s,w,Z,forcing=1)
        for e,x in dict(stm=s,stub=st,body=bd).items(): open('%s/%s%d.code%d.%s'%(o,b,p,P.code(s,st,bd),e),'wb').write(x)
    if md=='two':
        import checker as N; t='%s/tables%d.txt'%(d,k); subprocess.run([os.environ['TABLES'],f,t],check=True); T=N.tabs(t); st,bd=rd(f[:-3]+'stub'),rd(f[:-3]+'body'); print(b,N.check(T,s,st,bd),flush=True)
