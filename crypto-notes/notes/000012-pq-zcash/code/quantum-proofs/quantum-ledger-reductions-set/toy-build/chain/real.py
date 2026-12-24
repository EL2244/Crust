# real.py neg|cut|bad|two dir out k n : real proofs on exported files; false witnesses at forcing 1-4; second verifier
from chain import *
import glob,subprocess,sys
md,d,o,k,n=sys.argv[1:4]+list(map(int,sys.argv[4:6])); rd=lambda f:open(f,'rb').read(); P=PF[0]
for f in sorted(glob.glob(d+'/*.stm'))[k::n]:
    s=rd(f); s=s if md=='two' else s[:176]+ty(BRANCH)+s[208:]; b=os.path.basename(f)[:-3]
    if md=='neg': w=rd(f[:-3]+'wit'); print(b,'honest prover:','RELEASES' if P.prove(s,w,Z,rd(f[:-3]+'po'))[0] else 'refuses',[P.code(s,*P.prove(s,w,Z,rd(f[:-3]+'po'),forcing=p)) for p in(1,2,3,4)],flush=True)
    if md=='cut':      # fields out of range: the honest prover refuses
        w=rd(f[:-3]+'wit'); q=[(WH,2),(WH+5,1),(WH+9,16),(WH+12,1),(WH+22,8),(WH+28,128),(WH+IH,2),(WH+IH+4,4),(WH+IH+11,16),(17280+6,8),(17280+23,1),(17304+2*OW+14,8),(17304+2*OW+6,8)]; print(b,'released',sum(bool(P.prove(s,w[:a]+bytes([w[a]^x])+w[a+1:],Z)[0]) for a,x in q),'of',len(q),'control',bool(P.prove(s,w,Z)[0]),flush=True)
    if md=='bad':      # false bodies whose digests follow, named by libpay's verdict
        import random; r=random.Random(f); w=rd(f[:-3]+'wit'); z=(C.c_uint64*11)(); P.L.pay_offsets(z); z=list(z)
        if 'neg' in d: p=r.randint(1,4); st,bd=P.prove(s,w,Z,rd(f[:-3]+'po'),forcing=p)
        else:
            p=r.randrange(17); i,a,e=[(0,*((17536,z[1]),(288,512))[RT-1]),(0,*((z[1]-16,z[1]),(512,720))[RT-1]),(0,*((17536,17600),(720,800))[RT-1]),(0,*((17600,z[1]),(800,1088))[RT-1]),(1,z[2]-4,z[2]),(5,z[5]+256,z[5]+272),(0,z[0],z[1]),(1,z[1],z[2]),(2,z[2],z[3]),(3,z[3],z[4]),(4,z[4],z[5]),(5,z[5],z[5]+1024),(5,z[5],z[6]),(5,z[6],z[7]),(6,z[7],z[8]),(7,z[8],z[9]),(7,z[9],P.n)][p]; a=r.randrange(a,e); P.flip=i,a,1<<r.randrange(8); st,bd=P.prove(s,w,Z,forcing=1)
        for e,x in dict(stm=s,stub=st,body=bd).items(): open('%s/%s%d.code%d.%s'%(o,b,p,P.code(s,st,bd),e),'wb').write(x)
    if md=='two':
        import checker,random; subprocess.run(['%s/dump%d'%(o,KS),f,'t%d%d.txt'%(RT,k)],check=True); T=checker.tabs('t%d%d.txt'%(RT,k)); st,bd=rd(f[:-3]+'stub'),rd(f[:-3]+'body'); print(b,checker.check(T,s,st,bd),flush=True); os.remove('t%d%d.txt'%(RT,k))
