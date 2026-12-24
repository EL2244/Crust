# day.py RATE UNITS [junk kind] : generated chain at size, one wallet (8 accounts), Sync end to end on the private read.  Real rows for UNITS units; the epoch table is filled to 0.7 by repeating blocks.  Bytes go to stdout, times to stderr.
# env: LEDGER, TAB=0 feed only, FB file blocks built, FLOOD rows from a holder, LATE units without proof, MORE=0 no cohort, cover or trial timing
from sync import *
import sync as sy,random
tm=lambda *a:print(*a,file=sys.stderr,flush=True)
r,NU=float(sys.argv[1]),int(sys.argv[2]); jk=int(sys.argv[3]) if len(sys.argv)>3 else 0; box=Real(); rd=sy.rd; H0=2*4096+512; B0=H0-128; rn=random.Random(1); U=random.Random(7).randbytes; tabs=os.environ.get('TAB','1')=='1'; more=os.environ.get('MORE','1')=='1'; E=r*307200
RA,RF,RH={1:(2048,2048,2048),6.3:(8192,4096,2048),10:(8192,4096,4096),30:(16384,8192,4096),100:(32768,16384,8192)}[r]
if jk: RA,RH=32768,8192
setup(ledger=int(os.environ.get('LEDGER',2))); C.c_int.in_dll(L,'SP').value=910; print('ledger',P.ledger,'rate',r,'units',NU,'junk',jk)
A=[d.Acct(b'reader',i) for i in range(8)]; pay=d.Acct(b'payer'); oth=d.Acct(b'other'); inj={}
class St:
    rt=lambda s,b:H(1,N(b)); anc=lambda s,b:(ep(b),H(1,N(b)),Z,Z)
def mk(a,h,ins,pays): b=(h-11)//8*8; y=d.form(d.plan(a,St(),b,ins,pays,U(8)),b)[0]; inj.setdefault(h,[]).append(y); return y
def fake(a): J=N(rn.getrandbits(50),0,0,1); ps,rc=U(32),U(32); return dict(J=J,psi=ps,rcm=rc,v=10**8,cm=d.cmv(rc,a.own(J)[2],ps,10**8))
s0=A[0].addr(77)[0]; y=mk(pay,H0+3,[fake(pay)],[dict(v=10**6,text=b'open',s=s0,i=3)]); T_=d.Rec(A[0]); T_.block(H0+3,[(0,[d.View(y,0)])]); ch=list(T_.keys)[0]
for i in range(int(os.environ.get('FLOOD',0))): mk(pay,H0+26+i%200,[fake(pay)],[dict(v=40000,text=b'',ph=s0[1:33]+d.hrof(s0),ch=ch)])
mk(pay,H0+25,[fake(pay)],[dict(v=50000,text=b'thin',ph=s0[1:33]+d.hrof(s0),ch=ch)]); mk(A[0],H0+30,list(T_.notes.values()),[dict(v=60000,text=b'out',s=oth.addr(5)[0],i=1)])
class Big:
    def __init__(s):
        s.u={}; s.h={}; s.fr={}; s.tip=H0+8*NU+3; sw=int(E*4.2*(1 if r<50 else .3))
        if tabs: z=S(32*(sw+48)); L.sorted_words(C.byref(z,32),I8(sw)); s.f=mkfile(z,sw,Z,1,1); s.w=[z[32*i:32*i+32] for i in (1000,24*500)]; del z; print('file: words',sw,'rows',s.f['nr'],'cap B',len(s.f['cap']),flush=True)
        else: s.f=dict(c=Z)
        fr=S(U(1056),1056); st=V(L.st_new()); bl=S(int(8*(75*r*1000+2.4e6*bool(jk)+60000))); o=S(32); n=C.c_uint32(); per=int(600*1.05*r*1.45+bool(jk)*110000+300); s.A=S(per*NU*RW if tabs else 8); s.F=S(int(600*1.05*r*.5+200)*NU*RW if tabs else 8); za=zf=0; prev=Z; s.h[B0-1]=None; s.body=0; s.nb=0
        for k in range(B0//8,H0//8+NU+1):
            p=0; pub=b''; s.fr[8*k]=fr.raw
            if 8*k==H0: TM[:]=[0]*7; s.body=s.nb=0
            for h in range(8*k,8*k+8):
                x=b''.join(B(len(z),4)+y.pin+z for y in inj.get(h,()) for z in [y.bytes()]); C.memmove(C.byref(bl,p+4),x,len(x)); l=L.gen_block(C.byref(bl,p+4+len(x)),h,C.c_double(75*r),jk,I8(1<<21),1,C.byref(n)); m=n.value+len(inj.get(h,())); C.memmove(C.byref(bl,p),B(m,4),4); p+=4+len(x)+l; s.body+=l-36*n.value; s.nb+=m
                g=-(-m//910); C.memmove(C.byref(bl,p),B(g,4)+U(32*g)+B(0,4),8+32*g); p+=8+32*g; pub+=b''.join(B(h%8,1)+B(10**5,8)+U(8)+bytes(4)+U(64) for _ in range(3+int(.75*r+rn.random())))
            on=tabs and H0<=8*k<H0+8*NU; u=s.u[k]=build(st,bl,k,pub,int(700*r+46000*bool(jk)+300),cap=per*NU-za,rows=on,rec=C.byref(s.A,za*RW))
            if 'FLOOD' in os.environ: u['blob']=bl[:p]+bytes(64)
            if on: L.fat_copy(u['c'],u['n'],C.byref(s.A,za*RW),C.byref(s.F,zf*RW),C.byref(I8())); za+=u['z']['A']; zf+=u['z']['F']
            for i,h in enumerate(range(8*k,8*k+8)):
                if h==B0: L.fr_root(fr,C.c_uint64(h),o); prev=s.h[h-1]=Z+H(17,N(ep(h)),o.raw,*s.anc(h)[2:])+Z+N(h-1)
                L.fr_push(fr,C.c_uint64(h),u['roots'][32*i:32*i+32]); L.fr_root(fr,C.c_uint64(h+1),o); prev=s.h[h]=H(62,prev)+H(17,N(ep(h+1)),o.raw,*s.anc(h+1)[2:])+u['heads'][32*i:32*i+32]+N(h)
            u['c']=None
        MINED.update(s.h.values()); TRUE.update(s.h[8*k+7]+dig(u['pub']) for k,u in s.u.items()); s.za,s.zf=za,zf; n=sum(s.u[k]['n'] for k in range(H0//8,H0//8+NU+1)); tm('node ns a cut: cut %.0f flags %.0f sort %.0f code %.0f hash %.0f = %.0f; ledger trees %.0f, rows %.0f'%(*[x/n*1e9 for x in TM[:5]],sum(TM[:5])/n*1e9,TM[5]/n*1e9,TM[6]/n*1e9)); print('cuts %d, body B a bundle %.0f, records A %d F %d, largest rows'%(n,s.body/s.nb,za,zf),list(SZ),flush=True)
    unit=lambda s,k:s.u[k]; anc=lambda s,n:(ep(n),0,s.f['c'],N(n)); file=lambda s,f:s.f; rec=lambda s,f:Z; hdrs=lambda s,a,b:[s.h[h] for h in range(a,b)]; front=lambda s,a:[s.fr[a][32*i:32*i+32] for i in range(32)]; __len__=lambda s:s.tip
class Srv(Server):
    T={}; log=[]
    def off(s,k): return {t:sum(s.n.u[j]['z'][t] for j in range(H0//8,k)) for t in 'FA'}
    def clear(s,t,lo,hi): return getattr(s.n,t[0])[lo*RW:hi*RW]
    def real(s,t): return s.T[t[0]]
    def answer(s,t,up): q=s.sec; x=Server.answer(s,t,up); s.log.append((t[0],up,s.sec-q)); return x
    def ask(s,t,pl): return None
    def feed(s,k): x=Server.feed(s,k); return x if k<H0//8+NU-int(os.environ.get('LATE',0)) else (x[0],x[1],None,x[3])   # the last units have no proof
def gt(buf,n,R,full,id,cap=1e9):
    g=rd.Get(R,id); m=min(-(-n//R),int(cap)); sa=[rd.H(B(i,4)) for i in range(m)]
    for i in range(0,m,16): j=min(m,i+16); assert rd.L.gt_put(g.t,i,j-i,C.cast(C.byref(buf,i*R*RW),C.c_char_p),min(n,j*R)-i*R,b''.join(sa[i:j]))
    nb=max(m,min(2048,-(-int(full)//R))); t=time.process_time(); rd.L.gt_put(g.t,m-1,1,C.cast(C.byref(buf,(m-1)*R*RW),C.c_char_p),min(n,m*R)-(m-1)*R,sa[-1]); tm(' table R %d: one block %.2f core-s'%(R,time.process_time()-t))
    if nb>m: rd.L.gt_fill(V(g.t),nb,m)
    g.salts=[sa[i%m] for i in range(nb)]; x=S(rd.L.gt_shared()); rd.L.gt_pub(g.t,x); g.offer=(R,g.salts,x.raw); g.gb=nb*(R*2048+25.2e6)/1e9; print(' table R %d: %d real blocks; %d blocks, want %d, %.1f GB'%(R,m,nb,-(-int(full)//R),g.gb),flush=True); return g   # a block holds R records of 2,048 bytes and 25.2 MB of precomputed packing keys
n=Big(); f=2867/8/NU
if tabs:
    cpu=time.process_time(); Srv.T['A']=gt(n.A,n.za,RA,n.za*f,1); Srv.T['F']=gt(n.F,n.zf,RF,n.zf*f,0); tm(' rows tables core-s a unit %.2f'%((time.process_time()-cpu)/NU)); cpu=time.process_time(); cap=int(os.environ.get('FB',48)); full=(E*4.2 if not jk else 4*512*sum(n.u[k]['n'] for k in range(H0//8,H0//8+NU))/NU)/24; Srv.T['H']=gt(n.f['H'],n.f['nr'],RH,full,2,cap); tm(' file core-s, whole %.0f'%((time.process_time()-cpu)*max(1,full/RH/cap)))
    m=n.f['m']; x=router_rows(n.f['rt'].raw,n.f['nr'],m); Srv.T['R']=gt(S(x,len(x)),len(x)//RW,2048,full/router_width(int(full)),3); print(' tables of a whole epoch %.0f GB'%((Srv.T['A'].gb+Srv.T['F'].gb)*4096/2867+Srv.T['H'].gb+Srv.T['R'].gb)); more and Srv.T['A'].answer(bytes(8*rd.L.gt_up(RA,len(Srv.T['A'].salts))))
def go(nm,links,scal=0,files=0,units=NU):
    Q.scalar=scal; R=Reader(A,box if tabs else Ideal(),U(32*(links-1))); R.kmax=int(min(1,cap*RH/n.f['nr'])*.98*2**256) if tabs else 1; c,_,st=R.sync(blank(H0),Srv(n,H0+3)); assert st=='ok',st; k0=R.dn['feed']; c['mark']=(0,Z) if files else (1,n.f['c'])
    if files: R.xn=[(4096,-10**5,U(32),Z,B(R.rnd()%R.kmax,32)) for _ in range(10)]+[(4096,-10**5,b'hit',Z,n.w[0]),(4096,-10**5,b'edge',Z,B(I(n.w[1])-5,32))][:files]
    if not tabs: R.trip=lambda *a:0
    Srv.log.clear(); s=Srv(n,H0+8*units+3); c,tr,st=R.sync(c,s); RR=R.recs(c)[0]; ok=sorted(y['v'] for m,y in RR.notes.items() if m not in RR.spent)
    print(nm,'links',links,'scalar',scal,st,tr,'notes',ok[-3:],len(ok),'parked',c['park'],'\n  down',dict(R.dn),'up',dict(R.upb),'first keys',k0,flush=True); tm(nm,'client s',{k:round(v,4) for k,v in R.t.items()},'sum %.3f; server alone'%sum(R.t.values()),[(x[0],round(x[2],2)) for x in Srv.log]); return R
R=go('sync',30)
if 'FLOOD' in os.environ: sys.exit()
# on ledger I the daily total also holds four list proofs (0.24 MB), which the DAY line does not print as a part
dy=144/NU; fd=sum(R.dn[k] for k in('feed','public'))*dy+1152*HDR+4*R.dn['proof']; rw=sum(R.dn[k]+R.upb[k] for k in 'FA'); L1=list(Srv.log)
if tabs:
    co={}
    for t,u,_ in L1*more: t0=time.time(); Srv.T[t].answer(u*16); co[t]=(time.time()-t0)/16
    F=go('files',30,files=1,units=2); fl=sum(F.dn[k]+F.upb[k] for k in 'RH'); L2=[x for x in Srv.log if x[0] in 'RH']
    for t,u,_ in L2*more: t0=time.time(); Srv.T[t].answer(u*4); co[t]=(time.time()-t0)/4
    ed=1+288/4096; print('DAY MB: headers %.2f feed %.2f public %.2f rows %.2f files %.2f = %.2f (up %.2f); shared key set - %.2f'%(1152*HDR/1e6,R.dn['feed']*dy/1e6,R.dn['public']*dy/1e6,4*ed*rw/1e6,.28125*fl/1e6,(fd+4*ed*rw+.28125*fl)/1e6,(4*ed*(R.upb['F']+R.upb['A'])+.28125*(F.upb['R']+F.upb['H']))/1e6,4*ed*4*40960/1e6),flush=True); more and tm('server s a day: alone %.1f cohort %.1f'%(4*ed*sum(x[2] for x in L1)+.28125*sum(x[2] for x in L2),4*ed*(co['F']+co['A'])+.28125*(co['H']+co.get('R',0))),{k:round(v,3) for k,v in co.items()})
    go('edge',30,files=2,units=2); Q.share=1; go('shared keys',30,units=min(NU,5)); Q.share=0
    for t in 'FA'*more:   # 512-block covers (restore)
        g=Srv.T[t]; cv=list(range(max(1,round(len(g.salts)*512/2867)))); t0=time.time(); g.answer(dict((x[0],x[1]) for x in L1)[t],cv); tm(' cover of 512 blocks',t,len(cv),'blocks, alone %.2f s'%(time.time()-t0))
else: print('DAY MB: feed %.2f public %.2f'%(R.dn['feed']*dy/1e6,R.dn['public']*dy/1e6))
if more:
    tabs=0; u=min(NU,max(5,int(40/r)))
    for a in ((120,0),(4097,0),(30,1),(120,1)): R=go('trials',*a,units=u); tm('  a day s: n %.2f o %.3f d %.3f feed %.3f flags %.3f'%tuple(R.t[k]*144/u for k in(29,31,33,'feed','flags')))
