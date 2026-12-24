# The real world: accounts, devices, hosts, Scan. MUT names mutants of the wallet (mut= of environment.py; controls.sh and mutants.sh run them).
from public import *
MUT=set()
G=lambda k,*a:H('G',k,*[C(x) if isinstance(x,str) else x for x in a])
class Acct:
    def __init__(s,j,cf):
        s.t,dev,s.mint,s.par=cf;s.sd=[N(('dev',d)) for d in dev];s.z=[G(x,'z') for x in s.sd];s.Y=[vkof(z) for z in s.z];s.uw=[O() for x in s.sd];s.vr=vr=N(('vr',j));s.rt,s.sib=tree(map(kdl,s.Y,s.uw));s.hv=G(vr,'hv') if 'nohv' not in MUT else C(1);s.kd=po(s.rt,s.hv,s.t)
        s.hk,s.og=G(vr,'hk'),G(vr,'og');s.p=0;s.dk=[G(vr,'dk',C((s.par[u],KI[u]))) for u in range(J)];s.str=[(s.own('u',C(u))[2],pubk(s.dk[u]),0,G(vr,'lb',C(u)),G(vr,'sa',C(u)),s.par[u]) for u in range(J)]
    ok=property(lambda s:G(s.vr,'ok',C(s.p)))      # p: the par in use
    def own(s,ro,x):
        if ro=='c': x=H('par',x,C(s.p))
        if ro=='c' and 'chgconst' in MUT: x=O()
        if ro=='h' and 'hrole' in MUT: ro,x='c',H('par',x,O())
        bl,nk=G(s.vr,'bl',ro,x),G(s.vr,'nk',ro,x);return bl,nk,pk(ak(bl,s.kd),nk)
    rec=lambda s,x,r,q:X(x,G(s.vr,'rec',C(s.p),r if 'recconst' not in MUT else O(),C(q)))
    pw=lambda s,a,r,n:H('pw%d'%n,s.ok,a if 'pw.noa' not in MUT else O(),r if 'pw.nor' not in MUT else O())
    r0=lambda s,p,w:H('ch0',s.ok,H('eta',p[0],C(w*('etanow' not in MUT)),*(p[3:] if 'etanorec' not in MUT else())))
    co=lambda s,st,r,q:G(s.og,fp(st) if 'conostr' not in MUT else O(),r if 'conor' not in MUT else O(),C(q if 'conog' not in MUT else q%2))
    def chg(s,f):
        p=f['p0'];a=alg(f['as'],0);w=num(X(p[1],s.pw(a,p[0],1)))
        if len(p)==3*f['n'] and(p[2]==s.pw(a,p[0],2) or 'nopz' in MUT) and w is not None and 0<=w-f['fee']<MAXV: return w,s.r0(p,w)
class Real(Car):
    vf=0
    np=lambda s,j,x:x['par'] if x['u']=='c' else 0 if x['u']=='h' else s.A[j].par[x['u']]
    def Host(s,h,tip,l):      # the host's tests before a release: None = refuse, else the first try
        P=s.P[h];c=s.ch[tip];e=ix(l);i0=P['f']['tp'][0]
        if 'notip' not in PM and('nonm' not in PM and any(name(s.y(o,g)) in c.F.get(g,()) for o in P['ins'] if o for g in range(7)) or 'nocoin' not in PM and i0 in c.ids): return
        for tr in range(4):
            v=[(g,name(ydm(s.dum(P,i,tr),g))) for i,o in enumerate(P['ins']) if not o for g in range(e,e+pb(l)+1)]
            if len(set(v))==len(v) and not any(x in c.F.get(g,()) for g,x in v): return tr
    def Skip(s,j,b,i,fs): o=s.nt(j,b,i);return any(name(s.y(o,ix(f['l'])+d)) in f['nf%d'%d] for f in fs for d in(0,1))
    def __init__(s,cf): s.A=[Acct(j,c) for j,c in enumerate(cf)];s.box={};s.ch={0:Ch()};s.P={};s.perm={};s.sc={};s.bt={};s.kr={};s.hl={}
    def Post(s,b,par,it,mi):
        c=post(s.ch[par],it,mi,s.box)
        if c: s.ch[b]=c
        return bool(c)
    def scan(s,j,c):
        if (j,id(c)) not in s.sc:
            A=s.A[j];o=dict(s.scan(j,c.par)) if c.par else{};nt=lambda ro,x,**k:dict(zip(('bl','nk','pk'),A.own(ro,x)),**k)
            for i in range(len(c.par.lv) if c.par else 0,len(c.lv)):
                y,t,f,q=c.lv[i];x=None
                if q is None:
                    if A.mint: x=nt('h',f[1],u='h',rcm=G(A.vr,'hr',f[1]),v=f[2],a=f[3],j=f[4],tx=O())
                elif q==0:
                    for A.p in range(3):
                      d=A.chg(f)
                      if d: x=nt('c',f['p0'][0],u='c',par=A.p,rcm=d[1],v=d[0]-f['fee'],a=alg(f['as'],0),j=0,tx=O())
                else:
                    for u in range(J):
                        d=next(filter(None,(trial(A.str[u][:1]+(pubk(k),)+A.str[u][2:],k,f['pa'][q-1],alg(f['as'],q//2),q,y) for k in(A.dk if 'scan.noi' in MUT else A.dk[u:u+1]))),None)
                        if d: x=nt('u',C(u),u=u,rcm=d[1],v=d[0],a=alg(f['as'],q//2),j=q%2,tx=d[2])
                if x and incm(x,A.kd)==y: o[i]=dict(x,c=y,t=t,f=f,re=1)
            s.sc[j,id(c)]=o
        return s.sc[j,id(c)]
    y=lambda s,o,f:ynf(kx(o['nk'],o['rcm'],o['c']),o['c'],f)
    def Scan(s,j,tip):
        c=s.ch[tip];A=s.A[j];S={i:x for i,x in s.scan(j,c).items() if lst(s.np(j,x))};Nn={name(s.y(x,g)) for x in S.values() for g in range(7)};F={fp(B.str[u]):C((a,u)) for a,B in enumerate(s.A) for u in range(J)};o=[]
        for i,x in sorted(S.items()):
            A.p=x.get('par');p=x['f']['p0'] if x['u']=='c' else();rr=[A.rec(y,p[0],q) for q,y in enumerate(p[3:])]
            o.append((i,x['u'],x['v'],all(name(s.y(x,g)) not in c.F.get(g,()) for g in range(x['t']//E,7)),x['u']=='c' and bool(Nn&set(x['f']['nf0'])),[x['tx']]+[F.get(y,y) for y in rr]))
        return o
    def Show(s,j,u): x=s.A[j].str[u];return dict(pk=x[0],ek=x[1],lb=x[3],sa=x[4],par=x[5])
    View=lambda s,j,i:dict(dk=s.A[j].dk[i],par=s.A[j].par[i])
    def Pak(s,j,ro,x): A=s.A[j];A.p=ro=='c' and s.P[x]['I']['par'];b=A.own(ro,C(x) if ro=='u' else G(A.hk,'hr',C(x)) if ro=='h' else s.P[x]['f']['p0'][0]);return dict(ak=ak(b[0],A.kd),nk=b[1])
    Key=lambda s,j,i:dict(vk=s.A[j].Y[i],uw=s.A[j].uw[i])
    def Handle(s,j,r): A=s.A[j];r=G(A.hk,'hr',C(r));return A.mint and dict(s=r,ow=ow(G(A.vr,'hr',r),A.own('h',r)[2]))
    def Dev(s,m,g,k): z=N('cz') if 'devshare' not in MUT else s.A[0].z[0];return dict(vk=vkof(z),ap=mka(z,k,m,g,H('tp',z,m,C(g),k)))
    st=lambda s,a:s.A[a[1]].str[a[2]] if a[0]=='sym' else a[1:]
    nt=lambda s,j,b,i:s.scan(j,s.ch[b]).get(i)
    def Plan(s,h,j,tip,I,fr,bd,perm,mk):
        A=s.A[j];n=I['n'];ins=[s.nt(j,*x) for x in I['in']];outs=[(s.st(a),v,tx) for a,v,tx in I['out']];R=max(A.t,min(ng(n),RST))
        if None in ins or len({o['c'] for o in ins})<len(ins) or any(o[0][2]>1 for o in outs) or not valid(I,[o['v'] for o in ins],A.t,R): return False
        if not all(lst(p,b) for b in I['bid'][:A.t] for p in[I['par']]+[s.np(j,o) for o in ins]+[o[0][5] for o in outs]): return False
        br=branch(s.ch[tip].t);ck=G(A.hk,C((br,bd,fr)+tuple(I[k] for k in('n','vbal','exp','tp','w','cap','lm','S','bid','lent','par') if 'no'+k not in MUT)),H('t',*[o['c'] for o in ins]),*[H('t',fp(a) if 'nostr' not in MUT else O(),C(v),tx) for a,v,tx in outs])
        pi,pq=s.perm.setdefault(ck,perm);ins=[(ins+[None]*n)[i] for i in pi];Ou=[(outs+[None]*n)[i] for i in pq];r=G(ck,'r') if 'rconst' not in MUT else G(A.hk,'r');g_=lambda x,*a:G(ck,x,C(a))
        A.p=I['par'];p0=[r,0,0]+[A.rec(y,r,3*q+k) for q,o in enumerate(Ou) for k,y in enumerate((C(1+2*o[1]),o[2],fp(o[0])) if o else(O(),)*3)];o0=ow(A.r0(p0,I['w']),A.own('c',r)[2]);re=any(ins) or 'nothrow' in MUT;t=A.t
        z=[A.z[I['S'][g]] if re and g<t else(g_('z',g) if 'zconst' not in MUT else G(A.hk,'z')) if g<R else None for g in range(ng(n))];rt,sb=(A.rt,A.sib) if re else tree([kdl(vkof(z[0]),O())]);hv=A.hv if re else g_('hv');seat=[]
        for g,x in enumerate(z): Y=vkof(x) if x else O();p=I['S'][g] if re and g<t else 0;seat.append(dict(on=int(g<t),vk=Y,k=G(ck if 'kconst' not in MUT else A.hk,'k',C(g*('kone' not in MUT)),Y if 'knoY' not in MUT else O()),pi=p,uw=O(),sib=sb[p] if g<t else(O(),O())))
        w=dict(th=[g_('th',g*('thone' not in MUT)) for g in range(ng(n))],ow=[o0],w=I['w'],cap=I['cap'],lm=I['lm'],vo=[o[1] if o else 0 for o in Ou],kd=po(rt,hv,t),rt=rt,hv=hv,t=t,seat=seat)
        B=Bs(dict(w,vi=[o['v'] if o else 0 for o in ins]),n,I['vbal'],idw(I['tp']),[o['c'] if o else O() for o in ins]);As=[name(b) for b in B];a=alg(As,0);p0[1:3]=X(C(I['w']),A.pw(a,r,1)),A.pw(a,r,2);pa=[];rcs=[0]
        for q,o in enumerate(Ou,1):
            if o: p,x=part(o[0],A.co(o[0],r,q),alg(As,q//2),q,o[1],o[2]);w['ow'].append(ow(x,o[0][0]))
            else: p,x=(g_('x',q,0),g_('x',q,1),encaps(pubk(g_('fe',q) if 'fillown' not in MUT else A.dk[0]),g_('fc',q))[0],g_('x',q,3),g_('x',q,4),ln(I['par'])),0;w['ow'].append(g_('ow',q) if 'owconst' not in MUT else O())
            pa.append(p);rcs.append(x)
        f=dict(br=br,n=n,R=R,vbal=I['vbal'],exp=I['exp'],tp=I['tp'],cm=[cm(w['ow'][q],alg(As,q//2),q%2,w['vo'][q-1]) for q in range(1,n)],pa=pa,p0=tuple(p0),**{'as':As});m=txid(f)
        ap=[mka(x,seat[g]['k'],m,g,G(G(A.sd[I['S'][g]],'tn') if 'notn' not in MUT else vkof(x),'tp',x if 'notn' not in MUT else O(),C((I['bid'][g],g*('tpnog' not in MUT))),m if 'tpnom' not in MUT else O(),seat[g]['k'] if 'tpnom' not in MUT else O()) if re and g<t else G(A.hk,'tp',C((bd,g)),m,x)) for g,x in enumerate(z[:R])]
        s.P[h]=dict(j=j,f=f,w=w,B=B,m=m,ap=ap,ins=ins,O=Ou,rc=rcs,I=I,fr=fr,bd=bd,z=z,pq=pq,ck=ck);return True
    dum=lambda s,P,i,tr:G(s.A[P['j']].hk,'s',P['w']['th'][i//2] if 'snoth' not in MUT else O(),P['m'] if 'snom' not in MUT else O(),C((i,P['fr'],tr>>i%2&1)))
    def wit(s,h,tip,l,fee,bd,tr,held):
        P=s.P[h];c=s.ch[tip];f=P['f'];e=ix(l);p=pb(l)
        if not(0<=l<=c.t<l+LIFE and f['br']==branch(c.t) and floor(f['n'],p,f['R'])<=fee and(held or bd==P['bd'])): return
        if 'tipin' in MUT and s.Host(h,tip,l) is None: return
        Y=[[s.y(o,e+d) if o else ydm(s.dum(P,i,tr),e+d) for d in range(p+1)] for i,o in enumerate(P['ins'])]
        f=dict(f,l=l,fee=fee,cm0=cm(P['w']['ow'][0],alg(f['as'],0),0,P['w']['w']-fee),nf0=[name(y[0]) for y in Y],nf1=[name(y[1]) for y in Y if p])
        w=dict(P['w'],**{'in':[dict({k:o[k] for k in('re','bl','nk','rcm','v','a','j')},b=c.born(o['c'],l)) if o else dict(re=0,s=s.dum(P,i,tr)) for i,o in enumerate(P['ins'])]})
        return rel(c,f,w) and(f,w,Y,c.roots(l))
    def mk(s,h,tip,l,fee,bd,fr,tr,held):
        r=s.wit(h,tip,l,fee,bd,tr,held)
        if not r: return
        f,w,Y,ro=r;P=s.P[h];x=stm(f,ro);ck=G(s.A[P['j']].hk,'ck1',C((bd,fr,l,fee,tr*('cktr' in MUT),held*('ckheld' in MUT))),x[0],*x[4],*w['th'],*[q['k'] for q in w['seat']],*(ro if 'cknoro' not in MUT else()));co=lambda a,g:G(ck if a+'plan' not in MUT else P['ck'],a,C(g*(a+'one' not in MUT)))
        return wire(f,ro,Y,P['B'],[pcf(q['k'],q['vk']) for q in w['seat']],P['ap'],co,direct(f['br']) and[enc_witness(w,g,co('ke',g),co('nu',g)) for g in range(ng(f['n']))]),ro
    def Release(s,*a):
        r=s.mk(*a)
        if r: s.box[stm(r[0]['f'],r[1])]=r[0]['pc'];return r[0]
    def RelC(s,n,*a): s.hl['L',n]=not s.P[a[0]]['f']['tp'][0] and s.mk(*a);return bool(s.hl['L',n])
    def Take(s,n,o,ro): s.hl['T',n]=(o,ro);return True
    def leaf(s,x,dp): o,ro=s.hl[x[:2]];s.box[stm(o['f'],ro)]=o['pc'];return o
    idf=lambda s,x:tuple(s.hl[x[:2]][0]['d'])
    def Unite(s,x,y): b=dict(s.box);o=s.rec(x,'')==s.rec(y,'');s.box.clear();s.box.update(b);return o
    def pubs(s,x): o,ro=s.hl[x[:2]];return o['f'],ro
    def Job(s,h,*a): r=s.wit(h,*a);P=s.P[h];return r and dict(f=P['f'],w=r[1],ap=P['ap'][P['w']['t']:],s=[x for x in P['z'][P['w']['t']:] if x and 'jobz' in PM])
    Reply=lambda s,h,g:dict(ap=s.P[h]['ap'][g])
    def TellP(s,h,q): P=s.P[h];A=s.A[P['j']];p=P['f']['p0'];return dict(pk=P['O'][q-1][0][0],v=P['O'][q-1][1],rcm=P['rc'][q]) if q else dict(pk=A.own('c',p[0])[2],v=P['w']['w'],rcm=A.r0(p,P['w']['w']))
    def TellC(s,*a): o=s.nt(*a);return o and dict(pk=o['pk'],v=o['v'],rcm=o['rcm'])
    def List(s,j,b,i,f): o=s.nt(j,b,i);return o and dict(nf=name(s.y(o,f)))
    def Peek(s,k,j,*a):
        A=s.A[j]
        if k=='name': return s.List(j,*a)
        if k=='coin': return dict(nf=G(A.hk,'coin',C(a[0])))
        if k=='dum': P=s.P[a[0]];return not P['ins'][a[1]] and dict(nf=name(ydm(s.dum(P,a[1],a[2]),a[3])))
        st=s.st(a[0]);y,t,f,q=s.ch[a[1]].lv[a[2]]
        if not q or not s.nt(j,a[1],a[2]-q): return False
        A.p=s.nt(j,a[1],a[2]-q)['par'];r=f['p0'][0];v,tx,z=(A.rec(f['p0'][3*q+k],r,3*q-3+k) for k in(0,1,2));p,x=part(st,A.co(st,r,q),alg(f['as'],q//2),q,num(v)//2,tx);ok=p==f['pa'][q-1] and y==cm(ow(x,st[0]),alg(f['as'],q//2),q%2,num(v)//2)
        if not(lst(st[5]) and lst(A.p)) or st[2]>1 or z!=fp(st) and 'rebnofp' not in MUT: return False
        s.vf+=not ok;return ok
