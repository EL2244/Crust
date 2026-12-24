# parties.py: device, host, Scan, prover, merger, closer
from public import *
import public,random
rnd=random.Random(0)
R=lambda:rnd.randbytes(32)
KEM={};TAPE={};APP={};OPEN={};BUILT={}
def enc(ek,co): c=hi('kem',ek,co);KEM[c]=(ek,hi('kk',ek,co));return c,KEM[c][1]
pad=lambda *a:int.from_bytes(hi('pd',*a)[:7],'little')
rcf=lambda K,al,pa,j:hi('ch',K,al,pa,j+1)
def reg(o):
    if 0<=o['v']<MAXV: OPEN.setdefault(tuple(o[k] for k in('kd','bl','nk','rcm','v','a','j')),{k:o[k] for k in('kd','bl','nk','rcm','v','a','j')})
    return o
appr=lambda br,m,g,z,k,pc=None:comp(aty(br),dict(m=m,s=g),[({},dict(z=z,k=k),pc or pcf(k,pub(z)))])[0]
class Key:      # one signer key; dev = its seed; free: a random upgrade word (else zero)
    def __init__(s,nm,rev=False,dev=None,free=False): s.nm=nm;s.dev=dev or s;s.z=R();s.vk=pub(s.z);s.uw=R() if free else Z;s.kd=kdf(s.vk,s.uw);s.log=[];s.rev=rev;s.leak=0;s.own=None
    def reply(s,p,g):
        if P['SG']: SIG[(s.vk,mf(p['f']))]=hi('sg',s.z,mf(p['f']));return
        m=mf(p['f']);k=p['q']['k'][g];pc=pcf(k,s.vk);bid=p['q'].get('bid',0);run=p['q'].get('run',bid);st=dict(ty=p['f']['br'],bid=bid,m=m,g=g,k=k)
        if TAPE.setdefault((s.dev,s if on('d.tkey') else 0)+tuple(v if on('d.t'+a) else 0 for a,v in st.items()),(st,run,s))!=(st,run,s): s.leak=1      # one tape, two transcripts: z is out
        if(m,g,pc) not in APP or APP[(m,g,pc)]['rec']['ty'][1]!=p['f']['br'] and s.rev: APP[(m,g,pc)]=appr(p['f']['br'],m,g,s.z,k)
    def approve(s,q,g):      # the device: a function of seed and request
        A=q['gf'][0];I=[i for i in q['ins'] if i];c=len(q['gf']);S=[K for K in q['seat'] if K]
        if on('d.one') and any(B is not A for B in q['gf']) or on('d.R') and not min(c,P['RS'])<=q['R']<=min(c,P['RX']): return
        if g is None:      # no real input, a throwaway file
            if on('d.throw') and I or on('d.file') and q['A'].mem!=[s]: return
        elif s not in A.mem or not s.own and len(A.mem)>1 and(on('d.t2') and A.t<2 or on('d.rise') and any(a.kd>=b.kd for a,b in zip(A.mem,A.mem[1:])) or on('d.pad') and any(K.kd==h('pp',0,0,p) for K in A.mem for p in range(4))) or on('d.solo') and s.own not in(None,A) or on('d.own') and not all(i['A'] is A for i in I) or on('d.file') and q['A'] is not A or on('d.seat') and q['seat'][g] is not s or on('d.shared') and A.t>1 and q['tp'][0] or on('d.real') and not I: return
        if on('d.st') and('st' in q or len(S)!=A.t or any(K not in A.mem for K in S) or any(q['seat'][q['R']:])): return
        if on('d.cap') and not 0<=q['cap']<=q['w'] or on('d.rng') and any(not 0<=v<MAXV for v in[o['v'] for o in q['outs']+I]+[q['w']]): return
        if q['n']>=P['NX'] or on('d.floor') and q['cap']<floor(q,1) or on('d.lm') and q['lm']>=LMX or on('d.vb') and abs(q['vbal'])>=MAXV or on('d.id0') and q['tp'][1] and not q['tp'][0] or on('d.par') and q.get('par',0)>1 or on('d.spar') and any(o.get('par',0)>1 for o in q['outs']) or on('d.len') and any(len(pby(o.get('part',b'')))>=P['PL'] for o in q['outs']) or on('d.tbal') and q['tp'][1]+q['vbal']!=tpf(q)[3] or on('d.din') and len({ocm(i) for i in I})<len(I) or on('d.dist') and len(set(S))<len(S): return
        if on('d.fill') and any(o['v'] for o in q['outs'] if 'ow' in o): return
        if on('d.bal') and sum(i['v'] for i in I)!=sum(o['v'] for o in q['outs'])+q['w']+q['vbal']: return
        if any(k in q and on('d.'+k) for k in('ow0','part0','part1','cs','late','lmg','run')): return
        p=core(q);g is None or s.reply(p,g);s.log.append(dict(p,m=mf(p['f']),cs=p['cs'] if 'late' not in q else p['cs'][:2]+[Z]*9));return p
US=(1,2,11,12)      # strings: par = u div 10
class File:
    def __init__(s,nm,t,mem):
        s.nm=nm;s.t=t;s.mem=mem;s.T=tree('pn',[k.kd for k in mem]+[h('pp',0,0,p) for p in range(len(mem),4)],2,0);s.vr=R();s.hv=G(s.vr,'hv');s.kd=quo(root(s.T),s.hv,2**t-1);s.ok,s.hk,s.og=(G(s.vr,x) for x in('ok','hk','og'));s.sc={};s.c={}
    def ad(s,u):
        if u not in s.c: bl,nk,dk=(G(s.vr,r,u) for r in('bl','nk','dk'));s.c[u]=dict(bl=bl,nk=nk,pk=pkf(s.kd,bl,nk),ek=hi('ek',dk),par=u//10 if isinstance(u,int) else 0)
        return s.c[u]
    def note(s,u,rcm,v,a,j): d=s.ad(u);return dict(re=1,kd=s.kd,bl=d['bl'],nk=d['nk'],rcm=rcm,v=v,a=a,j=j,u=u,A=s)
    def handle(s): r=R();return owf(G(s.vr,'hr',r),s.ad(('h',r))['pk']),r
    def scan(s,c):      # from keys and chain only
        if id(c) not in s.sc:
            o=list(s.scan(c.par)) if c.par else []
            def tr(x,cm):
                if 0<=x['v']<MAXV and ocm(x)==cm: o.append(reg(x))
            for f,_,_ in(c.blk['fs'] if c.par else()):
                for i,pa in enumerate(f['parts']):
                    al=alf(f,i//2);j=i%2
                    if not(isinstance(pa,tuple) and isinstance(pa[1],int)): continue
                    if i==0:
                        for z in(0,1): w=pa[1]^pad(s.ok,al,pa[0],z);tr(s.note(('r',pa[0],z),hi('ch',s.ok,hi('en',pa[0],w),0),w-f['fee'],al,0),f['cm0'])
                    elif pa[0] in KEM:
                        for u in US:
                            if KEM[pa[0]][0]==s.ad(u)['ek']: K=KEM[pa[0]][1];tr(s.note(u,rcf(K,al,pa,j),pa[1]^pad(K,al,j,u//10),al,j),f['cm'][i-1])
            for i,(ow,v,r) in enumerate(c.mints(c.t-1-P['MAT'])): al,j=alm(c.t-1-P['MAT'],i);tr(s.note(('h',r),G(s.vr,'hr',r),v,al,j),cmf(ow,al,j,v))
            s.sc[id(c)]=(o,c)
        return s.sc[id(c)][0]
tpf=lambda q:q['tp'][:3]+(max(0,q['tp'][1]+q['vbal'])+q.get('more',0),)
def core(q):      # what device and host both compute; q may carry a hostile host's words
    A=q['A'];n=q['n'];c=(n+1)//2;I=q['ins']+[None];cs=q.get('cs') or[ocm(reg(i)) if i else Z for i in I];V=[q['w']]+[o['v'] for o in q['outs']]+[q.get('offv',0)]
    o0=q.get('ow0') or owf(hi('ch',A.ok,hi('en',q['r'],q['w']),0),A.ad(('r',q['r'],q.get('par',0)))['pk']);Gs=[];sm=q.get('sm0',0);gf=q['gf'];acc=rem=0
    for g in range(c):
        sm=(sm+sum(i['v'] for i in I[2*g:2*g+2] if i)-V[2*g]-V[2*g+1]-(q['vbal'] if g==0 else 0))%MOD
        d=dict(th=q['th'][g],sm=sm if g<c-1 or 'sm0' in q else 0,os=o0 if g==0 else Z,w=V[2*g],v1=V[2*g+1],cap=q['cap'] if g==0 else min(0,V[2*g]),lm=q['lm'] if g==0 else q.get('lmg',q['lm']))
        K=q['seat'][g];d['tb']=q.get('tb',2**gf[g].t-1);d['pl']=q.get('pl',{}).get(g,gf[g].mem.index(K) if K in gf[g].mem else 3)
        if g==0: acc,rem=0,d['tb']
        if K: acc|=1<<d['pl'];rem>>=1
        d['st']=q.get('st',{}).get(g,(acc,rem));acc,rem=d['st'];d['Dp']=Df(d['os'],d['w'],d['cap'],d['lm'],q['tp'][0],cs[2*g:2*g+2]);d['D']=Dk(d['Dp'],q.get('kd') or gf[g].kd,q['k'][q.get('kg',0)*g]);d['B']=Bf(d['th'],d['sm'],d['st'],d['D'],n,g);Gs.append(d)
    f=dict(br=q['br'],n=n,vbal=q['vbal'],exp=q['exp'],tp=tpf(q),a=q.get('a') or tuple(name(d['B']) for d in Gs),R=q['R']);parts=[q.get('part0') or(q['r'],q['w']%2**56^pad(A.ok,alf(f,0),q['r'],q.get('par',0)))];ow=[o0]
    for i,o in enumerate(q['outs'],1):
        al=alf(f,i//2)
        if 'ow' in o: parts.append(o['part']);ow.append(o['ow'])
        else: x,K=enc(o['ek'],G(A.og,o['pk'],o['ek'],q['r'],i));parts.append((x,o['v']%2**56^pad(K,al,i%2,o.get('par',0) if on('l.follow') else q.get('par',0))));ow.append(owf(rcf(K,al,parts[i],i%2),o['pk']))
    if 'part1' in q: parts[1]=q['part1']
    f.update(parts=tuple(parts),cm=tuple(cmf(ow[i],alf(f,i//2),i%2,V[i]) for i in range(1,n)))
    return dict(q=q,f=f,G=Gs,ow=ow+[Z],cs=cs,A=A)
def req(A,br,ins,outs,vbal=0,tp=(0,0,0),cap=7,lm=99,exp=0,n=None,who=None,w=None):      # one file for all groups; inputs and outputs in random slots
    B=ins[0]['A'] if ins else A;who=who or B.mem[:B.t];n=max(n or 2,len(ins),len(outs)+1,2*len(who)-1);c=(n+1)//2;I=list(ins)+[None]*(n-len(ins));rnd.shuffle(I)
    O=[dict(pk=d['pk'],ek=d['ek'],par=d['par'],v=v) for d,v in outs];O+=[dict(ow=R(),part=(R(),R()),v=0) for _ in range(n-1-len(O))];rnd.shuffle(O)
    w=sum(i['v'] for i in ins)-sum(o['v'] for o in O)-vbal if w is None else w
    return dict(A=A,br=br,n=n,vbal=vbal,exp=exp,tp=tp,ins=I,outs=O,th=[R() for _ in range(c)],r=R(),w=w,cap=min(cap,w) if w>0 else cap,lm=lm,k=[R() for _ in range(c)],zf=[R() for _ in range(c)],gf=[B]*c,seat=(who+[None]*c)[:c],R=max(len(who),min(c,P['RS'])))
def where(c,cm,l):
    for b in c.anc[1:l+1]:
        for i,x in enumerate(b.lv):
            if x[:62]==cm: c.anchor(l);return era(b.t-1),path(b.T,i)+path(c.anc[l].TT,b.t-1)
def reads(c,l,o,cc,b,how=None):
    rd={}
    for g in range(b,era(l)):
        g2=o.get('fo',g);Q,T,pd=filef(c.anc[l].F.get(g2,()));v=name(oy(o,g,cc))
        for a,q in enumerate(Q[:2**P['DF']]):
            for k in range(3):
                if q[k]<v<q[k+1] or how=='lo' and q[k]==v<q[k+1] or how=='hi' and q[k]<v==q[k+1]: rd[g]=(q,k,path(T,a)[:P['CUT']])
        if g not in rd and how=='pad' and len(Q)<2**P['DF']: rd[g]=(pd,0,path(T,len(Q))[:P['CUT']])
        if g not in rd and how=='fake': rd[g]=((0,MX,MX,MX),0,path(T,0)[:P['CUT']])
    return rd
def wit(c,p,l,fee,how=None,ss={}):      # form, and ports and witness by group
    q=p['q'];A=p['A'];f=dict(p['f']);m=mf(f);e=ix(l,f['br']);pp=pb(l,f['br']);n=f['n'];I=[];Y=[];seen=set(q.get('av',()));Gs=p['G'];out=[]
    for i,o in enumerate((q['ins']+[None])[:2*len(Gs)]):
        if o and o['re']:
            cc=o.get('c') or ocm(o);b,pa=where(c,cc,l) or(0,());b=o.get('b',b);o=dict(o,c=cc,b=b,path=pa);o['rd']=reads(c,l,o,cc,b,how);y=[oy(o,e+d,cc) for d in range(pp+1)]
        else:
            o=dict(o or dict(re=0,v=0,**({'s':Z} if i==n else{})))
            for t in range(P.get('TRY',999)):
                s=o.get('s') or ss.get(i) or G(A.hk,q['th'][i//2],m,i%2 if on('h.slot') else 0,q.get('fr',0),t);y=[ydm(s,e+d,o.get('c',Z)) for d in range(pp+1)]
                if 's' in o or i in ss or all((not c.has(e+d,name(v)) or not on('h.s')) and(name(v) not in seen or not on('h.dist')) for d,v in enumerate(y)): break
            else: f['notry']=1
            f['tr']=max(f.get('tr',0),t);o['s']=s;o.setdefault('b',e)
        seen|={name(v) for v in y};I.append(o);Y.append(tuple(y+[Z])[:2])
    f['l']=l;fee=floor(f) if fee is None else fee;f.update(fee=fee,oc=cmf(Z,alf(f,len(Gs)-1),1,Gs[-1]['v1']),on=tuple(name(v) for v in Y[-1][:pp+1]),cm0=cmf(p['ow'][0],alf(f,0),0,q['w']-fee),nf=tuple(tuple(name(v) for v in y[:pp+1]) for y in Y[:n]))
    for g,d in enumerate(Gs):
        B=q['gf'][g];k=q['k'][g if not P['SG'] else q.get('kg',0)*g];K=q['seat'][g];d2=Gs[g-1];vk=K.vk if K else pub(q['zf'][g]) if g<f['R'] else Z;ip=q.get('ip',{}).get(g,pcf(k,vk))
        if not K and g<nap(f) and(m,g,ip) not in APP: APP[(m,g,ip)]=appr(f['br'],m,g,q['zf'][g],k)      # a filler, by the host
        w=dict(d,on=bool(K),vk=vk,uw=K and K.uw,path=path(B.T,d['pl']),kd=q.get('kd') or B.kd,rq=root(B.T),hv=B.hv,k=k,ke=R(),th2=d2['th'],sm2=d2['sm'],st2=d2['st'],D2=d2['D'],Ds=d2['Dp'],ow=p['ow'][2*g:2*g+2],**{'in':I[2*g:2*g+2]})
        pt=dict(y=tuple(Y[2*g:2*g+2]),B=d['B'],B2=d2['B'])
        if f['br']==0 or P['SG']: pt['nu']=R()
        if P['SG']:
            g2=g if K else([j for j,x in enumerate(q['seat']) if x]+[g])[0];K=q['seat'][g2];ip=0
            if K: w.update(vk=K.vk,uw=K.uw,path=path(B.T,Gs[g2]['pl']))
            w['sig']=SIG.get((w['vk'],m));pt.update(ct=X(w['sig'] or Z,h('st',k,pt['nu'],256)) if g<f['R'] else Z,wr=tuple(wrf(k,kxf(o['nk'],o['rcm'],o['c']),o['bl'],pt['nu'],i) if o['re'] else R() for i,o in enumerate(w['in'])))
        out.append((pt,w,ip))
    return f,out
def xof(c,f): return xmk(f,f.get('A2') or c.anchor(min(f['l'],c.t)))
def comp(ty,x,pw,grind=True,g0=0):      # Leaf: the groups of a form, a sheaf to a stub
    d=sdep(ty[1]) if ty[0]=='L' else 0;out=[]
    for u in range(0,len(pw),2**d):
        N=P['RN'];Bs=[dict(key=R(),pt=pt,ip=ip,o=orc(w),sib=[()]*N,n=[0]*N,ms=[0]) for pt,w,ip in pw[u:u+2**d]];st=[0]*N;r=dict(ty=ty,nx=nxf(x),gi=0)
        for i in range(N):
            cc=lambda b:cs_(r,b,rtf(b['o'],b['ip'],ty[0]),i+1)[i];Ls=[[cc(b) for b in Bs]+[0]*(2**d-len(Bs))]
            for k in range(d-1): a=Ls[-1];Ls.append([h('oct',a[j],a[j+1],i+1,k+1) if a[j] else 0 for j in range(0,len(a),2)])
            for k,b in enumerate(Bs): b['sib'][i]=tuple(Ls[j][k>>j^1] for j in range(d))
            for nn in range(99):
                Bs[0]['n'][i]=nn;st[i]=top(r,Bs[0],i,Ls[0][0] if d else cc(Bs[0]));q=dleaf(ty,x,st,u+g0,i+1)
                if (q['g'][i]==0)==(grind is True or i!=grind): break
            for b in Bs: b['n'][i]=nn;b['ms'].append(msg(b['o'],q['rho'],i+1))
        out+=[dict(k='L',rec=dleaf(ty,x,st,u+k+g0),body=b,head=dict(key=b['key'],pt=b['pt'],Rt=rtf(b['o'],b['ip'],ty[0]),sib=b['sib'],n=b['n'])) for k,b in enumerate(Bs)]
    return out
def release(c,f,pw,aps=None,grind=True):      # form, stubs, bodies
    br=branch(c.t);m=mf(f)
    if f['br']==0:
        for pt,w,_ in pw: w and pt.setdefault('ew',ewf(w,pt['nu']))
    Ls=comp(f.get('ty') or lty(br,f['l']),xof(c,f),pw,grind)
    aps=[(aps or{}).get(g) or APP.get((m,g,pw[g][2])) or appr(br,m,g,R(),R(),pw[g][2]) for g in range(nap(f))]      # no approval at hand: a false one
    F=dict(f=f,st=tuple(y['rec']['stub'] for y in Ls[::2**sdep(Ls[0]['rec']['ty'][1])]),L=Ls)
    for g,y in enumerate(Ls): y.update(F=F,ref=g)
    return attach(F,aps,br)
def attach(F,aps,br):
    F['ast']=tuple(y['rec']['stub'] for y in aps)
    for g,a in enumerate(aps): F['L'][g]['ap']=dict(a,rec=dleaf(aty(br),dict(m=mf(F['f']),s=g),a['rec']['stub'],0))
    return F
recs=lambda x:[x['rec']]+([x['ap']['rec']] if x.get('ap') else[])
bods=lambda x:[x['body']]+([x['ap']['body']] if x.get('ap') else[])
def clock(us,dep):
    pos=rnd.sample(range(2**dep),len(us));lv=[R() for _ in range(2**dep)]
    for j,u in zip(pos,us): lv[j]=u
    Ls=[lv]
    while len(Ls[-1])>1: a=Ls[-1];Ls.append([h('ck',a[i],a[i+1]) for i in range(0,len(a),2)])
    return [((Ls[-1][0],dep,j),tuple(((j>>k)&1,Ls[k][(j>>k)^1]) for k in range(dep))) for j in pos]
fill=lambda k,cb=0:(list(k)+[None]*9)[:cb or P['CB']]
def hdr(kids,cb=0):      # kids: a content a slot, or None (void, or born dead)
    kids=fill(kids,cb);return dict(tys=tuple(tuple(y['ty'] for y in recs(x)) if x else() for x in kids),nm=tuple(nmf(recs(x)) if x else Z for x in kids),pi=tuple(wt(recs(x)) if x else 0 for x in kids))
def merge(ty,jobs,dep=None,extra=0,grind=-1):      # one level under shared roots; job = (kids, hd)
    dep=max((len(jobs)+extra-1).bit_length(),rnd.randrange(P['DK']+1)) if dep is None else dep;jobs=[(fill(a,ty[3]),b) for a,b in jobs]
    O=[orc([(recs(s),bods(s)) if s is not None else((),()) for s in kids]) for kids,hd in jobs]+[orc(None) for _ in range(extra)]
    N=P['RN'];B=[dict(o=o,ms=[0],pa=[],st=[],cl=[0]*N+[hi('om',o)[:16]]) for o in O];out=[]
    for i in range(N):
        for b,(s,pa),jb in zip(B,clock([es_(b)[i] for b in B],dep+(grind==9 and i==1)),jobs+[0]*extra):
            b['st'].append(s if grind!=8 else s[:2]+(2**dep,));b['pa'].append(pa)
            for nn in range(99 if jb else 0):
                b['cl'][i]=nn if grind not in(6,7) or i else 2**(P['ZB']['N%d'%ty[3]][0]+8)+(nn if grind==7 else nn-64);b['r']=dnode(ty,jb[1],b['st'],b['cl'],(),i+1)
                if i==grind: b['cl'][i]=(nn+1<<P['NL'])-1;b['r']=dnode(ty,jb[1],b['st'],b['cl'],(),i+1,P['NL'])
                if (b['r']['g'][i]==0)==(i!=grind) and(grind!=5 or i or dnode(ty,jb[1],b['st'],b['cl'],(),1,P['NL'])['cl'][0]<nn): break
            b['ms'].append(msg(b['o'],b['r']['rho'],i+1) if jb else R())
    for i,(kids,hd) in enumerate(jobs):
        r=B[i].pop('r')
        r['nv']=tuple(nat(hd,c,recs(s),r['rho']) if s is not None else junk(O[i],c,r['rho']) if hd['tys'][c] else nat(hd,c,[],r['rho']) for c,s in enumerate(kids))
        BUILT[r['stub']]=hd;out.append(dict(k='N',rec=r,body=B[i],sl=list(kids),xs=B[len(jobs):]))
    return out
def leaves(x): return [x] if x['k']=='L' else[y for s in x['sl'] if s for y in leaves(s)]
depth=lambda x:0 if x['k']=='L' else 1+max([0]+[depth(s) for s in x['sl'] if s])
def items(tops): return[('full' if x['k']=='L' else 'top',x) for x in tops]+[('head',y) for x in tops if x['k']=='N' for y in leaves(x) if not y.get('skip')]
def seal(I): return orc(([(k,recs(x)) for k,x in I],[[x['head']] if k=='head' else bods(x) for k,x in I]))
def block(seals,extra=(),logs=(),hand=None):      # seals: (items, seal or None)
    fs=[];idx={};rt=[];log=[];S=[]
    def put(y):
        if y.get('skip'): return None
        F=y['F']
        if id(F) not in idx: idx[id(F)]=len(fs);fs.append((F['f'],F['st'],F['ast']))
        return(idx[id(F)],y['ref'])
    def oc(x):
        r=x['rec']
        if x['k']=='L': return('L',put(x),[(y['ty'],y['x'],y['stub'],y['gi']) for y in recs(x)])
        for d in r['stub']:
            if d[:2] not in rt: rt.append(d[:2])
        return('N',r['ty'],{k:v for k,v in r['hd'].items() if k!='nm'},[(rt.index(d[:2]),d[2]) for d in r['stub']],r['cl'],
          [('V',oc(sl),r['hd']['nm'][c],r['nv'][c]) if sl is not None else('D',r['hd']['nm'][c],r['nv'][c]) for c,sl in enumerate(x['sl'])])
    def lg(x):
        if id(x) not in idx: idx[id(x)]=len(log);log.append(oc(x))
        return idx[id(x)]
    for I,s in seals: S.append(dict(items=[(k,lg(x) if k=='top' else put(x)) for k,x in I],one=1 if any(x.get('lone') for k,x in I) else 2,o=seal(I) if s is None else s))
    for y in extra: put(y)
    for y in logs: lg(y)
    mi=[];b=dict(fs=fs,log=log,roots=rt,seals=S,mints=mi);rest=P['SUB']+sum(f['fee']-floor(f) for f,_,_ in fs)
    if hand and rest>=9: rest-=7;mi.append((hand[0],7,hand[1]))
    return dict(b,out=max(rest,0))
def reset(seed):
    rnd.seed(seed)
    for d in(KEM,TAPE,APP,OPEN,BUILT,SIG,TSIG,ORC,public._CK,COIN): d.clear()
