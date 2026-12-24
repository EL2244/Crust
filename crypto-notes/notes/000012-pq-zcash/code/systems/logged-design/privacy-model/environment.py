# The environment: random hostile scripts run on both worlds; a script counts when the views differ or the run breaks off.
# python3 environment.py N [steps= s0= j= ct=1 show= tail=] [drop= var= mut= pm= uns= alt= opt=] [each=set:item+item,...]
# alt changes a hidden fact in the real world only; opt=halt also tests the halting events on sound runs.
import terms,random,collections,sys,re
from equivalence import *
from public import *
import real,ideal
TK=set('pk ek dk ak nk rcm nf B pf y cm pa p0 a as cm0 nf0 nf1 vk uw th ow bl s tg ce lb sa k hv pc ap d rt kd sib'.split());ALT=set();OPT=set()
def flat(x,k=None,o=None):
    o=[] if o is None else o
    if isinstance(x,dict): [flat(x[q],q,o) for q in sorted(x)]
    elif isinstance(x,(list,tuple)) and k!='tp': o.append(('len '+str(k),C(('l',len(x)))));[flat(q,k,o) for q in x]
    else: o.append((k,x if k in TK else C(('n',x))))
    return o
class Pr(tuple): pass      # one value in both worlds
def W(x,w): return x[w] if isinstance(x,Pr) else{k:W(v,w) for k,v in x.items()} if isinstance(x,dict) else type(x)(W(v,w) for v in x) if isinstance(x,(list,tuple)) else x
def Z(a,b,k=None): return {q:Z(a[q],b[q],q) for q in a} if isinstance(a,dict) else type(a)(Z(x,y,k) for x,y in zip(a,b)) if isinstance(a,(list,tuple)) and k!='tp' else Pr((a,b)) if k in TK else a
L2=lambda f,*a:Pr(f(*W(a,w)) for w in(0,1))
class Env:
    def __init__(s,sd):
        terms.reset();C('zero');s.r=r=random.Random(sd);s.po=p=r.choice((.15,.5,.85));t=r.choice((2,3));pr=lambda:(0,0,0,r.choice((1,2)))
        s.cf=cf=[(1,[0],1,pr()),r.choice(((1,[1],0,pr()),(2,[1,2],1,pr()))),(t,[2,3,4],1,pr())];s.ao=[r.random()<p+.1 for _ in cf];mk={}
        for j in range(3):
            for u in range(J): mk['A',j,u]=s.km(j);mk['H',j,u]=s.km(j);mk.setdefault(('K',j,cf[j][3][u],KI[u]),r.random()<.2+p*.6)
        c0=[(c[0],c[1][::-1]+[9+j]*(len(c[1])==2),*c[2:]) if 'file' in ALT and not s.ao[j] else c for j,c in enumerate(cf)]
        c0=[(c[0]-1,)+c[1:] if not s.ao[j] and 't%d'%c[0] in ALT else c for j,c in enumerate(c0)];s.c0=c0
        s.W=(real.Real(c0),ideal.Ideal(cf,mk));s.R,s.F=s.W;s.eq=Eq();s.tr=[];s.tips=[0];s.nb=s.nz=s.nid=s.nh=0;s.plans=[];s.rels=[];s.specs=[];s.forms=[];s.ss=[];s.hd=[];s.ob=[];s.ct=collections.Counter();s.blk={};s.at={};s.sw={};s.keep=[];s.q=[];s.ra=0
        for j in range(3):
            for u in range(J): s.F.rm['R',('H',j,u)]=r.random()<p
        z,uws,hv=s.z(),s.z(),s.z();cy=s.do('Dev',s.z(),0,s.z())['vk'];s.fl=[]
        for Y,zz in((L2(vkof,z),z),(cy,'dev')): T=[tree([kdl(Y[w],uws[w])]) for w in(0,1)];rt=Pr(x[0] for x in T);s.fl.append(dict(rt=rt,hv=hv,t=1,kd=L2(po,rt,hv,1),st=dict(on=1,vk=Y,uw=uws,pi=0,sib=Z(T[0][1][0],T[1][1][0],'sib'),z=zz)))
        s.zb,s.zn=s.z(),s.z();s.zs=[(L2(pk,L2(ak,s.zb,f['kd']),s.zn),L2(pubk,s.z()),0,s.z(),s.z(),0) for f in s.fl]
    def km(s,j): r=s.r;b=s.ao[j] and r.random()<.9;return dict(bl=b,nk=b or r.random()<s.po,sa=r.random()<.45+s.po*.3)
    def z(s): s.nz+=1;t=N(('z',s.nz));s.eq.add(t,t);return Pr((t,t))
    def pair(s,w,t): p=s.eq.pair(w,t);return p and Pr(p)
    def do(s,mv,*a):
        mv!='Scan' and s.tr.append((mv,)+tuple(x for x in a if isinstance(x,(int,str,tuple))));o=[]
        for w in(0,1):
            try: o.append(getattr(s.W[w],mv)(*W(a,w)))
            except ideal.Refuse as e: raise Mis('F ends: '+str(e))
        nm=mv+(' '+a[0] if mv=='Peek' else'')
        if mv=='Scan':
            g=lambda x:x[:5] if not ALT else(x[0],x[2])+x[4:5]*('in' in ALT)
            if list(map(g,o[0]))!=list(map(g,o[1])): raise Mis('Scan %s real %s ideal %s'%(a,[g(x) for x in o[0] if g(x) not in map(g,o[1])],[g(x) for x in o[1] if g(x) not in map(g,o[0])]))
            for x,y in zip(*o): [s.eq.add(p,q,'text') for p,q in zip(x[5],y[5]) if not ALT]
            return o[1]
        if bool(o[0])!=bool(o[1]): raise Mis('answer of %s real %s'%(nm,bool(o[0])))
        s.ct[nm+(' ok' if o[0] else' no')]+=1
        if not isinstance(o[0],dict): return o[0]
        x,y=flat(o[0]),flat(o[1])
        if[k for k,_ in x]!=[k for k,_ in y]: raise Mis('shape of '+nm)
        for(k,p),(_,q) in zip(x,y): s.eq.add(p,q,nm+'.'+str(k))
        s.eq.sat();return Z(*o)
    def addr(s):
        r=s.r;S=[[s.pair(0,x[i]) if i in(0,1,3,4) else x[i] for i in range(6)] for A in s.R.A for x in A.str];M=[tuple(x) for x in S if None not in x]
        if r.random()<.7: return r.choice(M or s.zs) if r.random()<.8 else r.choice(s.zs)
        x=[y if y is not None else s.z() for y in r.choice(sorted(S,key=lambda y:y.count(None)!=1)[:r.choice((2,12))])];i=r.choice((0,1,2,2,3,4,5,6,6,6))
        if i<6: x[i]=r.randrange(3) if i in(2,5) else r.choice([y[i] for y in S if y[i]]+[s.z()]+[Pr((C('any'),)*2),Pr((C('weak'),)*2)]*(i==1))      # 'weak': a key made by the attacker, under which encapsulation is predictable (terms.py)
        return tuple(x)
    tx=lambda s:s.pair(0,s.r.choice(list(s.eq.K[0]))) if s.r.random()<.08 else C(('tx',s.r.randrange(3)))
    junk=lambda s,n=5:tuple(s.z() for _ in range(n))+(ln(0),)*(n==5)
    def ows(s):
        o=[(0,x['ow'],3,None) for x in s.hd]
        for f in s.r.sample(s.forms,min(8,len(s.forms))):
            w=s.r.randrange(2)
            for q,c in enumerate([f.get('cm0')]+f['cm']):
                x=c and peek(c[w]);p=x and x[:2]==('h','cm') and s.pair(w,x[2])
                if p: o.append((q,p,num(x[5]),f))
        return o
    def out(s):
        r=s.r;x=r.random();O_=s.ows() if x<.25 else 0
        if O_: q,p,v,f=r.choice(O_);return dict(q=q,ow=p,v=r.choice((v,v,2)),pa=f['pa'][q-1] if f else s.junk())
        o=dict(st=s.addr(),v=r.choice((0,2,4,4,4)),tx=s.tx(),co=s.z())
        if x>.8 and s.forms:      # a seen ciphertext again, under its key if Z has it
            c=r.choice(r.choice(s.forms)['pa'])[2];y=peek(c[0]);o['ck']=(c,y[0]=='kem' and s.pair(0,H('kk',*y[1:])) or s.z())
        if x>.93: o['pa']=s.junk()
        if .7<x<.8: o['bad']=(r.choice((3,4,5)),s.z())
        return o
    def opn(s,tip,i):
        try:
            w=s.r.randrange(2);g=lambda t,tg:peek(t)[2:] if peek(t)[:2]==('h',tg) else[][0];o,a,j,v=g(s.W[w].ch[tip].lv[i][0],'cm');rc_,p=g(o,'ow');A,n=g(p,'pk');bl,k=g(A,'ak');nk,=g(n,'nk')
        except(IndexError,ValueError): return
        d={q:s.pair(w,t) for q,t in dict(bl=bl,nk=nk,rcm=rc_,a=a,kd=k).items()};return None not in d.values() and dict(d,re=1,j=num(j),v=num(v))
    def nid_(s): s.nid+=1;return s.nid
    def spec(s,tip,outs=None,n=None):
        r=s.r;n=n or r.choice((2,2,3,4,5));c=s.R.ch[tip];fl=r.choice(s.fl);ins=[];C_=ng(n);lk=0;R=min(C_,RST)
        if not outs and c.lv and r.random()<.4:
            o=[x for x in(s.opn(tip,i) for i in r.sample(range(len(c.lv)),min(8,len(c.lv)))) if x]
            if o: ins=o[:1];fl=next((f for f in s.fl+s.specs if f['kd']==o[0]['kd']),fl);s.ct['theft try']+='st' not in fl
        ins+=[dict(re=0,s=r.choice(s.ss[-4:]+[O()]) if r.random()<.25 else s.z()) for _ in range(n-len(ins))];Ou=outs or[s.out() for _ in range(n-1)];w=r.choice((3,4))
        for o in list(Ou):
            if 0<o.get('q',0)<n and r.random()<.7: Ou[o['q']-1]=o
        o0=L2(ow,s.z(),s.zs[0][0]);p0=s.junk(3*n);O_=[o for o in s.ows() if o[3] and not o[0]]
        if 'luck' in OPT: hr={P['f']['p0'][0] for P in s.R.P.values()};O_=[o for o in O_ if o[3]['n']==n and o[3]['p0'][0][0] in hr]
        if O_ and not outs and r.random()<.3+.6*('luck' in OPT): q,o0,v,f=r.choice(O_);p0=(f['p0']+p0)[:3*n];w=v+r.choice((1,2));lk='luck' in OPT and f['n']==n and next((P for P in s.R.P.values() if P['f']['p0'][0]==p0[0][0]),0);w=lk['w']['w'] if lk else w
        z=[s.z() for _ in range(C_)];seat=[dict(on=0,vk=L2(vkof,x),z=x,uw=O(),pi=0,sib=(O(),O())) for x in z];seat[:1]=[fl['st']] if 'st' in fl else fl['seat'][:1];vb=sum(x.get('v',0) for x in ins)-sum(o['v'] for o in Ou)-w
        sp=dict({k:fl[k] for k in('rt','hv','t','kd')},n=n,R=R,vbal=vb,exp=0,tp=(s.nid_() if vb<0 else 0,0),th=[s.z() for _ in z],o0=o0,p0=p0,out=Ou,w=w,cap=w,lm=40,seat=[dict(x,k=s.z()) for x in seat],ins=ins,d='fresh',lk=lk and(lk['j'],lk['I']['par'],s.z(),s.z()));s.specs.append(sp);return sp
    def vary(s,sp):
        r=s.r;sp=dict(sp,out=list(sp['out']),ins=[x if x['re'] or r.random()<.6 else dict(re=0,s=s.z()) for x in sp['ins']]);x=r.randrange(16);q=r.randrange(sp['n']-1);o=sp['out'][q]
        if x==0: sp['out'][q]=dict(o,pa=s.junk())
        if x==1: sp['out'][q]={k:v for k,v in o.items() if k!='pa' or 'ow' in o}
        if x==2: sp['out'][q]=dict(s.out(),v=o['v'])
        if x==3: sp['exp']=30
        if x==4: sp['p0']=sp['p0'][:1]+(L2(X,sp['p0'][1],C(1)),)+sp['p0'][2:]
        if x==5: g=r.randrange(len(sp['th']));sp['th']=[s.z() if i==g else t for i,t in enumerate(sp['th'])]
        if x==6: sp['R']=ng(sp['n'])
        if x==7: z=s.z();sp['seat']=[y if y['on'] else dict(y,vk=L2(vkof,z),z=z) for y in sp['seat']]
        return dict(sp,d='vary%d'%x+sp['d'][-5:])
    def make(s,sp,tip,l,fee):
        n=sp['n'];e=ix(l);p=pb(l);o=[];fee=max(fee,floor(n,p,sp['R']))
        for w in(0,1):
            q=W(sp,w);cs=[incm(x,q['kd']) if x['re'] else O() for x in q['ins']];Y=[[name(ynf(kx(x['nk'],x['rcm'],c),c,e+d) if x['re'] else ydm(x['s'],e+d)) for x,c in zip(q['ins'],cs)] for d in(0,1)]
            q.update({'in':q['ins']},ow=[q['o0']],vo=[x['v'] for x in q['out']],vi=[x.get('v',0) for x in q['ins']]);As=[name(b) for b in Bs(q,n,q['vbal'],idw(q['tp']),cs)];pa=[]
            if q.get('lk'): A=s.R.A[q['lk'][0]];A.p=q['lk'][1];a=alg(As,0);r_=q['p0'][0];q['p0']=(r_,)+((X(C(q['w']),A.pw(a,r_,1)),A.pw(a,r_,2)) if w==0 else(X(C(q['w']),N(('l1',a,r_))),N(('l2',a,r_))))+q['p0'][3:]
            for i,x in enumerate(q['out'],1):
                if 'st' in x: y,rr=part(x['st'],x['co'],alg(As,i//2),i,x['v'],x['tx'],x.get('ck'),x.get('bad'));x=dict(dict(pa=y,ow=ow(rr,x['st'][0])),**x)
                pa.append(x['pa']);q['ow'].append(x['ow'])
            c=[cm(q['ow'][i],alg(As,i//2),i%2,v) for i,v in enumerate([q['w']-fee]+q['vo'])];o.append((dict({k:q[k] for k in('n','R','vbal','exp','tp','p0')},br=q.get('br',branch(s.R.ch[tip].t)),cm=c[1:],cm0=c[0],pa=pa,l=l,fee=fee,nf0=Y[0],nf1=Y[1]*p,**{'as':As}),q))
        f=Z(o[0][0],o[1][0]);m=L2(txid,f);ap=[]
        for g,x in enumerate(sp['seat'][:sp['R']]):
            pc=L2(pcf,x['k'],x['vk']);z=x.get('z');ap.append(s.do('Dev',m,g,x['k'])['ap'] if z=='dev' else L2(mka,z,x['k'],m,g,s.z()) if z else next((Pr(a) for a in s.eq.aps if any(aver(pc[w],am(m[w],g),a[w]) for w in(0,1))),s.z()))
        return f,Pr((o[0][1],o[1][1])),ap,sp
    def post(s,tip,it,mi=()):
        s.nb+=1;b=s.nb;s.at[b]=set(s.F.told);s.tr.append(('forms',[x[3] and x[3]['d'] for x in it],len(mi)));a=[x[:3] for x in it]
        if UNS and s.R.Post(b,tip,W(a,0),W(mi,0)):
            s.tips.append(b);h=s.halt(s.tips[1:]);s.tips.pop();s.keep.append(s.R.ch.pop(b))
            if h: s.ct['halt '+h]+=1;return
        if not s.do('Post',b,tip,a,mi): return
        s.tips.append(b);s.blk[b]=(tip,it,mi)
        for x in it:
            if x[1]: s.forms.append(x[0])
            for(k,p),(_,q) in zip(flat(W(x[0],0)),flat(W(x[0],1))): s.eq.add(p,q,'posted '+str(k))
        for p,q in zip(s.R.ch[b].lv,s.F.ch[b].lv): s.eq.add(p[0],q[0],'leaf')
        for j in range(3): s.do('Scan',j,b)
        h='halt' in OPT and not UNS and b%4==0 and s.halt([b])
        if h: raise Mis('HALT '+h)
        return b
    def mints(s):
        r=s.r;O_=[(x['ow'],x['s']) for x in s.hd]*3+[(o[1],r.choice([x['s'] for x in s.hd]+[o[3]['p0'][0] if o[3] else s.z()])) for o in s.ows()[-2:]];return [r.choice(O_)+(r.choice((4,4,5)),) for _ in range(r.choice((0,0,1,1,3)) if O_ else 0)]
    def halt(s,bs):
        R,F=s.W;T={};cl={};M={};La={};hon=set();eta={};tie=[];put=lambda v,y:T.setdefault(v,y)!=y and tie.append(1);u=lambda c:c not in UNS
        for h,P in R.P.items():
            k=F.H[h];Q=F.P[k];f=P['f'];A=R.A[P['j']];A.p=P['I']['par'];M[P['m']]=(P,Q,k);La[tuple(f['as'])]=k;eta[A.r0(f['p0'],P['w']['w'])]=1;eta[P['j'],alg(f['as'],0),f['p0'][0]]=k in F.inL
            for q,o in enumerate(P['w']['ow']):
                cl[o]=not(Q['open'] or F.rm.get(('R',k,q)));q and hon.add((f['pa'][q-1],f['cm'][q-1],alg(f['as'],q//2),q))
                for v in([P['w']['vo'][q-1]] if q else range(P['w']['w']))*cl[o] if q else range(P['w']['w']*cl[o]): put(cm(o,alg(f['as'],q//2),q%2,v),('cm',k,q,v))
            if not Q['open']:
                for g,a in enumerate(f['as']): put(a,('B',k,g))
                for i,o in enumerate(P['ins']): [put(name(ydm(R.dum(P,i,t),g)),('dm',k,i,t,g)) for t in(0,3) for g in range(6) if not o]
        for b in s.tips[1:]:
            for j in range(3): [put(name(R.y(o,g)),('y',o['c'],g)) for o in R.scan(j,R.ch[b]).values() if o['t']==R.ch[b].t-1 for g in range(6)]
        if tie: return 'tie'
        for b in bs:
            c=R.ch[b];s.ct['halt tests']+=1
            for y,t,f,q in c.lv[len(c.par.lv):]:
                if q is None:
                    if y in T and u('mint'): return 'mint term'
                    continue
                for j,A in enumerate(R.A):
                    if q and u('early') and(f['pa'][q-1],y,alg(f['as'],q//2),q) not in hon:
                        for i,x in enumerate(A.str):
                            K=decaps(A.dk[i],f['pa'][q-1][2])
                            if f['pa'][q-1][3:5]==part(x,0,alg(f['as'],q//2),q,0,O(),(O(),K))[0][3:5] and('B',('A',j,i),0) not in s.at[b]: return 'early'
                    for A.p in range(3*(not q and u('guess'))):
                        d=A.chg(f)
                        if d and d[1] in eta and not eta.get((j,alg(f['as'],0),f['p0'][0])): return 'guess'
                if q or stm(f,c.par.roots(f['l'])) in R.box: continue
                P,Q,k=M.get(txid(f),(0,0,0));e=ix(f['l']);tb=P and Q['open'] and k in F.inL and(len(F.rp[k])>=Q['t'] or not u('reply')) and(not u('leaf') or all(c.par.born(o['c'],f['l']) is not None for o in P['ins'] if o))
                tb=tb and(not u('dev') or f['fee']<=P['I']['cap'] and f['l']<=P['I']['lm'] and f['cm0']==cm(P['w']['ow'][0],alg(f['as'],0),0,P['w']['w']-f['fee']) and all(v==name(R.y(o,e+d)) for d in(0,1) for v,o in zip(f['nf%d'%d],P['ins']) if o))
                if tuple(f['as']) in La and not tb and u('list'): return 'list'
                if any(v in T for v in f['as']+f['cm']+[f['cm0']]) and u('show'): return 'show'
                if any(v in T and not(tb and P['ins'][i]) for d in(0,1) for i,v in enumerate(f['nf%d'%d])) and u('name'): return 'name'
            fs=[x[2] for x in c.lv if x[3]==0]
            for nm,L in(('rcm',[x[0] for x in c.lv]),('rplan',[txid(f) for f in fs if txid(f) in M]),('rspend',[T[v][1] for f in fs for v in f['nf0'] if T.get(v,'-')[0]=='y'])):
                if len(set(L))<len(L) and u(nm): return nm
        if u('blind') and any(('O',('A',j,i)) not in F.told and s.pair(0,x[0]) or not F.mk['A',j,i]['sa'] and s.pair(0,x[4]) for j,A in enumerate(R.A) for i,x in enumerate(A.str)): return 'blind'
    def forge(s,x,tip):
        r=s.r;f={k:list(v) if isinstance(v,list) else v for k,v in x[0].items()};t=s.R.ch[tip].t
        for _ in range(r.choice((1,1,2,3))):
            k=r.choice(('as','cm','cm0','nf0','nf1','pa','p0','fee','l','names','names','tp','list','out','out'));g=r.choice(s.forms or[f]);k2=r.choice((k,k,'as','cm','nf0'))
            if k=='fee': f[k]+=1
            elif k=='tp': f[k]=(s.nid_(),0)
            elif k=='names': f['nf0'],f['nf1']=[[s.z() for _ in f[q]] for q in('nf0','nf1')]
            elif k=='l': f.update(l=t,br=branch(t),nf1=(f['nf1'] or[s.z() for _ in f['nf0']])*pb(t))
            elif k=='list' and g['n']==f['n']: f.update({q:g[q] for q in r.choice((('as','p0'),('as','pa','cm'),('as','p0','cm0','fee'))) if q in g})
            elif k=='out' and g['n']==f['n']: q=r.randrange(f['n']-1);f['cm']=list(f['cm']);f['cm'][q]=g['cm'][q]
            elif k=='p0': f[k]=(g[k]+f[k])[:3*f['n']]
            elif k=='cm0': f[k]=g.get(k) or s.z()
            elif k=='pa': f[k]=list(f[k]);f[k][r.randrange(f['n']-1)]=r.choice(g[k])
            elif f.get(k) and g.get(k2): f[k]=list(f[k]);f[k][r.randrange(len(f[k]))]=r.choice(g[k2])
        if r.random()<.15: q=[p for p in(s.pair(0,name(s.R.y(o,ix(f['l'])))) for j in range(3) for o in s.R.scan(j,s.R.ch[tip]).values()) if p];f['nf0']=q[-1:]+list(f['nf0'])[len(q[-1:]):]
        return f,1,x[2],dict(d='forge')
    def at_(s,b,i):      # alt 'in': Real reads the partner of a swapped pair
        c=s.R.ch[b].lv[i][0];return Pr((s.sw.get(c,(b,i)),(b,i)))
    def plan(s,j,tip,I,fr,bd):
        r=s.r;n=I['n'];F=s.F;mk=dict(plan=r.random()<.8,chg=s.km(j),rcm=[r.random()<s.po and 'pay' not in ALT for _ in range(n)]);h=len(s.plans);A=dict(I,**{'in':[s.at_(*x) for x in I['in']]});cl=lambda a:a[0]=='sym' and not F.co(('A',)+a[1:])
        if s.c0[j][0]!=s.cf[j][0]:
            if ng(n)<s.cf[j][0] or I['tp'][0] or not I['in']: return
            s.ct['other t']+=1
        if 'tx' in ALT: A['out']=[(a,v,Pr((C(('alt',t)),t)) if cl(a) and not isinstance(t,Pr) else t) for a,v,t in I['out']]
        if 'pay' in ALT: A['out']=[(Pr((a[:2]+(2-a[2],),a)) if cl(a) and a[2] in(0,2) and not F.dk(('A',)+a[1:]) and not any(F.mk['A',a[1],u][k] for u in(0,2) for k in('nk','sa')) else a,v,t) for a,v,t in I['out']]
        if 'who' in ALT: A['bid']=Pr((tuple(1-x for x in I['bid']),I['bid']));A['S']=Pr((I['S'] if I['lent'] else I['S'][::-1],I['S']))
        if 'par' in ALT and I['par']<2: A['par']=Pr((1-I['par'],I['par']))
        if s.do('Plan',h,j,tip,A,fr,bd,(r.sample(range(n),n),r.sample(range(n-1),n-1)),mk):
            s.plans.append((j,I,fr,bd));s.q=[(x,tip,h) for x in(r.choice(([.45,.5,.95],[.45,.95,.5,.95],[.45,.35,.95],[.45,.95,.45,.35])) if F.P[F.H[h]]['open'] else r.choice(([.35],[.35,.95],[.35,.95,.35,.35],[.68,.72],[.68,.65,.68,.72,.72,.76],[.68],[.35,.705,.68,.72,.72],[])))]
    def got(s,o,tip): s.rels.append((o,tip));s.forms.append(o['f'])
    def step(s):
        BD[0]=int(s.r.random()<.6);r=s.r;F=s.F;x=r.random();tip=max(r.sample(s.tips[-8:],min(3,len(s.tips))),key=lambda z:s.R.ch[z].t) if r.random()<.9 else r.choice(s.tips);fx=s.q and s.q.pop(0);x,tip=fx[:2] or(x,tip);tip=s.tips[-1] if fx and x<.49 and r.random()<.4 else tip;t=s.R.ch[tip].t;j=r.randrange(3);u=r.randrange(J);l=r.randrange(max(0,t-LIFE+1),t+1) if r.random()<.3 else t;np=len(s.plans);h=np and(fx[2] if fx else r.randrange(max(0,np-4),np));k=np and F.H[h];b=lambda:r.randrange(2)
        P=np and F.P[k];ra=np and(h,tip,l,floor(P['I']['n'],pb(l),P['R'])+r.choice((0,0,0,0,0,1,1,-1)),b(),b(),r.choice((0,0,1,2,3)),r.random()<.7);ra=s.ra=s.ra[:6]+r.choice((s.ra[6:],s.ra[6:],ra[6:])) if s.ra and s.ra[0]==h and b() else ra;cr=[i for i,(o,_) in F.st[tip]['cr'].items() if F.acc(o[0])==j]
        if np and 'nohost' not in OPT and 0<=ra[2]<=s.R.ch[ra[1]].t and('hostonly' in OPT or b()) and(.30<=x<.49 or .66<=x<.70):
            z=[w.Host(*ra[:3]) for w in s.W];s.ct['host '+('refuses' if z[1] is None else 'tr>0' if z[1] else 'tr 0')+' open'*bool(P['open'])]+=1
            if z[0]!=z[1]: raise Mis('host real %s ideal %s'%tuple(z))
            if z[1] and not P['open'] and not UNS: raise Mis('try moved, closed plan')
            if z[1] is None: return
            ra=s.ra=ra[:6]+(z[1],)+ra[7:]
        if s.R.vf and not UNS: raise Mis('rebuild verdict false')
        if x<.05 and 'luckstr' in OPT:      # Z guesses an unshown string
            if F.mk['A',j,u]['sa'] and('A',j,u) not in F.pay: [s.eq.add(p,q) for i,(p,q) in enumerate(zip(s.R.A[j].str[u],ideal.full(F.quiet(F.whole,('A',j,u))))) if i in(0,1,3,4)]
        elif x<.05: F.mk['A',j,u]['sa'] and s.do('Show',j,u)
        elif x<.08: F.dk(('A',j,u)) and s.do('View',j,u)
        elif x<.10: ro,j,y,A=r.choice([('u',j,u,('A',j,u)),('h',j,u,('H',j,u))]+[('c',np and P['j'],h,('C',k))]*(np>0));F.mk[A]['nk'] and s.do('Pak',j,ro,y)
        elif x<.115: 'file' in ALT or s.do('Key',j,r.randrange(len(s.cf[j][1])))
        elif x<.135: o=s.do('Handle',j,u);o and s.hd.append(o)
        elif x<.17 and np:      # clone: the same intent again, one thing moved
            j,I,fr,bd=s.plans[h];I=dict(I);y=r.choice(('','','date','fr','bd','lm','S','bid','lent','par','str'))
            if y=='date': I['tp']=(I['tp'][0],1-I['tp'][1])
            if y=='str': I['out']=[(lambda p:(('str',)+p if None not in p else a,v,t_))(tuple(s.pair(0,z) if i in(0,1,3,4) else z for i,z in enumerate(s.R.st(a)))) if a[0]=='sym' and not ALT and 'noint' not in OPT else(a,v,t_) for a,v,t_ in I['out']]
            if y in I: I[y]=I[y][1:]+I[y][:1] if y=='S' else(1-I[y][0],)+I[y][1:] if y=='bid' else I[y]^1 if I[y]!=2 else 0
            s.plan(j,tip,I,fr^(y=='fr'),bd^(y=='bd'))
        elif x<.30:
            S=[o for o in s.do('Scan',j,tip) if o[3] or r.random()<.15];fs=[o['f'] for o,_ in s.rels[-6:]]+[f for f in s.forms[-4:] if 'l' in f]
            if b() and 'in' not in ALT: S=[o for o in S if not s.do('Skip',j,tip,o[0],fs)]      # picks skip notes of held or pooled forms
            T_=s.cf[j][0];n=max(r.choice((2,2,3,4,5,7)),2*T_-r.choice((1,1,1,1,2)));S=r.sample(S,min(len(S),r.choice((0,1,1,1,2,2,3)),n));tot=sum(o[2] for o in S)
            if 'in' in ALT and not s.sw:
                q=[(o,i) for i in cr for o in[F.note(j,tip,i)] if o[2]==4 and not F.mk[o[0]]['nk'] and not any(o in p['ins'] for p in F.P.values()) and not any(y[:2]==('Y',o) for y in F.S)]
                if len(q)>1: (_,a),(_,c)=r.sample(q,2);lv=s.R.ch[tip].lv;s.sw={lv[a][0]:(tip,c),lv[c][0]:(tip,a)};s.ct['swapped']+=1
            Ou=[(('sym',r.randrange(3),r.randrange(J)) if r.random()<.6 else('str',)+(s.addr() if 'noint' not in OPT else s.zs[0]),r.choice((0,1,4)),s.tx()) for _ in range(r.choice((0,1,1,min(3,n-1))))]
            while tot>2 and sum(o[1] for o in Ou)>tot-3 and r.random()<.95: i=max(range(len(Ou)),key=lambda i:Ou[i][1]);Ou[i]=(Ou[i][0],0,Ou[i][2])
            w=min(15,max(3,tot-sum(o[1] for o in Ou)));vb=tot-sum(o[1] for o in Ou)-w
            s.plan(j,tip,{'n':n,'in':[(tip,o[0]) for o in S],'out':Ou,'vbal':vb,'exp':r.choice((0,0,9)),'tp':((s.nid_() if b() or b() else r.randint(max(1,s.nid-2),s.nid+1)) if vb<0 else 0,b()),'w':w,'cap':r.choice((2,3,3,3,w,w)),'lm':r.choice((t+2,40)),'S':tuple(r.sample(range(len(s.cf[j][1])),len(s.cf[j][1]))),'bid':(b(),b(),b()),'lent':int(r.random()<s.po),'par':r.choice((0,0,1,2))},b(),b())
        elif x<.43 and np: o=s.do('Release',*ra);o and s.got(o,ra[1])
        elif x<.49 and np and P['open']:
            o=s.do('Job',*ra[:5],*ra[6:])
            if o: f,w=o['f'],o['w'];s.forms.append(f);[y.update(z=z) for y,z in zip(w['seat'][w['t']:],o['s'])];s.ss+=[y['s'] for y in w['in'] if not y['re']];s.specs+=[dict(w,**f,o0=w['ow'][0],out=[dict(ow=a,pa=p,v=v) for a,p,v in zip(w['ow'][1:],f['pa'],w['vo'])],ins=w['in'],d='job')]*2
        elif x<.54 and np and P['open'] and k in F.inL: [s.do('Reply',h,g) for g in range(P['t']) if r.random()<.8]
        elif x<.56 and np and(k in F.inL or 'early' in ideal.VAR): q=[q for q in range(1,P['I']['n']) if F.rm.get(('R',k,q))];q and s.do('TellP',h,r.choice(q))
        elif x<.59 and cr: i=r.choice(cr);F.ro(F.note(j,tip,i)[1]) and s.do('TellC',j,tip,i)
        elif x<.63 and cr: y=s.at_(tip,r.choice(cr));s.do(*r.choice((('List',),('Peek','name'))),j,Pr((y[0][0],tip)),Pr((y[0][1],y[1][1])),t//E+b())
        elif x<.66 and np: y=r.choice(('coin','dum','dum','reb','reb'));h=r.choice([i for i in range(np) if F.H[i] in F.st[tip]['fm'] and s.plans[i][1]['out'] and y=='reb'] or[h]);P=F.P[F.H[h]];lv=len(s.R.ch[tip].lv);s.do('Peek',y,P['j'],*dict(coin=(u,),dum=(h,r.randrange(P['I']['n']),3*b(),t//E+b()),reb=(r.choice([o[0] for o in s.plans[h][1]['out']]+[('sym',j,u)]),tip,r.choice([i for i,z in enumerate(s.R.ch[tip].lv) if z[3] and z[2]['as']==s.R.P[h]['f']['as']] or[lv-1])))[y]) if(lv and not ALT) or y!='reb' and lv else 0
        elif x<.70 and np: s.nh+=1;s.do('RelC',s.nh,*ra) and s.ob.extend(('L',s.nh,g) for g in range(ng(P['I']['n'])))
        elif x<.71 and s.rels: s.nh+=1;o,tp=r.choice(s.rels[-1 if fx else-4:]);s.do('Take',s.nh,o,Pr(w.ch[tp].roots(o['f']['l']) for w in s.W));s.ob.append(('T',s.nh,0))
        elif x<.75 and s.ob:
            s.nh+=1;L=[r.sample(s.ob[-6:],min(len(s.ob),r.choice((1,2,2,3,4)))) for _ in range(r.choice((1,2)))]
            if s.do('Merge',s.nh,L,tip):
                s.ob+=[('N',s.nh,i,()) for i in range(len(L))]+[('N',s.nh,0,(0,))]*b()
                if b():      # the same merge on twin handles, maybe another batch
                    tw=lambda y:r.choice([z for z in s.ob if z[0]!='N' and z[2]==y[2] and s.R.idf(z)==s.R.idf(y)]) if y[0]!='N' else y[:3]+((),);n0=s.nh;s.nh+=1
                    if s.do('Merge',s.nh,[[tw(y) for y in q] for q in L][:1+b()],tip): s.do('Unite',('N',n0,0,(0,)),('N',s.nh,0,()))
                elif r.random()<.4: s.do('Keep',('N',s.nh,0,()),s.z())
        elif x<.78 and s.ob:
            y=r.choice(s.ob[-5:]);o=s.do('Publish',y);[s.got(q,F.hl[a][0][1]) for q,a in zip(o['rel'],sorted({z[:2] for z in F.lives(y)})) if a[0]=='L']
        elif x<.81:      # a fork: same forms, other parts, mints or cut
            path=[]
            while tip and len(path)<r.choice((1,2,3,5)): tip,it,mi=s.blk[tip];path.append((it,mi))
            if r.random()<.25: tip=s.post(tip,[])
            for it,mi in path[::-1]: tip=tip is not None and(s.post(tip,[s.make(s.vary(y[3]),tip,y[0]['l'],y[0]['fee']) if y[3] and 'out' in y[3] and b() else y for y in it if r.random()<.9],mi if r.random()<.8 else s.mints()) or s.post(tip,[])) or None
        elif t<17 and(fx or r.random()<.5):
            it=[]
            for _ in range(r.choice((0,1,1,2,2))):
                y=r.random()
                if y<.45 and s.rels: o=r.choice([o for o,_ in s.rels if o['f']['l']<=t<o['f']['l']+LIFE][-5:] or[s.rels[-1][0]]);it.append((dict(o['f'],fee=o['f']['fee']+(r.random()<.05)),None,o['ap'],None))
                else: it.append(s.make(s.vary(r.choice(s.specs[-2 if fx else-6:])) if y<.75 and s.specs else s.spec(tip),tip,l,b()+1))
            s.post(tip,[s.forge(y,tip) if UNS and b() else y for y in it],s.mints())
def run(sd,steps):
    e=Env(sd)
    try:
        for j in range(3): [e.do('Show',j,u) for u in range(J) if e.F.mk['A',j,u]['sa'] and e.r.random()<.8];o=e.do('Handle',j,0);o and e.hd.append(o)
        e.post(0,[e.make(e.spec(0,[dict(st=e.addr(),v=4,tx=e.tx(),co=e.z()) for _ in range(6)],7),0,0,1) for _ in range(2)],e.mints())
        for _ in range(steps): e.step()
        e.eq.sat();e.ct['height']+=max(c.t for c in e.R.ch.values());return None,e
    except Mis as m:
        if UNS and e.halt(e.tips[1:]): e.ct['late halt']+=1;return None,e
        return str(m),e
a=dict(x.split('=') for x in sys.argv[2:]);S=lambda k:set(a.get(k,'').split(','))-{''}
SETS=dict(drop=ideal.DROP,var=ideal.VAR,mut=real.MUT,pm=PM,uns=UNS,alt=ALT,opt=OPT)
def one(t):
    for k,v in SETS.items(): v.clear();v|=S(k)|(set(t[2].split('+')) if t[1]==k else set())
    try: m,e=run(t[0],int(a.get('steps',220)))
    except Exception as x:
        return t[0],'exception '+type(x).__name__,collections.Counter(),0
    return t[0],m,e.ct+e.F.ct+collections.Counter(tests=e.eq.tests),e.tr[-int(a.get('tail',12)):] if m else 0
if __name__=='__main__':
    import multiprocessing as mp;p=mp.Pool(int(a.get('j',2)));s0=int(a.get('s0',0))
    for it in a.get('each',':').split(','):
        k,v=it.split(':');R=p.map(one,[(s0+i,k,v) for i in range(int(sys.argv[1]))],2);B=[x for x in R if x[1]];print(STAGES,[x for x in sys.argv[2:] if x[:3] in('uns','alt','var','pm=','opt')],it,len(B),'of',len(R),dict(collections.Counter(re.sub(r'[\d#]+','',x[1])[:24] for x in B)),flush=True)
        if a.get('ct'): print(dict(sorted(sum((x[2] for x in R),collections.Counter()).items())))
        for x in B[:int(a.get('show',0))]: print(x[0],x[1][:500],x[3])
