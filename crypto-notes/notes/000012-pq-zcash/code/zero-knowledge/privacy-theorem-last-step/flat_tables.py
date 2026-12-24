# flat_tables.py SCRIPTS LUCK none|STOP..: a second model of the flat design, the last game L against the
# ideal world on common tables of 40-bit words. A stop or rule named as an argument is removed.
import random,sys,itertools,collections
W=40;NE=9;ee=lambda l:max(l-1,0)//3;er=lambda l:range(ee(l),(l+1)//3+1);cu=lambda n,l:tuple(n[f] for f in er(l));dead=lambda n,b,fl:any((f,n[f]) in fl for f in range(b,NE));P3=list(itertools.permutations(range(3)))
class Tab:
    def __init__(s,seed): s.r=random.Random(seed);s.t={};s.log=None
    def c(s,*k,b=W):
        if k not in s.t:s.t[k]=s.r.getrandbits(b)
        return s.t[k]
    def H(s,*k):
        v=s.c('H',*k)
        if s.log is not None and k[0]!='pl':s.log.setdefault(v,set()).add(k)
        return v
    def pl(s,*k):return s.H('pl',s.c('s*',*k))
    def enc(s,ek,v,r,t,co):
        e=ek%2**W;return (co,(r^s.c('p1',e,co),v^s.c('p2',e,co,b=4),t^s.c('p3',e,co,b=4),s.c('tg',e,co,r,v,t,b=1)))
    def dec(s,e,E):
        co,(a,b,c,g)=E;r=a^s.c('p1',e,co);v=b^s.c('p2',e,co,b=4);t=c^s.c('p3',e,co,b=4)
        return (v,r,t) if g==s.c('tg',e,co,r,v,t,b=1) and v<8 else None
    def samp(s,p,j):return (s.c('S0',p,j),(s.c('S1',p,j),s.c('S2',p,j,b=4),s.c('S3',p,j,b=4),s.c('S4',p,j,b=1)))
    def mk(s,u):
        ac=s.c('mA',u[0],b=5)>0;nk=s.c('mn',u,b=4)>0
        return dict(nk=nk,bl=nk and ac and s.c('mb',u,b=3)>0,dk=s.c('md',u,b=1)>0)
    def pair(s,u,M,A):
        ak=s.H('ak',s.c('bl',u),s.c('kd',A)) if M['bl'] else s.pl('ak',u)
        return s.H('pk',ak,s.H('nk',s.c('nk',u)) if M['nk'] else s.c('hn',u)),s.c('ek',u)
    def oname(s,u,r,c):return tuple(s.H('nm',s.H('nf',s.H('k1',s.c('nk',u),c)^s.H('k2',r,c),c,f)) for f in range(NE))
    def dn(s,p,i):return tuple(s.H('nm',s.pl('d',p,i,f)) for f in range(NE))
    def cname(s,c):return tuple(s.H('nm',s.pl('y',c,f)) for f in range(NE))
    def m(s,f):return s.H('tx',f['a'],f['cm'][1],f['cm'][2],f['E'][1],f['E'][2],f['y'],f['id'])
def chain(B,b):
    o=[]
    while b>=0:o.append(b);b=B[b]['par']
    return o[::-1]
def leaves(B,b,l=None):return tuple(B[x]['f']['cm'][j] for x in chain(B,b)[:l] for j in range(3))
def filed(B,b):return {(t//3,n[t//3-ee(B[x]['f']['l'])]) for t,x in enumerate(chain(B,b)) for n in B[x]['f']['nf']}
def root_(B,b,l):return leaves(B,b,l),frozenset(x for x in filed(B,b) if x[0]<ee(l))
def st(f,root):return (f['a'],tuple(f['cm']),f['E'][1],f['E'][2],f['y'],f['id'],f['l'],f['fee'],tuple(f['nf']),root)
def valid(B,par,f):
    t=len(chain(B,par));fl=filed(B,par);e=ee(f['l'])
    if not f['l']<=t<f['l']+2 or t>22:return 0
    for n in f['nf']:
        if len(n)!=len(er(f['l'])) or any((e+d,x) in fl for d,x in enumerate(n)):return 0
        fl.add((t//3,n[t//3-e]))
    return (f['id']==0 or all(B[x]['f']['id']!=f['id'] for x in chain(B,par)))
def dummies(T,p,nf,fl,l):
    for i in range(3):
        t=0
        while nf[i] is None:
            n=tuple(T.H('nm',T.H('dm',T.c('s',p,i,t),f)) for f in er(l))
            if not any(z in fl for z in zip(er(l),n)) and n not in nf:nf[i]=n
            t+=1
class L:
    def __init__(s,T,cut):s.T=T;s.cut=cut;s.B=[];s.P=[];s.ix={};s.named=[];s.shown={};s.rel={};s.sts={};s.t=0;s.log={};s.its=[];s.shw=[]
    def ad(s):return [(A,u) for A in s.named for u in range(3)]
    def pr(s,u):return s.T.pair(u,s.T.mk(u),u[0])
    def cm(s,ow,a,j,v):
        if type(ow)is tuple:x=s.T.pl('cm',ow,a,j,v);s.terms.setdefault(x,set()).add(('cm',ow,a,j,v));return x
        return s.T.H('cm',ow,a,j,v)
    def show(s,u):s.shown.setdefault(u,s.t)
    def trial(s,b):
        T=s.T;f=s.B[b]['f'];o=[]
        for j in(1,2):
            E=f['E'][j];hs=[(p,q) for p,P in enumerate(s.P) for q in(1,2) if P['E'][q]==E and P['to'][q][0]!='z']
            for u in s.ad():
                own=[(p,q) for p,q in hs if s.P[p]['to'][q]==('h',u)]
                if own:
                    p,q=own[0];P=s.P[p]
                    if s.cm(P['ow'][q],f['a'],j,P['v'][q])==f['cm'][j]:o.append((j,u,P['v'][q],P['tx'][q],P['r'][q]))
                elif any(s.P[p]['sm'][q] or s.P[p]['cm'][q]==f['cm'][j] for p,q in hs):pass
                else:
                    d=T.dec(s.pr(u)[1],E)
                    if d:
                        ow=T.H('ow',d[1],s.pr(u)[0]);s.drs.add((d[1],s.B[b]['t']))
                        if T.H('cm',ow,f['a'],j,d[0])==f['cm'][j]:
                            o.append((j,u,d[0],d[2],d[1]));s.dows.add(ow)
                            if s.shown.get(u,1e9)>s.B[b]['t']:s.h.add('blind')
        eta=T.H('en',f['E'][1][1])
        for A in s.named:
            v=(f['y']^T.c('pd',A,f['a'],b=3))-f['fee']
            if v<0:continue
            ps=[P for P in s.P if P['A']==A and P['eta']==eta]
            ow=ps[0]['ow'][0] if ps else('tr',A,eta)
            if s.cm(ow,f['a'],0,v)==f['cm'][0]:o.append((0,(A,0),v,0,ps[0]['r'][0] if ps else None))
        return o
    def nm(s,u,r,c):return s.T.oname(u,r,c) if r is not None and s.T.mk(u)['nk'] else s.T.cname(c)
    def scan(s):
        T=s.T;s.h=set();s.terms={};s.dows=set();s.drs=set();s.cr={b:s.trial(b) for b in range(len(s.B))};nn={}
        for b in s.cr:
            for j,u,v,t,r in s.cr[b]:
                c=s.B[b]['f']['cm'][j]
                for ff,n in enumerate(s.nm(u,r,c)):nn[n]=c;s.terms.setdefault(n,set()).add(('y',c,ff))
        for p,P in enumerate(s.P):
            for q in(1,2):s.cm(P['ow'][q],P['a'],q,P['v'][q])
            for fee in P['fees']:s.cm(P['ow'][0],P['a'],0,P['w']-fee)
            if not P['op']:
                s.terms.setdefault(P['a'],set()).add(('B',p))
                for i in range(3):
                    if P['in'][i] is None:[s.terms.setdefault(n,set()).add(('d',p,i,ff)) for ff,n in enumerate(T.dn(p,i))]
        if any(len(x)>1 for x in s.terms.values()) or any(x in s.terms and y not in s.terms[x] for x,y in s.shw):s.h.add('tie')
        for b,Bk in enumerate(s.B):
            f=Bk['f'];m=T.m(f);ch=chain(s.B,b);lv=leaves(s.B,b)
            P=next((P for P in s.P if P['m']==m),None)
            if not Bk['a']:
                ex={z for x in P['in'] if x for z in x[3]} if P and P['op'] else set()
                if any(x in s.terms and x not in ex for n in f['nf'] for x in n):s.h.add('names')
                if f['a'] in s.terms:s.h.add('a')
                if any(x in s.terms for x in f['cm']):s.h.add('cm')
                if P and P['op'] and (f['fee']>P['cap'] or f['cm'][0]!=s.cm(P['ow'][0],P['a'],0,P['w']-f['fee']) or any((x and f['nf'][i]!=cu(x[3],f['l'])) or (not x and any(('y',nn.get(n),ee(f['l'])+d) in s.terms.get(n,()) for d,n in enumerate(f['nf'][i]))) for i,x in enumerate(P['in'])) or any(x and x[2] not in lv for x in P['in'])):s.h.add('departs')
            sp=[c for x in ch for c in {nn[z] for n in s.B[x]['f']['nf'] for z in n if z in nn}]
            if len(set(sp))<len(sp) or len(set(lv))<len(lv) or (P and sum(T.m(s.B[x]['f'])==m for x in ch)>1):s.h.add('repeat')
            if any(Q['E'][q][1]==f['E'][j][1] and Q['told']>Bk['t'] for Q in s.P for q in(1,2) for j in(1,2)):s.h.add('early')
        ds=[P['E'][q][1] for P in s.P for q in(1,2)]
        if len(set(ds))<len(ds):s.h.add('early')
        op=[(P['ow'][q],P['r'][q]) for P in s.P for q in range(3) if type(P['ow'][q])is not tuple]
        if any(r is None and (o in s.dows or [x for x,_ in op].count(o)>1) for o,r in op):s.h.add('owner')
        for pk,t,nmd in s.its:
            for u in s.ad():
                if s.pr(u)[0]==pk and s.shown.get(u,1e9)>t:s.h.add('blindpk' if u[0] in nmd else 'unnamed')
        nks=[T.c('nk',u) for u in s.ad() if T.mk(u)['nk']]
        hn=[T.H('nk',T.c('nk',u)) if T.mk(u)['nk'] else T.c('hn',u) for u in s.ad()]
        if len(set(nks))<len(nks) or len(set(hn))<len(hn):s.h.add('RepNk')
        if any(len(x)>1 for x in s.log.values()):s.h.add('clash')
        return s.h-s.cut
    def note(s,tip,pos,A=None):
        b=chain(s.B,tip)[pos//3];x=[c for c in s.cr[b] if c[0]==pos%3 and (A is None or c[1][0]==A)]
        if not x:return None
        j,u,v,t,r=x[0];c=s.B[b]['f']['cm'][j];return u,r,c,s.nm(u,r,c),v,t
    def name(s,A):
        if A not in s.named:s.named.append(A)
    def Plan(s,A,tip,ins,outs,w,cap,id,fr,op,mr):
        T=s.T;ns=[s.note(tip,i,A) for i in ins]
        if any(n is None or dead(n[3],i//9,filed(s.B,tip)) for n,i in zip(ns,ins)) or (not ins and not id) or (ins and sum(n[4] for n in ns)<w):return None
        to=[]
        for x,v,t in outs:
            if x[0]=='z':
                s.its.append((x[1],s.t,tuple(s.named)));x=next((('h',u) for u in s.ad() if s.pr(u)==x[1:]),x)
            to.append((x,v,t))
        k=(A,tuple(n[2] for n in ns),tuple((s.pr(x[1]) if x[0]=='h' else x[1:],v,t) for x,v,t in to),w,cap,id,fr)
        if k in s.ix:return s.ix[k]
        if op and any(n[1] is None or not T.mk(n[0])['bl'] for n in ns):return None
        p=len(s.P);s.ix[k]=p;to=to+[(('f',),0,0)]*(2-len(to));mr=list(mr)
        if T.c('oo',p,b=1):to=to[::-1];mr=[mr[0],mr[2],mr[1]]
        ns=ns+[None]*(3-len(ns));ns=[ns[i] for i in P3[T.c('oi',p)%6]]
        P=dict(A=A,op=op,w=w,cap=cap,id=id,to=[('h',(A,0))],v=[0],tx=[0],r=[0],ow=[0],E=[0],sm=[0],told=1e9,fees=set());P['in']=ns
        for j,(x,v,t) in enumerate(to,1):
            real=x[0]=='z' or(x[0]=='h' and T.mk(x[1])['dk']);o=x[0]!='f' and(real or mr[j]);r=T.c('rcm',p,j) if o else None
            pk,ek=(0,0) if x[0]=='f' else s.pr(x[1]) if x[0]=='h' else x[1:]
            P['to']+=[x];P['v']+=[v];P['tx']+=[t];P['r']+=[r];P['sm']+=[not real]
            P['E']+=[T.enc(ek,v,r,t,T.c('co',p,j)) if real else T.samp(p,j)]
            P['ow']+=[T.H('ow',r,pk) if o else T.pl('ow',p,j) if op else('ow',p,j)]
        P['eta']=T.H('en',P['E'][1][1]);P['r'][0]=T.c('ch',A,P['eta']) if mr[0] else None
        P['ow'][0]=T.H('ow',P['r'][0],s.pr((A,0))[0]) if mr[0] else T.pl('ow',p,0) if op else('ow',p,0)
        P['a']=T.H('nm',T.H('B',T.c('th',p),P['ow'][0],w,cap,id,tuple(n and n[2] for n in ns)) if op else T.pl('B',p))
        P['cm']=[0]+[s.cm(P['ow'][j],P['a'],j,P['v'][j]) for j in(1,2)];P['y']=w^T.c('pd',A,P['a'],b=3);P['m']=T.m(P);s.P.append(P);return p
    def Rel(s,p,tip,l,fee,fr,job):
        T=s.T;P=s.P[p];lv=leaves(s.B,tip);fl=filed(s.B,tip)
        if fee>P['cap'] or (job and not P['op']) or any(T.m(s.B[x]['f'])==P['m'] for x in chain(s.B,tip)):return None
        for n in P['in']:
            if n and (n[2] not in lv[:3*l] or dead(n[3],lv.index(n[2])//9,fl) or not s.note(tip,lv.index(n[2]),P['A'])):return None
        P['told']=min(P['told'],s.t);P['fees'].add(fee)
        for j in range(3):
            if P['to'][j][0]=='h' and (P['r'][j] is not None or (j==0 and P['op'])):s.show(P['to'][j][1])
        for n in P['in']:
            if n and n[1] is not None and T.mk(n[0])['nk']:s.show(n[0])
        nf=[cu(n[3],l) if n else None if P['op'] else cu(T.dn(p,i),l) for i,n in enumerate(P['in'])];dummies(T,p,nf,fl,l)
        f=dict(a=P['a'],cm=[s.cm(P['ow'][0],P['a'],0,P['w']-fee)]+P['cm'][1:],E=P['E'],y=P['y'],id=P['id'],l=l,fee=fee,nf=nf)
        s.shw+=[(f['a'],('B',p))]+[(f['cm'][j],('cm',P['ow'][j],P['a'],j,P['v'][j] if j else P['w']-fee)) for j in range(3)]+[(z,('y',n[2],ff) if n else('d',p,i,ff)) for i,n in enumerate(P['in']) for ff,z in zip(er(l),nf[i])]
        if job:return f,P['ow'],P['v'],P['w'],T.c('kd',P['A']) if any(P['in']) else T.c('tw',p)
        x=st(f,root_(s.B,tip,l));s.sts[x]=p;rid=s.rel.setdefault((p,x,fr),len(s.rel))
        if T.c('cap',rid,b=3)==0:return 'nononce'
        ex=[n and n[1] is not None and T.mk(n[0])['bl'] for n in P['in']];k=T.c('k',rid)
        wr=[k^T.H('w',n[1],T.c('nk',n[0]),T.c('bl',n[0]),n[2],T.c('nu',rid),i) if ex[i] else T.c('wr',rid,i) for i,n in enumerate(P['in'])]
        return f,wr,T.c('sig',T.c('kd',P['A']) if any(P['in']) else T.c('tw',p),P['m'])^T.H('st',k) if any(ex) or P['op'] else T.c('ct',rid)
    def Post(s,par,f):
        if not valid(s.B,par,f):return 0
        s.B.append(dict(par=par,f=f,t=s.t,a=st(f,root_(s.B,par,f['l'])) in s.sts));return 1
    def Scan(s,A,tip):
        fl=filed(s.B,tip);return sorted((3*i+j,u,v,t,not dead(s.nm(u,r,s.B[b]['f']['cm'][j]),i//3,fl)) for i,b in enumerate(chain(s.B,tip)) for j,u,v,t,r in s.cr[b] if u[0]==A)
    def Show(s,u,k):
        if k!='pk' and not s.T.mk(u)[k]:return None
        s.show(u);return s.pr(u) if k!='nk' else s.T.c('nk',u)
    def Tell(s,tip,pos,ls):
        n=s.note(tip,pos)
        if not n or (n[1] is None and not ls):return None
        if not ls or (n[1] is not None and s.T.mk(n[0])['nk']):s.show(n[0])
        if ls:s.shw.append((n[3][ls-1],('y',n[2],ls-1)))
        return n[3][ls-1] if ls else (s.pr(n[0])[0],n[4],n[1])

class End(Exception):pass
class Sim:
    def __init__(s,T,co,cut):s.T=T;s.co=co;s.cut=cut;s.U={};s.P={};s.sts={};s.rel={};s.B=[]
    def adr(s,x):
        if x[0]=='z':return x[1:]
        _,u,M,A=x
        if u not in s.U:s.U[u]=(s.T.pair(u,M,A),M,A);s.co.strs[s.U[u][0]]=u
        return s.U[u][0]
    def val(s,n):
        x,r,v,a,j=n;r=r[1] if r[0]=='s' else s.P[r[1]]['r'][r[2]];a=a[1] if a[0]=='s' else s.P[a[1]]['a'];pk=s.adr(x)[0]
        return r,pk,s.T.H('cm',s.T.H('ow',r,pk),a,j,v)
    def rel_(s,k):
        T=s.T;p=k['p'];op=k.get('op');ins=[(n,)+s.val(n) if n else None for _,n in k['sl']]
        if p not in s.P:
            P=s.P[p]=dict(op=op,r=[None]*3,ow=[None]*3,E=[0]*3,v=[None]*3,z=[0]*3,own=[None]*3,sm=[1]*3,cm=[0]*3,u0=None,id=k['id'])
            for j in(1,2,0):
                o=k['out'][j]
                if j==0:P['eta']=T.H('en',P['E'][1][1])
                if o:
                    pk,ek=s.adr(o[0]);P['r'][j]=T.c('rcm',p,j) if j else s.co.r0(p,P['eta']);P['ow'][j]=T.H('ow',P['r'][j],pk);P['v'][j]=o[1];P['z'][j]=o[0][0]=='z';P['own'][j]=o[0][1]
                    if j==0:P['u0']=o[0][1]
                elif op:P['ow'][j]=T.pl('ow',p,j);P['v'][j]=op['v'][j]
                if j:P['sm'][j]=not(o and o[2] is not None);P['E'][j]=T.samp(p,j) if P['sm'][j] else T.enc(ek,o[1],P['r'][j],o[2],T.c('co',p,j))
            if op:s.adr(op['u0']);P['u0']=op['u0'][1]
            P['a']=T.H('nm',T.H('B',T.c('th',p),P['ow'][0],op['w'],op['cap'],k['id'],tuple(n and n[3] for n in ins)) if op else T.pl('B',p))
            for j in(1,2):P['cm'][j]=T.H('cm',P['ow'][j],P['a'],j,P['v'][j]) if P['ow'][j] is not None else s.co.cm(p,j,P['a'],0)
            P['y']=op['w']^s.co.pad(P['u0'],P['a']) if op else s.co.y(p,P['a']);P['m']=T.m(P)
        P=s.P[p];nf=[cu(T.oname(n[0][0][1],n[1],n[3]),k['l']) if n else None if op else cu(s.co.nm(y),k['l']) for (y,_),n in zip(k['sl'],ins)]
        if op:dummies(T,p,nf,filed(s.B,op['tip']),k['l'])
        c0=s.co.cm(p,0,P['a'],k['fee']) if P['ow'][0] is None else T.H('cm',P['ow'][0],P['a'],0,op['w']-k['fee'] if op else k['out'][0][1])
        f=dict(a=P['a'],cm=[c0]+P['cm'][1:],E=P['E'],y=P['y'],id=k['id'],l=k['l'],fee=k['fee'],nf=nf)
        ex=[n and n[0][0][2]['bl'] for n in ins];key=T.c('kd',[n[0][0][3] for n,e in zip(ins,ex) if e][0]) if any(ex) else T.c('tw',p)
        if k['job']:return f,P['ow'],[0]+op['v'][1:],op['w'],key
        x=st(f,k['root']);s.sts[x]=p;rid=s.rel.setdefault((k['rs'],x if op else 0),len(s.rel))
        if T.c('cap',rid,b=3)==0:return 'nononce'
        kk=T.c('k',rid);wr=[kk^T.H('w',n[1],T.c('nk',n[0][0][1]),T.c('bl',n[0][0][1]),n[3],T.c('nu',rid),i) if ex[i] else T.c('wr',rid,i) for i,n in enumerate(ins)]
        return f,wr,T.c('sig',key,P['m'])^T.H('st',kk) if any(ex) or op else T.c('ct',rid)
    def post(s,par,f):
        T=s.T
        if not valid(s.B,par,f):return None
        p=s.sts.get(st(f,root_(s.B,par,f['l'])));s.B.append(dict(par=par,f=f));g='a' if 'match' in s.cut else 'm'
        if p is None:p=next((q for q,P in s.P.items() if P['op'] and P[g]==dict(a=f['a'],m=T.m(f))[g] and f['fee']<=P['op']['cap']),None)
        an=next((('p',q) for q,P in s.P.items() if P['a']==f['a']),('s',f['a']));rp=[]
        for j in(1,2):
            if p is not None and (not s.P[p]['z'][j] or 'DecZ' in s.cut):continue
            hs=[(q,i) for q,P in s.P.items() for i in(1,2) if P['E'][i]==f['E'][j] and not P['z'][i]]
            for q,i in hs:
                P=s.P[q]
                if P['ow'][i] is not None and 'Copy' not in s.cut and T.H('cm',P['ow'][i],f['a'],j,P['v'][i])==f['cm'][j]:rp.append((j,('ow',q,i),P['v'][i],'c',an))
            if any(s.P[q]['sm'][i] or s.P[q]['cm'][i]==f['cm'][j] for q,i in hs):continue
            for u,((pk,ek),M,A) in s.U.items():
                d=None if any(s.P[q]['own'][i]==u for q,i in hs) else T.dec(ek,f['E'][j])
                if d and T.H('cm',T.H('ow',d[1],pk),f['a'],j,d[0])==f['cm'][j]:rp.append((j,('u',u,next((('p',q,i) for q,P in s.P.items() for i in range(3) if P['r'][i]==d[1]),('s',d[1]))),d[0],d[2],an))
        if p is None and 'Change' not in s.cut:
            for q,P in s.P.items():
                if P['eta']==T.H('en',f['E'][1][1]) and P['ow'][0] is not None:
                    v=(f['y']^s.co.pad(P['u0'],f['a']))-f['fee']
                    if v>=0 and T.H('cm',P['ow'][0],f['a'],0,v)==f['cm'][0]:rp.append((0,('ow',q,0),v,0,an))
        return p,rp
class F:
    def __init__(s,T,cut):s.T=T;s.cut=cut;s.S=Sim(T,s,cut);s.strs={};s.B=[];s.P=[];s.ix={};s.tup={};s.cmof={};s.use={};s.n=collections.Counter()
    def pairc(s,k,who,b):return s.T.c(*k,b=b) if s.use.setdefault(k,who)==who else s.T.c('new',k,who,b=b)
    def r0(s,p,eta):return s.pairc(('ch',s.P[p]['A'],eta),p,W)
    def cm(s,p,j,a,fee):return s.T.pl('cm',('ow',p,j),a,j,s.P[p]['to'][j][1] if j else s.P[p]['w']-fee)
    def pad(s,u,a):return s.pairc(('pd',u[0],a),'sim',3)
    def y(s,p,a):return s.P[p]['w']^s.pairc(('pd',s.P[p]['A'],a),p,3)
    def nm(s,y):return s.T.cname(s.cmof[y[1]] if s.use.setdefault(('y',s.cmof[y[1]]),y)==y else y) if y[0]=='o' else s.T.dn(*y[1:])
    def ro(s,o):return o[1][0]=='s' or s.P[o[1][1]]['ro'][o[1][2]]
    def ad(s,x):M=s.T.mk(x[1]) if x[0]=='h' else 0;return ('h',x[1],M,x[1][0] if M['bl'] else None) if M else x
    def lk(s,o):return (s.ad(('h',o[0])),)+o[1:]
    def note(s,tip,pos,A=None):
        x=[c for c in s.B[chain(s.B,tip)[pos//3]]['cr'] if c[0]==pos%3 and (A is None or c[1][0][0]==A)];return x[0][1] if x else None
    def sp(s,tip):return {o for b in chain(s.B,tip) for o in s.B[b]['sp']}
    def Plan(s,A,tip,ins,outs,w,cap,id,fr,op,mr):
        T=s.T;ns=[s.note(tip,i,A) for i in ins]
        if any(n is None or n in s.sp(tip) for n in ns) or (not ins and not id) or (ins and sum(n[2] for n in ns)<w):return None
        to=[(('h',s.strs[x[1:]]) if x[0]=='z' and x[1:] in s.strs else x,v,t) for x,v,t in outs];k=(A,tuple(ns),tuple(to),w,cap,id,fr)
        if k in s.ix:return s.ix[k]
        if op and any(not s.ro(n) or not T.mk(n[0])['bl'] for n in ns):return None
        p=len(s.P);s.ix[k]=p;to=to+[(('f',),0,0)]*(2-len(to));mr=list(mr)
        if T.c('oo',p,b=1):to=to[::-1];mr=[mr[0],mr[2],mr[1]]
        ns=ns+[None]*(3-len(ns));to=[(('h',(A,0)),0,0)]+to
        s.P.append(dict(A=A,op=op,w=w,cap=cap,id=id,to=to,ins=[ns[i] for i in P3[T.c('oi',p)%6]],ro=[mr[0]]+[x[0]=='z' or (x[0]=='h' and (T.mk(x[1])['dk'] or mr[j])) for j,(x,v,t) in list(enumerate(to))[1:]]));return p
    def Rel(s,p,tip,l,fee,fr,job):
        P=s.P[p];ch=chain(s.B,tip)
        if fee>P['cap'] or (job and not P['op']) or any(s.B[b]['p']==p for b in ch):return None
        if any(n and (n in s.sp(tip) or n not in [c[1] for b in ch[:l] for c in s.B[b]['cr']]) for n in P['ins']):return None
        root=root_(s.B,tip,l);k=dict(p=p,id=P['id'],l=l,root=root,fee=fee,job=job,rs=(p,l,root,fee,fr))
        k['sl']=[(('o',n),s.lk(n) if s.ro(n) and s.T.mk(n[0])['nk'] else None) if n else(('d',p,i),None) for i,n in enumerate(P['ins'])]
        k['out']=[(s.ad(x),v if j else P['w']-fee,t if x[0]=='z' or s.T.mk(x[1])['dk'] else None) if P['ro'][j] else None for j,(x,v,t) in enumerate(P['to'])]
        if P['op']:k['op']=dict(tip=tip,u0=s.ad(P['to'][0][0]),w=P['w'],cap=P['cap'],v=[x[1] for x in P['to']])
        return s.S.rel_(k)
    def Post(s,par,f):
        r=s.S.post(par,f)
        if r is None:return 0
        p,rp=r;cr=[];sp=[]
        if p is not None:
            P=s.P[p];sp=[n for n in P['ins'] if n]
            if set(sp)&s.sp(par) or any(s.B[b]['p']==p for b in chain(s.B,par)):raise End
            cr=[(j,(x[1],('p',p,j),v if j else P['w']-f['fee'],('p',p),j),t) for j,(x,v,t) in enumerate(P['to']) if x[0]=='h']
        for j,w,v,t,an in rp:
            if w[0]=='u':cr.append((j,(w[1],w[2],v,an,j),t));s.n['dec']+=1
            elif s.P[w[1]]['to'][w[2]][0][0]=='h':x=s.P[w[1]]['to'][w[2]];cr.append((j,(x[0][1],('p',)+w[1:],v,an,j),x[2] if t=='c' else t));s.n['copy' if j else 'chg']+=1
        if 'keep' not in s.cut:cr=[(j,s.tup.setdefault(f['cm'][j],o),t) for j,o,t in cr]
        for j,o,t in cr:s.cmof[o]=f['cm'][j]
        s.B.append(dict(par=par,f=f,p=p,cr=cr,sp=sp));return 1
    def Scan(s,A,tip):return sorted((3*i+j,o[0],o[2],t,o not in s.sp(tip)) for i,b in enumerate(chain(s.B,tip)) for j,o,t in s.B[b]['cr'] if o[0][0]==A)
    def Show(s,u,k):
        if k!='pk' and not s.T.mk(u)[k]:return None
        x=s.S.adr(s.ad(('h',u)));return x if k!='nk' else s.T.c('nk',u)
    def Tell(s,tip,pos,ls):
        o=s.note(tip,pos)
        if not o or (not s.ro(o) and not ls):return None
        if ls and not(s.ro(o) and s.T.mk(o[0])['nk']):return s.nm(('o',o))[ls-1]
        r,pk,c=s.S.val(s.lk(o));return s.T.oname(o[0],r,c)[ls-1] if ls else(pk,o[2],r)
def run(seed,cut,luck,N=55):
    T=Tab(seed);R=random.Random(seed*7+1);l=L(T,cut);f=F(T,cut);fs=[];rb=lambda:R.getrandbits(W);lk=lambda:R.random()<luck;old=[];last=None;T.log=l.log;l.scan()
    if R.random()<3*luck:
        for k in('nk','bl','mn','mb'):T.t[(k,(0,2))]=T.c(k,(0,1),b=W if k in('nk','bl') else 2)
    AU=[(A,u) for A in range(3) for u in range(3)]
    def adr():
        c=AU if lk() else list(l.shown);return T.pair(*(lambda u:(u,T.mk(u),u[0]))(R.choice(c))) if c else(rb(),rb())
    def pl():
        c=[P for P in l.P if P['told']<1e9 or lk()];return R.choice(c) if c else None
    def fit(ow,a,j,v):return (T.pl('cm',ow,a,j,v) if lk() else rb()) if type(ow)is tuple else T.H('cm',ow,a,j,v)
    for mv in range(N):
        T.log=None;l.t=mv;tip=R.randrange(-1,len(l.B)) if R.random()<.15 else len(l.B)-1;A=R.randrange(2 if mv<15 else 3);x=R.random();nm=[];fol=R.random()<.75 and last
        if fol:tip=fol[1];x=.3 if fol[0]=='Plan' else .5
        h=len(chain(l.B,tip));rich=[B for B in l.named if any(c[4] and c[2]>1 for c in l.Scan(B,tip))]
        if rich and R.random()<.7:A=R.choice(rich)
        if x<.22:
            if old and R.random()<.25:a=list(R.choice(old));a[3]=[(('z',)+l.pr(o[1]) if o[0]=='h' and o[1] in l.shown else o,v,t) for o,v,t in a[3]];nm=[a[0]]
            else:
                mine=[c[0] for c in l.Scan(A,tip) if c[4] or lk()] if A in l.named else [];ins=R.sample(mine,min(len(mine),R.choice([1,1,2])));o=[];nm=[A]
                for _ in range(R.randrange(3)):
                    y=R.random();pk,ek=adr();u=R.choice(AU[:6 if mv<15 else 9])
                    if y<.45:nm.append(u[0])
                    o.append((('h',u) if y<.45 else('z',pk,ek) if y<.65 else('z',pk,ek+2**W) if y<.8 else('z',pk,adr()[1]) if y<.9 else('z',rb(),ek),R.randrange(4),R.randrange(16)))
                w=R.randrange(1,3 if ins else 8);a=[A,tip,ins,o,w,R.randrange(1,w+1),R.randrange(0 if ins else 1,6),R.randrange(2),R.random()<.6,[R.random()<.75 for _ in range(3)]];old.append(a)
                if lk() and l.drs:T.t.setdefault(('rcm',len(l.P),R.choice((1,2))),R.choice(sorted(l.drs))[0])
            mvn='Plan'
        elif x<.42 and l.P:mvn='Rel';a=[fol[2] if fol else R.randrange(len(l.P)),tip,R.choice([h,h,max(h-1,0)]),R.randrange(1,3),R.randrange(2),R.random()<.3]
        elif x<.75:
            mvn='Post';y=R.random();P=pl()
            if fs and y<(.55 if fol else .12):g=fs[-1] if fol else R.choice(fs[-3:])
            else:
                g=fs[-1] if fol else R.choice(fs) if fs and y<.5 else None;Q=next((Q for Q in l.P if g and Q['a']==g['a']),None)
                if Q and not Q['op'] and not lk():g=None
                if g:g=dict(g,cm=list(g['cm']),E=list(g['E']),nf=list(g['nf']),l=h)
                else:U=[Z for Z in l.P if Z['op'] and Z['told']==1e9];g=dict(a=R.choice(U)['a'] if U and R.random()<8*luck else P['a'] if P and lk() else rb(),cm=[rb(),rb(),rb()],E=[0,(rb(),(rb(),0,0,0)),(rb(),(rb(),0,0,0))],y=R.randrange(8),id=R.randrange(6),l=h,fee=1,nf=[rb(),rb(),rb()]);Q=None
                if Q and R.random()<.5:
                    g['fee']=R.randrange(1,Q['cap']+1+lk());g['cm'][0]=fit(Q['ow'][0],g['a'],0,Q['w']-g['fee']);g['nf']=[tuple(rb() if lk() else z for z in cu(Q['in'][i][3],g['l'])) if Q['in'][i] else tuple(R.choice([w for w in Q['in'] if w])[3][R.randrange(NE)] if any(Q['in']) and lk() else rb() for _ in er(g['l'])) for i in range(3)]
                else:
                    g['nf']=[n if R.random()<.1 and type(n)is tuple and len(n)==len(er(g['l'])) and not(Q and any(Q['in'])) else tuple(R.choice(sorted(l.terms)) if R.random()<luck/2 and l.terms else rb() for _ in er(g['l'])) for n in g['nf']];g['id']=R.choice([g['id'],R.randrange(6)])
                    for j in(1,2):
                        y=R.random();P=pl();pk,ek=adr();q=R.choice((1,2))
                        if any(Z['op'] and Z['r'][i] is None and Z['to'][i][0]=='h' and Z['E'][i]==g['E'][j] for Z in l.P for i in(1,2)) and R.random()<10*luck:y=.7
                        v=R.randrange(8);keep=R.random()<.2;c=g['cm'][j]
                        if y<.35 and P:g['E'][j]=P['E'][q];c=fit(P['ow'][q],g['a'],j,P['v'][q])
                        elif y<.5 and P:
                            g['E'][j]=P['E'][q] if R.random()<.5 else(rb(),P['E'][q][1]);d=T.dec(ek,g['E'][j])
                            if d:c=T.H('cm',T.H('ow',d[1],pk),g['a'],j,d[0])
                        elif y<.8:
                            r=P['r'][q] if P and P['r'][q] and R.random()<.3 else rb()
                            z=[(Z['ow'][i],Z['v'][i]) for Z in l.P for i in(1,2) if Z['op'] and Z['r'][i] is None and T.H('cm',Z['ow'][i],g['a'],j,Z['v'][i])==c]
                            if z and R.random()<20*luck:r=rb();v=z[0][1];T.t[('H','ow',r,pk)]=z[0][0]
                            g['E'][j]=T.enc(ek,v,r,R.randrange(16),rb());c=T.H('cm',T.H('ow',r,pk),g['a'],j,v)
                        if not keep:g['cm'][j]=c
                    P=next((P for P in l.P if P['E'][1][1]==g['E'][1][1]),None)
                    if P and R.random()<.7:g['y']=R.randrange(8);g['cm'][0]=fit(P['ow'][0],g['a'],0,max(0,(g['y']^T.c('pd',P['A'],g['a'],b=3))-g['fee']))
                    elif lk() and l.named:B=R.choice(l.named);g['cm'][0]=T.pl('cm',('tr',B,T.H('en',g['E'][1][1])),g['a'],0,max(0,(g['y']^T.c('pd',B,g['a'],b=3))-g['fee']))
                fs.append(g)
            ok=[b for b in range(-1,len(l.B)) if not set(g['cm'])&set(leaves(l.B,b)) and g['l']<=len(chain(l.B,b))<g['l']+2]
            if tip not in ok and R.random()<.93:
                last=None
                if not ok:continue
                tip=R.choice(ok[-4:])
            a=[tip,g]
        elif x<.85:mvn='Scan';a=[A,tip];nm=[A]
        elif x<.92 or h==0:mvn='Show';a=[(A,R.randrange(3)),R.choice(['pk','dk','nk'])];nm=[A]
        else:mvn='Tell';a=[tip,R.randrange(3*h),R.choice([0,0,1,2,3,h//3+1])]
        T.log=l.log
        for B in nm:l.name(B)
        hs=l.scan()
        if not hs:o1=getattr(l,mvn)(*a);hs=l.scan()
        if hs:return mv,'halt',hs,f.n
        T.log=None
        try:o2=getattr(f,mvn)(*a)
        except End:return mv,'fault',{'F ends'},f.n
        except (KeyError,IndexError,TypeError) as e:return mv,'fault',{'Sim lacks '+mvn+repr(e)},f.n
        f.n['moves']+=1
        if o1!=o2:return mv,'fault',{mvn},f.n
        if any(l.Scan(B,b)!=f.Scan(B,b) for B in l.named for b in range(len(l.B))):return mv,'fault',{'scan after '+mvn},f.n
        tu={}
        for b in l.cr:
            for j,u,v,t,r in l.cr[b]:
                o=[c[1] for c in f.B[b]['cr'] if c[0]==j and c[1][0]==u][0];tu.setdefault(l.B[b]['f']['cm'][j],set()).add(o)
                if bool(f.ro(o))!=(r is not None) or (r is not None and r!=(o[1][1] if o[1][0]=='s' else f.S.P[o[1][1]]['r'][o[1][2]])):return mv,'fault',{'mark'},f.n
        if any(len(z)>1 for z in tu.values()):return mv,'fault',{'two tuples'},f.n
        if mvn=='Post' and o1:
            Q=next((Q for Q in l.P if Q['a']==a[1]['a'] and Q['m']!=T.m(a[1])),None)
            if f.B[-1]['p'] is not None:f.n[('a' if l.B[-1]['a'] else 'b')+('+in' if f.B[-1]['sp'] else '-dep')]+=1
            if Q:f.n['twin+in' if any(Q['in']) else 'twin-dep']+=1
        if mvn=='Rel' and type(o1)is tuple:fs.append(o1[0])
        last=(mvn,a[1],o1) if (mvn=='Plan' and o1 is not None) or (mvn=='Rel' and type(o1)is tuple) else None
        if mvn=='Post' and o1 and len(a[1]['nf'][0])>1:f.n['p=1']+=1
        if o1=='nononce':f.n['nononce']+=1
    return N,'end',set(),f.n
if __name__=='__main__':
    n=int(sys.argv[1]);luck=float(sys.argv[2])
    for cut in sys.argv[3:]:
        if not set(cut.split('+'))<=set('none RepNk a blind blindpk unnamed clash cm departs early names owner repeat tie keep match DecZ Copy Change'.split()):sys.exit('unknown stop '+cut)
        c=collections.Counter();h=collections.Counter();ex=[]
        for s in range(50000,50000+n):
            mv,k,w,fn=run(s,set(cut.split('+'))-{'none'},luck);c[k]+=1;c['steps']+=mv;c.update(fn)
            for x in w:h[k+':'+x]+=1
            if k=='fault' and len(ex)<3:ex.append((s,mv))
        print(cut,dict(c),dict(h) if cut=='none' or n<=300 else {k:v for k,v in h.items() if k[0]=='f'},ex,flush=True)
