# The ideal world: the simulator Sim (reads the leak L, blocks, and the coin table at told symbols) and the functionality F (class Ideal).
# DROP names leak items to cut; VAR names variants of F and tests of F to leave out.
from public import *
import collections
DROP=set();VAR=set()
pl=lambda *k:H('pl',xi('pl',*k))
def acct(r): y,t,ms=r;Y=[vkof(xi('z',m)) for m in ms];uws=[O() for m in ms];rt,sb=tree(map(kdl,Y,uws));return dict(Y=Y,uw=uws,rt=rt,sib=sb,t=t,ms=ms,hv=xi('hv',y),kd=po(rt,xi('hv',y),t))
def own(d):
    if 'pk' in d: return d
    y=d['o'];a=dict(nk=xi('nk',y),ak=pl('ak',y))
    if 'acct' in d: a.update(bl=xi('bl',y),U=acct(d['acct']));a['ak']=ak(a['bl'],a['U']['kd'])
    return dict(a,pk=pk(a['ak'],a['nk']))
full=lambda d:d.get('str') or(own(d)['pk'],pubk(xi('dk',d['k'])),0,xi('lb',d['lb']),xi('sa',d['sa']),d['par'])
class Sim:
    def __init__(s,box): s.box=box;s.pay={};s.R={};s.Ri={};s.P={};s.ai={};s.stm={};s.m={};s.drawn=set();s.fd={}
    def opn(s,o):
        A=own(o['ad']);r=o['rcm'][1] if o['rcm'][0]=='S' else s.R.get(o['rcm'][1]) or xi('rcm',o['rcm'][1]);a=o['a'][1] if o['a'][0]=='S' else s.P[o['a'][1]]['al'][o['a'][2]] if o['a'][1] in s.P else O();c=cm(ow(r,A['pk']),a,o['j'],o['v'])
        return dict(A,rcm=r,a=a,j=o['j'],v=o['v'],c=c,re=1,ow=ow(r,A['pk']))
    def nf(s,L,f): o='note' in L and s.opn(L['note']);return ynf(kx(o['nk'],o['rcm'],o['c']),o['c'],f) if o else ydm(xi('s',L['s']),f) if 's' in L else pl('y',L['y'][f])
    def plan(s,L):
        y=L['plan']
        if y in s.P: return s.P[y]
        n=L['n'];R=L['R'];op=L.get('open');c=ng(n);d=L['out'][0];Ow=[s.opn(d['note'])['ow'] if 'note' in d else pl('ow',y,0) if op else None];z=[xi('z',y,g) if g<R or not op else None for g in range(c)];w=None
        if op:
            ins=[s.opn(d['note']) if 'note' in d else None for d in L['slots']];U=[o for o in ins if o][0]['U'];t=U['t'];z[:t]=[xi('z',U['ms'][p]) for p in op['S']]
            seat=[dict(on=int(g<t),vk=vkof(x) if x else O(),k=xi('k',y,g),pi=op['S'][g] if g<t else 0,uw=U['uw'][op['S'][g]] if g<t else O(),sib=U['sib'][op['S'][g]] if g<t else(O(),O())) for g,x in enumerate(z)]
            w=dict({k:op[k] for k in('w','cap','lm','vo')},**{k:U[k] for k in('kd','rt','hv','t')},th=[xi('th',y,g) for g in range(c)],ow=Ow,seat=seat);B=Bs(dict(w,vi=[o['v'] if o else 0 for o in ins]),n,L['vbal'],idw(L['tp']),[o['c'] if o else O() for o in ins])
        else: B=[pl('B',y,g) for g in range(c)]
        As=[name(b) for b in B];al=[alg(As,g) for g in range(c)];P=s.P[y]=dict(al=al,B=B,w=w,O=Ow);pa=[];cs=[]
        for g,a in enumerate(al): s.ai[a]=(y,g)
        for q,d in list(enumerate(L['out']))[1:]:
            a=al[q//2];u=lambda i:xi('x',y,q,i);p=(u(0),u(1),encaps(pubk(u(5)),u(2))[0],u(3),u(4),d['len']);o=v=None
            if 'sad' in d: p,x=part(full(d['sad']),u(2),a,q,d['note']['v'],d['tx']);s.R[d['note']['rcm'][1]]=x
            elif 'k' in d: p=p[:2]+part((O(),pubk(xi('dk',d['k'])),0,xi('lb',d['lb']),O(),d['par']),u(2),a,q,0,O())[0][2:]
            if 'note' in d: x=s.opn(d['note']);o,v=x['ow'],x['v'];s.Ri[x['rcm']]=d['note']['rcm'][1]
            elif op: o,v=pl('ow',y,q),op['vo'][q-1]
            Ow.append(o);pa.append(p);cs.append(cm(o,a,q%2,v) if o else pl('cm',y,q))
            if 'str' not in d.get('sad',()): s.drawn.add((a,q,p,cs[-1]))
        P['f']=f=dict({k:L[k] for k in('br','n','R','vbal','exp','tp')},cm=cs,pa=pa,p0=tuple(xi('p0',y,i) for i in range(3*n)),**{'as':As});m=txid(f)
        if op: s.m[m]=y
        P.update(pc=[pcf(xi('k',y,g),vkof(x) if x else O()) for g,x in enumerate(z)],ap=[mka(z[g],xi('k',y,g),m,g,xi('tp',y,g)) for g in range(R)],z=z);return P
    def form(s,L):
        P=s.plan(L);e=ix(L['l']);p=pb(L['l']);op=L.get('open');sl=[dict(d,s=(L['plan'],i,op['tr']>>i%2&1)) if op else d for i,d in enumerate(L['slots'])];Y=[[s.nf(d,e+k) for k in range(p+1)] for d in sl];d=L['out'][0]
        c0=cm(P['O'][0],P['al'][0],0,d['note']['v'] if 'note' in d else op['w']-L['fee']) if P['O'][0] else pl('cm0',L['plan'],L['fee'])
        w=op and dict(P['w'],**{'in':[(lambda o:dict({k:o[k] for k in('re','bl','nk','rcm','v','a','j')},b=s.born(o['c'],L['roots'])))(s.opn(d['note'])) if 'note' in d else dict(re=0,s=xi('s',d['s'])) for d in sl]})
        return P,dict(P['f'],l=L['l'],fee=L['fee'],cm0=c0,nf0=[name(y[0]) for y in Y],nf1=[name(y[1]) for y in Y if p]),Y,w
    def Release(s,L):
        P,f,Y,w=s.form(L);x=stm(f,L['roots']);s.box[x]=P['pc'];s.stm[x]=L['plan'];co=lambda a,g:xi(a,L['rel'],g)
        o=wire(f,L['roots'],Y,P['B'],P['pc'],P['ap'],co,direct(f['br']) and[[co(('e',i),g) for i in range(23)] for g in range(ng(f['n']))]);s.fd[o['d'][0]]=L['rel'];return o
    def Job(s,L): P,f,Y,w=s.form(L);return dict(f=P['f'],w=w,ap=P['ap'][w['t']:],s=[x for x in P['z'][w['t']:] if x and 'jobz' in PM])
    def Read(s,par,c):
        o=[]
        for f in c.forms:
            x=stm(f,par.roots(f['l']));r=dict(k='a',y=s.stm[x]) if x in s.stm else dict(k='b',y=s.m[x[0]]) if x[0] in s.m else dict(k='c');r['cr']={};o.append(r)
            for q in range(1,f['n']):
                a=alg(f['as'],q//2)
                for y,d in s.pay.items():
                    z=(a,q,f['pa'][q-1],f['cm'][q-1]) not in s.drawn and trial(full(d),xi('dk',d['k']),f['pa'][q-1],a,q,f['cm'][q-1])
                    if z: r['cr'][q]=(y,('Y',s.Ri[z[1]]) if z[1] in s.Ri else('S',z[1]),z[0],('Y',)+s.ai[a] if a in s.ai else('S',a),z[2])
        return o
class Refuse(Exception): pass
class Ideal(Car):
    def __init__(s,cf,mk):
        s.cf=cf;s.mk=dict(mk);s.S={};s.inv={};s.show={};s.pay=set();s.told=set();s.P={};s.H={};s.box={};s.ch={0:Ch()};s.q=0;s.st={0:dict(cr={},sp={},fm=set(),km={})};s.Lp={};s.inL=set();s.first={};s.cmof={};s.rm={};s.rp=collections.defaultdict(set);s.hd={};s.bt={};s.kr={};s.hl={}
        s.sim=Sim(s.box);s.sim.born=lambda c,ro:next(x.born(c,x.t) for x in s.ch.values() if x.roots(x.t)==ro);s.ct=collections.Counter()
    def sym(s,*k):
        if k not in s.S: s.S[k]=len(s.S)+1;s.inv[s.S[k]]=k
        if not s.q: s.told.add(k)
        return s.S[k]
    acc=lambda s,A:A[1] if A[0]!='C' else s.P[A[1]]['j']
    kid=lambda s,A:(A[1],s.cf[A[1]][3][A[2]],KI[A[2]])
    dk=lambda s,A:s.mk[('K',)+s.kid(A)]
    co=lambda s,A:A[0]=='Z' or s.dk(A) and s.mk[A]['sa']
    ro=lambda s,r:r[0]=='S' or s.rm[r]
    mem=lambda s,j,i:s.sym('M',s.cf[j][1][i],j*('mem' in DROP))
    def ad(s,A):
        if A[0]=='Z': return dict(pk=A[1])
        d=dict(o=s.sym('O',A if A[0]!='C' or 'chg' not in DROP else s.acc(A)));j=s.acc(A)
        if s.mk[A]['bl'] and 'acct' not in DROP: d['acct']=(s.sym('U',j),s.cf[j][0] if 't' not in DROP else 1,tuple(s.mem(j,i) for i in range(len(s.cf[j][1]))))
        return d
    half=lambda s,A,q=0:dict(k=s.sym('K',*(s.kid(A) if 'key' not in DROP else A)),lb=s.sym('B',A,q if 'lb' in DROP else 0),par=s.kid(A)[1] if 'par' not in DROP or not q else s.kid(A)[1]//2*2)
    def whole(s,A):
        if A[0]=='Z': return dict(str=A[1:])
        d=dict(s.ad(A),**s.half(A),sa=s.sym('D',A))
        if not s.q: s.pay.add(A);s.show[full(d)]=A;s.sim.pay[d['sa']]=d
        return d
    nt=lambda s,o:dict(ad=s.ad(o[0]),rcm=o[1] if o[1][0]=='S' else('Y',s.sym(*o[1])),v=o[2],a=o[3] if o[3][0]=='S' else('Y',s.sym(*o[3][1]),o[3][2]),j=o[4])
    def slot(s,o,fs,dr='in'): return dict(y={f:s.sym('Y',o,f) for f in fs},**(dict(note=s.nt(o)) if s.mk[o[0]]['nk'] and s.ro(o[1]) and dr not in DROP else{}))
    def Show(s,j,u): x=full(s.whole(('A',j,u)));return dict(pk=x[0],ek=x[1],lb=x[3],sa=x[4],par=x[5])
    View=lambda s,j,u:dict(dk=xi('dk',s.sym('K',*s.kid(('A',j,u)))),par=s.cf[j][3][u])
    def Pak(s,j,ro,x): a=own(s.ad(('A',j,x) if ro=='u' else('H',j,x) if ro=='h' else('C',s.H[x])));return dict(ak=a['ak'],nk=a['nk'])
    def Key(s,j,i): m=s.mem(j,i);return dict(vk=vkof(xi('z',m)),uw=O())
    def Handle(s,j,r):
        if not s.cf[j][2]: return False
        A=('H',j,r);y=s.sym('R',A);o=ow(xi('rcm',y),own(s.ad(A))['pk']) if s.rm['R',A] and 'had' not in DROP else pl('how',y);s.hd[o,xi('hr',y)]=A;return dict(s=xi('hr',y),ow=o)
    def Dev(s,m,g,k): z=xi('cz');return dict(vk=vkof(z),ap=mka(z,k,m,g,H('tp',z,m,C(g),k)))
    def Post(s,b,par,it,mi):
        c=post(s.ch[par],it,mi,s.box)
        if not c: return False
        rd=iter(s.sim.Read(s.ch[par],c));o=s.st[par];st=dict(cr=dict(o['cr']),sp=dict(o['sp']),fm=set(o['fm']),km=dict(o['km']));no=lambda x,w:x and w not in VAR and s.end(w)
        for i in range(len(c.par.lv),len(c.lv)):
            y,t,f,q=c.lv[i];x=None;tx=O()
            if q is None:
                A=s.hd.get(f[:2]);x=A and(A,('R',A),f[2],('S',f[3]),f[4]);s.ct['mint '+str(bool(A))]+=1;s.ct['mint again']+=x in s.cmof
            else:
                if q==0:
                    r=next(rd);k=r['k']!='c' and s.inv[r['y']];P=k and s.P[k];s.ct['kind '+r['k']+(' t%d C%d'%(P['t'],ng(f['n'])) if P else'')]+=1
                    if P:
                        no(r['k']=='b' and not(P['open'] and k in s.inL and f['fee']<=P['I']['cap'] and f['l']<=P['I']['lm']),'b');no(r['k']=='b' and len(s.rp[k])<P['t'],'reply');no(k in st['fm'],'second');no(any(z in st['sp'] for z in P['ins']),'spent')
                        st['fm'].add(k);st['km'][k]=(r['k'],t);st['sp'].update({z:t for z in P['ins'] if z})
                if P:
                    z=P['O'][q-1] if q else(('C',k),P['I']['w']-f['fee'],O());x=('F',k,q) if not z else z[0][0]!='Z' and(z[0],('R',k,q),z[1],('P',k,q//2),q%2);tx=z and z[2]
                if q in r['cr']:
                    a,rc_,v,al,t2=r['cr'][q];A=s.inv[a][1];z=(A,rc_ if rc_[0]=='S' else s.inv[rc_[1]],v,al if al[0]=='S' else('P',s.inv[al[1]],al[2]),q%2);no(A not in s.pay,'unpayable');no(x and x!=z,'tuple');s.ct['report '+r['k']]+=1
                    if not x: x,tx=z,t2
            if x:
                if x[0]!='F' or 'nofill' not in VAR: no(s.first.setdefault(y,x)!=x,'tuple');s.cmof.setdefault(x,y)
                if x[0]!='F': no(any(x==z[0] for z in st['cr'].values()),'twice');st['cr'][i]=(x,tx)
        s.ch[b]=c;s.st[b]=st;return True
    def Host(s,h,tip,l):      # the host's tests as a program over silent Peeks, read for equality only
        P=s.P[s.H[h]];c=s.ch[tip];e=ix(l);pk_=lambda o,g:s.quiet(lambda:name(s.sim.nf(s.slot(o,[g],'list'),g)))
        if 'notip' not in PM and('nonm' not in PM and any(pk_(o,g) in c.F.get(g,()) for o in P['ins'] if o for g in range(7)) or 'nocoin' not in PM and P['I']['tp'][0] in c.ids): return
        for tr in range(4):
            v=[(g,s.Peek('dum',P['j'],h,i,tr,g)['nf']) for i,o in enumerate(P['ins']) if not o for g in range(e,e+pb(l)+1)]
            if len(set(v))==len(v) and not any(x in c.F.get(g,()) for g,x in v): return tr
    def Skip(s,j,b,i,fs): return any(s.Peek('name',j,b,i,ix(f['l'])+d)['nf'] in f['nf%d'%d] for f in fs for d in(0,1))
    ap=lambda s,A:A[6] if A[0]=='Z' else s.kid(A)[1] if A[0]=='A' else s.P[A[1]]['I']['par'] if A[0]=='C' else 0
    def end(s,w): raise Refuse(w)
    def Scan(s,j,tip):
        st=s.st[tip];cr={x[0] for x in st['cr'].values() if lst(s.ap(x[0][0])) or 'sureall' in VAR}
        return [(i,o[0][2] if o[0][0]=='A' else o[0][0].lower(),o[2],o not in st['sp'],o[0][0]=='C' and any(x in cr for x in s.P[o[0][1]]['ins']),[tx]+[y for x in(s.P[o[0][1]]['O'] if o[0][0]=='C' else()) for y in((C(1+2*x[1]),x[2],C(x[0][1:]) if x[0][0]=='A' else fp(x[0][1:])) if x else(O(),)*3)]) for i,(o,tx) in sorted(st['cr'].items()) if s.acc(o[0])==j and(lst(s.ap(o[0])) or 'scanall' in VAR)]
    def note(s,j,b,i): x=s.st[b]['cr'].get(i);return x[0] if x and s.acc(x[0][0])==j else None
    adr=lambda s,a:('A',)+a[1:] if a[0]=='sym' else s.show.get(a[1:]) or('Z',)+a[1:]
    def Plan(s,h,j,tip,I,fr,bd,perm,mk):
        n=I['n'];t=s.cf[j][0];R=max(t,min(ng(n),RST));ins=[s.note(j,*x) for x in I['in']];outs=[(s.adr(a),v,tx) for a,v,tx in I['out']]
        if None in ins or len(set(ins))<len(ins) or any(o[0][0]=='Z' and o[0][3]>1 for o in outs) or not valid(I,[o[2] for o in ins],t,R): return False
        if not all(lst(p,b) for b in I['bid'][:t] for p in[I['par']]+[s.ap(o[0]) for o in ins if 'inpar' not in VAR]+[s.ap(o[0]) for o in outs]): return False
        br=branch(s.ch[tip].t);k=s.H[h]=('P',j,br,bd*('p.bd' not in DROP),fr*('p.fr' not in DROP),tuple(I[x] if x!='tp' or 'date' not in DROP else I[x][0] for x in('n','vbal','exp','tp','w','cap','lm','S','bid','lent','par') if 'p.'+x not in DROP),tuple(ins),tuple(outs))
        if k not in s.P:
            s.P[k]=P=dict(j=j,br=br,bd=bd,t=t,R=R,I=I,ins=[(ins+[None]*n)[i] for i in perm[0]],O=[(outs+[None]*n)[i] for i in perm[1]],open=I['lent'] and mk['plan'] and all(s.ro(o[1]) and s.mk[o[0]]['bl'] for o in ins));s.mk['C',k]=mk['chg'];s.rm['R',k,0]=mk['rcm'][0]
            for q,x in enumerate(P['O'],1):
                if x: s.rm['R',k,q]=bool(mk['rcm'][q] or s.co(x[0]))
        return True
    def row(s,h,tip,l,fee,bd,fr,tr,held):
        k=s.H[h];P=s.P[k];I=P['I'];c=s.ch[tip];e=ix(l);p=pb(l);sp=s.st[tip]['sp'];fs=range(e,e+p+1)
        if not(0<=l<=c.t<l+LIFE and l<=I['lm'] and P['br']==branch(c.t) and floor(I['n'],p,P['R'])<=fee<=I['cap'] and(held or bd==P['bd'])) or any(o and(c.born(s.cmof[o],l) is None or sp.get(o,99)//E<e) for o in P['ins']): return
        L=dict({x:I[x] for x in('n','vbal','exp','tp')},br=P['br'],R=P['R'] if 'R' not in DROP or P['open'] else min(ng(I['n']),RST),fee=fee,l=l,roots=c.roots(l),plan=s.sym(*k),out=[],slots=[s.slot(o,fs,'in'*(not P['open'])) if o else dict(y={f:s.sym('Y',k,i,(tr>>i%2&1)*('y.tr' not in DROP),f) for f in fs}) for i,o in enumerate(P['ins'])])
        L['rel']=s.sym('L',k,*[v for x,v in dict(l=l,ro=L['roots'],fee=fee,bd=bd,fr=fr,tr=tuple(tr>>i%2&1 for i,o in enumerate(P['ins']) if not o or 'trall' in VAR)).items() if 'r.'+x not in DROP])
        for q,x in enumerate([(('C',k),I['w']-fee)]+P['O']):
            d=dict(len=ln(I['par'] if not x or not q or 'len' in DROP else x[0][6] if x[0][0]=='Z' else s.kid(x[0])[1]))
            if x and s.rm['R',k,q] and not('out' in DROP and not(q and s.co(x[0]))): d['note']=s.nt((x[0],('R',k,q),x[1],('P',k,q//2),q%2))
            if q and x and s.co(x[0]): d.update(sad=s.whole(x[0]),tx=x[2] if 'tx' not in DROP else O())
            elif q and x and s.dk(x[0]) and 'half' not in DROP: d.update(s.half(x[0],(k,q)))
            L['out'].append(d)
        if P['open']: L['open']=dict(w=I['w'],cap=I['cap'],lm=I['lm'],vo=[x[1] if x else 0 for x in P['O']],tr=tr*('o.tr' not in DROP),S=I['S'][:P['t']] if 'seat' not in DROP else range(P['t']))
        s.ct['odd n']+=I['n']%2;s.ct['e>0']+=e>0;s.ct['mint spent']+=any(o and o[0][0]=='H' for o in P['ins']);s.ct['uncredited in']+=any(o and o not in[z[0] for z in s.st[tip]['cr'].values()] for o in P['ins'])
        if not s.q: s.inL.add(k);s.Lp[k]=L if 'first' not in VAR else s.Lp.get(k,L)
        return L
    def Release(s,h,*a):
        L=s.row(h,*a)
        if L:
            s.rp[s.H[h]]|={0,1,2};o=s.sim.Release(L)
            if 'loc' in VAR:      # locality: a fresh Sim, told only the leak of plans mined below the anchor
                z=Sim({});z.born=s.sim.born;s.ct['local tests']+=1
                for k,(kd,t) in s.st[a[0]]['km'].items():
                    if t<L['l'] and(kd=='a' and 'noa' not in VAR or kd=='b' and 'locb' in VAR): z.plan(s.Lp[k])
                if z.Release(L)!=o: s.end('not local')
            return o
    def quiet(s,f,*a):
        s.q+=1
        try: return f(*a)
        finally: s.q-=1
    def RelC(s,n,*a): L=not s.P[s.H[a[0]]]['I']['tp'][0] and s.quiet(s.row,*a);s.hl['L',n]=(a,L);return bool(L)
    def Take(s,n,o,ro): s.hl['T',n]=(o,ro);return True
    def leaf(s,x,dp):
        if x[0]=='T': return s.hl[x[:2]][0]
        if any('x.'+z in DROP for z in dp) or 'x.deep' in DROP and len(dp)>2 and set(dp)!={'l'}: z=xi('junk',x[1]);return dict(d=[z],ap=[],pf=[z])
        return s.Release(*s.hl[x[:2]][0])
    def idf(s,x): a,L=s.hl[x[:2]];return x[:2] if 'byhandle' in VAR or x[0]=='T' and 'notake' in VAR else L['rel'] if x[0]=='L' else s.sim.fd[a['d'][0]]
    def Unite(s,x,y): s.nob='nobatch' in VAR;return s.sig(x)==s.sig(y)
    def pubs(s,x):
        a,L=s.hl[x[:2]]
        if x[0]=='T': return a['f'],L
        e=ix(L['l']);op=L.get('open');g=lambda f:[name(s.sim.nf(dict(d,s=(L['plan'],i,op['tr']>>i%2&1)) if op else d,f)) for i,d in enumerate(L['slots'])];return dict(L,R=s.P[s.H[a[0]]]['R'],nf0=g(e),nf1=g(e+1) if pb(L['l']) else[]),L['roots']
    def Job(s,h,tip,l,fee,bd,tr,held): L=s.row(h,tip,l,fee,bd,0,tr,held);return L and s.sim.Job(L)
    def Reply(s,h,g): s.rp[s.H[h]].add(g);return dict(ap=s.sim.P[s.sym(*s.H[h])]['ap'][g])
    def tell(s,o): x=s.sim.opn(s.nt(o));return dict(pk=x['pk'],v=x['v'],rcm=x['rcm'])
    def TellP(s,h,q): k=s.H[h];x=s.P[k]['O'][q-1];return s.tell((x[0],('R',k,q),x[1],('P',k,q//2),q%2))
    def TellC(s,*a): o=s.note(*a);return o and s.tell(o)
    def List(s,j,b,i,f): o=s.note(j,b,i);return o and dict(nf=name(s.sim.nf(s.slot(o,[f],'list'),f)))
    Peek=lambda s,*a:s.quiet(s.peek,*a)
    def peek(s,k,j,*a):
        if k=='name': return s.List(j,*a)
        if k=='coin': return dict(nf=xi('coin',j,a[0]))
        if k=='dum': y=s.H[a[0]];P=s.P[y];a=a[:2]+(a[2]>>a[1]%2&1,a[3]);return not P['ins'][a[1]] and dict(nf=name(ydm(xi('s',(s.sym(*y),)+a[1:3]),a[3]) if P['open'] else pl('y',s.sym('Y',y,*a[1:]))))
        q=s.ch[a[1]].lv[a[2]][3];o=q and s.note(j,a[1],a[2]-q);x=o and s.P[o[0][1]]['O'][q-1];return bool(x and x[0]==s.adr(a[0]) and('reball' in VAR or lst(s.ap(x[0])) and lst(s.ap(o[0]))))
