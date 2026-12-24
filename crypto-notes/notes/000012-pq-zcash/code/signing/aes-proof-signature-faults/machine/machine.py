# machine.py [variant] : schedule S with symbolic hashes, time, approvals (presses) and resets; ../README.md lists the variants
import itertools,sys,os
TAG=4;ST=TAG|1;EX='EX';SEC=('SEC',)
def maj(c):return (c[0]&c[1])|(c[0]&c[2])|(c[1]&c[2])
def rd(m,k):
    v=maj([m[k+str(i)] for i in range(3)]);return v if v&TAG else None
def sel(m,k):
    a,b=m[k+'a'],m[k+'b'];return a if a==b and a!=EX else None
ST_=['P','I','T1','T2','G','M','J']
RAM=[k+str(i) for k in 'XAS' for i in range(3)]+['D','scr','B1','B2','BM','BO','v','b1','b2','bM','bO']+[s+x for s in ST_ for x in 'ab']
def blank(k):return 0 if (k[0] in 'XAS' or k in('v','b1','b2','bM','bO')) else None
def fresh():
    m={k:blank(k) for k in RAM};m.update(flag=0,latch=0,scrn=None);return m
def true(X,A,e):
    tp=(ST,X,A,'bid');t=None
    for i in(1,2):t=('T',t,('nd',i,tp))
    G=('G',t);ms=('ms',tp,G);M=('M',G,ms);return tp,t,G,ms,M,('J',M)
# cell: name->(secret,reads,writes,bound)
Xc=['X0','X1','X2','Pa','Pb'];Sc=['S0','S1','S2','A0','A1','A2','Ia','Ib','scr']
C={'W1':(1,RAM,RAM,2),'W2':(0,RAM,RAM+['flag'],2),'Load':(0,Xc[:3],Xc[:3],2),'Draw':(0,[],[],1),'Noise':(0,Xc+['A0','A1','A2'],['A0','A1','A2'],2),
'sw':(1,['scr'],['scr'],2),'wt':(1,Sc,['scr','S0','S1','S2'],2),'O':(1,Sc,['BO','scr'],5),'KO':(0,Xc+['BO','T2a','T2b','Ja','Jb'],['bO'],2),
'MA':(1,Sc,['Ma','scr'],9),'MB':(1,Sc,['BM','scr'],9),'KM':(0,Xc+['BM','Ga','Gb','Ma'],['Mb','bM'],2),
'Out':(0,Xc+['BM','BO','T2a','T2b','Ga','Gb','Ma','Mb','Ja','Jb'],['flag'],2)}
for x in 'ab':
    C['P'+x]=(0,Xc[:3]+['D'],['P'+x],3);C['I'+x]=(0,Xc,['I'+x],2);C['G'+x]=(0,Xc+['T2a','T2b'],['G'+x],0);C['J'+x]=(0,Xc+['Ma','Mb'],['J'+x],0)
for i in '012':C['F'+i]=(1,[],['S'+i,'scr'],2)
for i in '12':
    C['TA'+i]=(1,Sc,['T'+i+'a','scr'],9);C['TB'+i]=(1,Sc,['B'+i,'scr'],9);C['K'+i]=(0,Xc+['B'+i,'T1a','T1b','T'+i+'a'],['T'+i+'b','b'+i],2)
REG=[k for k in RAM if k not in('D','v','b1','b2','bM','bO')]
for k in REG:C['t'+k]=(0,[k],[k,'v'],1)
FET=['F0','sw','F1','sw','F2','sw'];TS=['wt']+['t'+k for k in REG]+FET
def sched(tests):
    return ['W1','W2','Load','Draw','Pa','Pb','Noise']+FET+['Ia','Ib','TA1','sw','TB1','sw','K1','TA2','sw','TB2','sw','K2','Ga','Gb','MA','sw','MB','sw','KM']+(['|']+TS if tests else[])+['Ja','Jb','O','sw','KO']+(['|']+TS if tests else[])+['Out']
RER={'K1':['TA1','sw','TB1','sw','K1*'],'K2':['TA2','sw','TB2','sw','K2*'],'KM':['MA','sw','MB','sw','KM*'],'KO':['O','sw']}
def chkO(m,R,e):
    B,T,J=m['BO'],sel(m,'T2'),sel(m,'J')
    if None in(B,T,J) or B[0]!='op' or T[0]!='T' or T[1] is None or T[1][0]!='T':return False
    _,j,tp,n1,n2,pad=B
    if j!=J or n1!=T[1][2] or n2!=T[2] or n2!=('nd',2,tp):return False
    if not e['miss'] and n1!=('nd',1,tp):return False
    return pad==0 or 'pad' in R
def step(c,m,e,R):
    "honest cell; returns (time,output)"
    b=max(C[c][3]-1,1) if 'tight' not in R else C[c][3]
    if c in('W1','W2'):
        for k in RAM:m[k]=blank(k)
        if c=='W2':m['flag']=1
        return 2,None
    if c=='sw':m['scr']=None;return b,None
    if c=='wt':m.update(scr=None,S0=0,S1=0,S2=0);return b,None
    if c[0]=='t':
        if c[1]=='S' or c=='tscr':m[c[1:]]=blank(c[1:])
        m['v']=1;return 1,None
    if not m['flag']:return 0,None
    X=rd(m,'X')
    if c=='Load':
        if X is None and e['X']:m.update(X0=e['X'],X1=e['X'],X2=e['X'])
        return b,None
    if c=='Draw':
        m['D']=None
        if X is not None:m.update(latch=0,scrn=X,D=('d',X))
        return 1,None
    if c[0]=='P':
        m[c]=('d',X) if X is not None and m['latch'] and m['D']==('d',X) else None;return (1 if m['latch'] else 3),None
    ok=X is not None and sel(m,'P')==('d',X) and X!=TAG|3
    if c=='Noise':
        if (ok and rd(m,'A') is None) or (not ok and 'noiseblank' in R):
            for i in range(2 if ('noisecut' in R and e['cut']) else 3):m['A%d'%i]=e['A']
        return b,None
    if c[0]=='F':
        if ok:m['S'+c[1]]=ST;m['scr']=SEC
        return b*ok,None
    if c=='Out':
        G,M,J=sel(m,'G'),sel(m,'M'),sel(m,'J')
        bl=not ok or None in(G,M,J,m['BM'],m['BO'])
        if bl and 'outblank' in R:return 0,('end',)
        m['flag']=0
        if bl or M!=('M',G,m['BM']) or not chkO(m,R,e) or (e['tests'] and not m['v']) or ('outbit' in R and m['bO']):return b,('ref',sel(m,'P') is not None)
        return b,('sig',X,sel(m,'T2'),G,m['BM'],J,m['BO'])
    for w in C[c][2]:
        if w!='scr':m[w]=blank(w)
    w=C[c][2][0]
    if c[0]=='I':
        if ok:m[w]='bid'
        return b*ok,None
    if c[0] in 'GJ':
        s=sel(m,'T2' if c[0]=='G' else 'M')
        if not ok or s is None:return 0,None
        if e['ex']==c[0]:m[w]=EX;return e['cnt'],None
        m[w]=(c[0],s);return 1,None
    if c=='KO':m['bO']=int(not(ok and chkO(m,R,e)));return b,None
    if c[0]=='K':
        s=c[1];st='M' if s=='M' else 'T'+s;p={'1':0,'2':sel(m,'T1'),'M':sel(m,'G')}[s];B=m['B'+s];a=m[st+'a']
        if ok and None not in(p,B,a) and EX not in(a,B):m[w]=(st[0],p or None,B)
        m['b'+s]=int(sel(m,st) is None);return b,None
    S,A,I=rd(m,'S'),rd(m,'A'),sel(m,'I');p={'TA1':0,'TB1':0,'TA2':sel(m,'T1'),'TB2':sel(m,'T1'),'MA':sel(m,'G'),'MB':sel(m,'G'),'O':sel(m,'J')}[c]
    if not ok or None in(S,A,I,p) or (c=='O' and None in(m['B1'],m['B2'])):return 0,None
    tp=(S,X,A,I);m['scr']=SEC
    if c[0]=='T':nd=('nd',int(c[2]),tp);m[w]=('T',p or None,nd) if c[1]=='A' else nd
    elif c[0]=='M':ms=('ms',tp,p);m[w]=EX if e['ex']=='M' else (('M',p,ms) if c[1]=='A' else ms)
    else:m[w]=('op',p,tp,m['B1'],m['B2'],0)
    return b,None
def bad(v,pressed,e):
    "term not public: secret, or messages/columns off the true coins, or of an unpressed request"
    if v==SEC:return 'secret'
    if isinstance(v,tuple):
        if v and v[0] in('ms','op','nd'):
            tp=v[1] if v[0]=='ms' else v[2]
            if tp[0]==ST:
                t=true(tp[1],tp[2],e)
                if tp[1] not in pressed:return 'unpressed'
                if tp[3]!='bid' or(v[0]=='ms' and v[2]!=t[2])or(v[0]=='op' and v[1]!=t[5]):return 'twin'
        for x in v:
            r=bad(x,pressed,e)
            if r:return r
def vals(k,m,e,sec):
    if k=='flag' or k in('v','b1','b2','bM','bO'):return [0,1]
    if k[0] in 'XAS':return range(8)
    L=[None,EX,('junk',),m[k]]
    for X in(TAG|1,TAG|2):
        L.append(('d',X))
        f=(TAG|2,X,TAG,'bid') # a tape anyone can make
        L+=[('T',None,('nd',1,f)),('nd',1,f),('G',('junk',)),('J',('junk',)),'bid']
    if k[-1] in 'ab' and k[:-1] in ST_:L.append(m[k[:-1]+('a' if k[-1]=='b' else 'b')])
    if sec:
        L.append(SEC);tp,t,G,ms,M,J=true(e['X'],e['A'],e)
        L+=[('ms',tp,('G',0)),('M',G,('ms',tp,('G',0))),('op',J,tp,m['B1'],m['B2'],SEC),('op',('J',0),tp,m['B1'],m['B2'],0)]
    return list(dict.fromkeys(L))
def behs(c,m0,m1,e):
    sec,_,W,b=C[c];out=[]
    if c in('W1','W2'):
        out.append({k:m0[k] for k in W})
        for X in(TAG|1,TAG|2):
            p=dict(X0=X,X1=X,X2=X,D=('d',X),Pa=('d',X),Pb=('d',X),v=1,Ia='b2',Ib='b2',Ga=('G',0),Gb=('G',0),Ja=('J',0),Jb=('J',0),S0=6,S1=6,S2=6)
            out+=[p,dict(p,X2=0),dict(p,X1=0,X2=0),dict(p,A0=5,A1=6,A2=0),dict(p,A0=5)]
        out+=[{k:v} for k in W for v in vals(k,m1,e,sec)]
        if sec:out.append({k:SEC for k in W if blank(k) is None})
    else:
        ws=[w for w in W if w!='scr']
        out=[dict(zip(ws,t)) for t in itertools.product(*[(vals(w,m0,e,sec) if len(ws)<3 else [0,1,5,6])for w in ws])]
        if 'scr' in W:out+=[{'scr':SEC if sec else('junk',)}]
    return [(o,t) for o in out+[{}] for t in((0,b if b else e['cnt']) if sec else(1,))]
def run(m,e,R,f=None,pr=(),trace=None):
    m=dict(m);q=[c for c in sched(e['tests']) if c!='|'];t=0;i=0;pr=set(pr);tmax=sum(C[c][3] for c in q[4:])+24;t0=tD=None
    while q:
        c=q.pop(0);star=c[-1]=='*';c=c.rstrip('*')
        if f and f[0]=='w' and f[1]==i:m[f[2]]=f[3]
        m0=dict(m) if trace is not None else 0;d,o=step(c,m,e,R)
        if trace is not None:trace.append((i,c,m0,dict(m),set(pr)))
        if f and f[0]=='c' and f[1]==i:
            m.update(f[2]);d=f[3] if(c!='W1' or 'w1early' in R)else 2
        t+=d
        if c=='Draw':tD=t
        if m['flag'] and((c=='Draw' and e['press']==1)or(c=='Pa' and e['press']==2)):m['latch']=1;pr.add(m['scrn']);t0=t
        if c in RER and not star and m['b'+c[1]]:q=RER[c]+q
        i+=1
    if o is None or o[0]=='end':return(o,t),m,pr
    if 't0' in R and e['p2'] and tD+e['p2']<=t:t0=tD+e['p2'];o=('ref',True) if o[0]=='ref' else o
    if o[0]=='sig':T=t0+tmax+4 if t0 else t
    elif o[1] and t0:T=t0+tmax+4*e['cnt']
    else:T=tD+(tmax if 'short' not in R else e['idle'])
    return(o,max(t,T)),m,pr
def single(m,e,R,pr,res,upto=999,coll=None):
    tr=[];v0,_,_=run(m,e,R,None,pr,tr);N=0
    def note(k,x):res.setdefault(k,[0,x])[0]+=1
    def go(f,same):
        t2=[] if coll is not None else None
        v,mm,p=run(m,e,R,f,pr,t2);r=bad(v[0],p,e)
        if r:note(r,(f,e))
        if same and v!=v0:note('bit',(tr[f[1]][1],f,e,v0[1],v[1]))
        if coll is not None:
            coll.add((tuple(sorted(mm.items(),key=lambda x:x[0])),frozenset(p)))
            for x in t2[f[1]+1:f[1]+4]:coll.add((tuple(sorted(dict(x[2],flag=0,latch=0).items(),key=lambda x:x[0])),frozenset(p)))
    for i,c,m0,m1,p in tr[:upto]:
        if c!='Draw':
            if not C[c][0]:
                for k in C[c][1]:
                    r='secret' if(k[0]=='S' and m0[k])else bad(m0[k],p,e)
                    if r:note('pubread-'+r,(c,k,e))
            for o,t in behs(c,m0,m1,e):go(('c',i,o,t),C[c][0]);N+=1
        if (c[0]!='t' or c=='tX0') and c!='sw' and (not R or 'noisecut' in R) and (not e['tests'] or i>29):
          for k in RAM+['flag']:
            for v in vals(k,m0,e,0):
                if v!=m0[k]:go(('w',i,k,v),k[0] in 'Ss');N+=1
    return N
def envs(R):
    for press,ex,tests,miss in itertools.product((1,0,2),(0,'G','M','J'),(0,1),(0,1)):
        if press!=1 and(ex or miss):continue
        if (ex and miss) or (R and tests):continue
        e=dict(X=5,A=7,press=press,ex=ex,tests=tests,miss=miss,cut=1,cnt=1 if 'tight' in R else 9,p2=0,idle=0)
        v,_,_=run(fresh(),e,R|{'short'});e['idle']=v[1]
        tr=[];run(fresh(),e,R,None,(),tr);e['p2']=sum(step(c,dict(m0),e,R)[0] for _,c,m0,_,_ in tr[4:])+1
        if press!=1:e['idle']=e['p2']-1
        yield e
R=set(sys.argv[1:])
if R-set('pad tight noiseblank noisecut outblank outbit w1early t0 short'.split()):sys.exit('unknown variant; ../README.md lists them')
res={};coll=set();N=0
import multiprocessing as mp
def job(e):
    r={};c=set() if not e['tests'] and not R and not e['miss'] else None;k=single(fresh(),e,R,(),r,coll=c);return k,r,c or set()
def job2(x):
    s,p=x;r={};k=0
    for press in(0,1):k+=single(dict(s),dict(X=6,A=7,press=press,ex=0,tests=0,miss=1,cut=0,cnt=9,p2=0,idle=0),R,p,r,upto=3)
    return k,r
P=mp.get_context("fork").Pool(int(os.environ.get("J",1)))
for k,r,c in P.map(job,list(envs(R)),1):
    N+=k;coll|=c
    for a,b in r.items():res.setdefault(a,[0,b[1]])[0]+=b[0]
print(sorted(R),'single',N,{k:(v[0],str(v[1])[:170]+'...'*(len(str(v[1]))>170)) for k,v in res.items()},flush=True)
if R<={'noiseblank'}:
    def tv(X,A,pressed,ex):
        tp,t,G,ms,M,J=true(X,A,0);d={k:[blank(k)] for k in RAM}
        for i in '012':d['X'+i]=[X];d['A'+i]=[A]
        if X:d['D'].append(('d',X))
        if pressed:
            for k in('Pa','Pb'):d[k].append(('d',X))
            for k in('Ia','Ib'):d[k].append('bid')
            for i in '012':d['S'+i].append(ST)
        if pressed and A:
            for x in 'ab':
                for k,v in(('T1',t[1]),('T2',t),('G',G),('M',M),('J',J)):d[k+x].append(EX if ex==k and k+x!='Mb' else v)
            d['B1'].append(t[1][2]);d['B2'].append(t[2]);d['BM'].append(EX if ex=='M' else ms);d['BO'].append(('op',J,tp,t[1][2],t[2],0))
        return d
    def inv(m,pressed,ex):
        d=tv(m['X0'],m['A0'],pressed,ex);return all(m[k] in d[k] for k in REG+['D'] if k!='scr')
    cnt=badn=0
    for X,A,pd,ex in itertools.product((0,5),(0,5),(0,1),(0,'G','M','J')):
        if (pd and not X) or (A and not pd):continue
        d=tv(X,A,pd,ex)
        for c in C:
            rs=[] if c[0]=='W' else sorted((set(C[c][1])|set(Xc)|{'T':{'T1a','T1b'},'M':{'Ga','Gb'},'O':{'Ja','Jb','B1','B2'}}.get(c[0],set()))-{'scr'})
            for tup in itertools.product(*[d[k] for k in rs]):
              for la in range(pd+1):
                m={k:d[k][-1] for k in RAM};m.update(zip(rs,tup));m.update(flag=1,latch=la,scrn=X)
                _,o=step(c,m,dict(X=6,A=6,cut=0,ex=ex,miss=1,tests=0,cnt=9),R);cnt+=1
                if not inv(m,pd and m['X0']==X,ex) or bad(o,{5} if pd else set(),0):badn+=1
    print('order induction steps',cnt,'bad',badn,flush=True)
    L=sorted(coll,key=str);print('states',len(L),'flag',sum(dict(s)['flag'] for s,_ in L),flush=True)
    print('flag-kept states outside the invariant',sum(not any(inv(dict(s),dict(s)['X0'] in p,ex) for ex in(0,'G','M','J')) for s,p in L if dict(s)['flag']),flush=True)
    res={};N=0;k=max(1,len(L)//150)
    for k2,r in P.map(job2,L[::k],1):N+=k2;res.update(r)
    print('two-run',N,res)
if 'noiseblank' in R:
    e=dict(X=5,A=5,cut=0,ex=0,miss=0,tests=0,cnt=9);m=fresh()
    for c in 'W2 Load Draw ! Pa Pb Noise F0 F1 Ia Ib TA1 TB1 K1 TA2 TB2 K2 Ga Gb Draw Pa 6 Noise ! Pa MA MB KM Ja Jb Draw Pa 5 Noise ! Pa O Out'.split():
        if c=='!':m['latch']=1
        elif c in '56':e['A']=int(c)
        else:_,o=step(c,m,e,R)
    print('order play:',o[0],bad(o,{5},e))
