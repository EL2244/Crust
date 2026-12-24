# symbolic machine of the guarded rows: exact time, taint, any start RAM. signer_machine.py MODE opts
# MODE one|0..4 ; opts: mark a search that ran out marks its buffer; rest searches start at a fixed time; five public twins in a fifth text; tagbuf K needs a filled buffer; slowref refusals wait out the searches; control cut lane A is cut short
import sys,itertools as it
MODE=sys.argv[1];O=set(sys.argv[2:]);rest='rest' in O
S,Z,SEC,JK,EX='s','Z','SEC',('junk',),'EX';SB=16 # search bound 16, honest 2
# name,secret,text,writes,bound,cond
R=[('W1',1,1,'*',1,0),('W2',0,2,'*',1,0),('Load',0,0,'X0 X1 X2',1,0),('Draw',0,9,'',1,0),('Pa',0,0,'Pa',2,0),('Pb',0,3,'Pb',1,0),('Noise',0,0,'A',1,0),('Ia',0,0,'Ia',1,0),('Ib',0,3,'Ib',1,0)]
R+=[('F%d'%i,1,i+1,'S%d'%i,1,0) for i in range(3)]
def stage(s,B,sw):
    a=[(s+'A',1,1,s+'a',4,0),(s+'B',1,2,B,4,0),('sw',1,1,'',1,0),('K'+s,0,0,s+'b b'+s,1,0)]
    return a+[(s+'C',1,3,s+'c '+B,4,'b'+s)]+[('sw',1,2,'',1,'b'+s)]*sw
R+=stage('T','L',0)+stage('M','BM',1)+[('V',0,0,'',1,0)]+[('wait',0,0,'',0,0)]*rest+[('Ja',0,0,'Ja',SB,0),('Jb',0,3,'Jb',SB,0)]+[('tj',0,0,'',0,0)]*rest
R+=[('O0',1,1,'BO',3,0),('sw',1,1,'',1,0),('Q0',0,0,'bO',1,0),('O0',1,3,'BO',3,'bO'),('sw',1,2,'',1,'bO'),('wS',1,2,'S0 S1 S2',1,0),('V',0,0,'',1,0),('Out',0,0,'flag',1,0)]
R+=[('W3',2,1,'*',1,0),('W4',2,2,'*',1,0)] # secret only through what RAM holds
if 'five' in O:R=[r[:2]+(4,)+r[3:] if r[2]==3 and not r[1] else r for r in R]
WD='X0 X1 X2 A S0 S1 S2 D Pa Pb Ia Ib Ta Tb Tc L Ma Mb Mc BM Ja Jb BO bT bM bO scr'.split();CL={'S0','S1','S2'}
io=[r[0] for r in R].index('Out');sr=lambda r:r[0][0]=='J'
TM=sum(r[4] for r in R[5:io+1] if not sr(r));NS=sum(map(sr,R))
if rest:iw=[r[0] for r in R].index('wait');TW=sum(r[4] for r in R[5:iw]);T3=TM-TW
def mj(m,k):
    a,b,c=(m[k+i] for i in'012');return a if a in(b,c) else b if b==c else None
def sel(m,k):
    v=[m[k+x] for x in'abc' if k+x in m]
    for a,b in it.combinations(v,2):
        if a==b:return a if a!=EX else None
def chain(tp):
    l=('nd',tp);T=('T',l);ms=('ms',tp,T);M=('M',T,ms);return dict(L=l,T=T,BM=ms,M=M,J=('J',M))
def bad(v,pr):
    if v==SEC:return 'secret'
    if isinstance(v,tuple):
        if v[0] in('nd','ms','op') and v[1][0]==S:
            c=chain(v[1])
            if v[1][1]!=pr:return 'unpressed'
            if v[1][3]!='bid' or v[0]=='ms' and v[2]!=c['T'] or v[0]=='op' and v[2]!=c['J']:return 'twin'
        for x in v:
            if bad(x,pr):return bad(x,pr)
def opened(m,j):
    B,J=m['BO'],sel(m,'J');top=sel(m,'T')
    return bool(J and isinstance(B,tuple) and B[0]=='op' and B[2:]==(J,j) and top==('T',('nd',B[1])))
def hon(r,m,e,t):
    "honest cell: returns (new time, output)"
    c,b=r[0],r[4]
    if c[0]=='W':
        for k in WD:m[k]=None
        if c=='W2':m['flag']=1
        return t+b,None
    if c in('sw','V'):m['scr']=None;return t+b,None
    if c=='wS':m.update(S0=None,S1=None,S2=None);return t+b,None
    if not m['flag']:return t,None
    X=mj(m,'X')
    if c=='Load':
        if not X:m.update(X0='x',X1='x',X2='x')
        return t+b,None
    if c=='Draw':m['D']=X;m['pr']=X if e['press'] else None;return 0,None
    if c[0]=='P':m[c]=X if X and m['pr'] and m['D']==X else None;return t+(b if not m['pr'] or c=='Pb' else 0),None
    ok=X and sel(m,'P')==X;T=sel(m,'T')
    if c=='wait':return max(t,TW+(0 if sel(m,'P') else 2)),None
    if c=='tj':m['tl']=t;return t,None
    if c=='Out':
        M,J=sel(m,'M'),sel(m,'J');g=ok and T and M and J and M==('M',T,m['BM'] or Z) and opened(m,'0')
        ts=TM+2*NS
        if rest:ts=m['tl']+T3
        m['flag']=0
        t=max(t+b,ts if g or(rest and 'slowref' not in O) else TM+SB*NS+(0 if sel(m,'P') else 2));m['tl']=t
        return t,(('sig',X,T,m['BM'],J,m['BO']) if g else('ref',))
    if c=='Noise':
        if ok and not m['A'] and e['ex']!='dead':m['A']='a'
        return t+b,None
    if c[0]=='F':
        if ok:m['S'+c[1]]=S;m['scr']=SEC
        return t+b,None
    w=r[3].split()
    for k in w:m[k]=None
    if c[0]=='I':m[c]='bid' if ok and not(e['ex']=='img' and c=='Ia') else None;return t+b,None
    if c[0]=='J':
        s=sel(m,'M')
        if not ok or not s or s[2:]!=(m['BM'] or Z,):return t,None
        if e['ex']==c[0]:return t+b,None
        m[c]=(c[0],s);return t+2,None
    if c[0]=='Q':m['bO']=int(not(ok and opened(m,c[1])));return t+b,None
    if c[0]=='K':
        s=c[1];B=m['L' if s=='T' else 'BM']
        if ok and(s=='T' or T)and B!=EX and(B or 'tagbuf' not in O):m[s+'b']=('T',B or Z) if s=='T' else('M',T,B or Z)
        m['b'+s]=int(not m[s+'a'] or m[s+'a']!=m[s+'b'])
        return t+b,None
    tp=(mj(m,'S'),X,m['A'],sel(m,'I'));m['scr']=None
    p={'T':1,'M':T,'O':sel(m,'J')}[c[0]]
    if not ok or None in tp or not p:return t,None
    m['scr']=SEC # lanes zero scratch at their START
    if c[0]=='O':m['BO']=('op',tp,p,'0') if m['L']==('nd',tp) else JK
    else:
        B=('nd',tp) if c[0]=='T' else('ms',tp,p);v=('T',B) if c[0]=='T' else('M',p,B)
        if c[0]=='M' and e['ex']=='M':v=None;B=EX if 'mark' in O else B
        if c=='MA' and e['ex']=='cutA' :v=None
        for k in w:m[k]=v if k[-1] in'ac' and k[0] in'TM' else B
    return t+b,None
FK=chain(('f','x','a','bid'))
def vals(k,m,m1,sec):
    if k[0]=='b' or k=='flag':return [0,1]
    if k[0]=='X':return [None,'x','y']
    if k[0] in'SA':return [None,m1[k],'f']
    L=[None,m1[k],m[k],JK,FK.get(k,FK.get(k[0])),{'P':'y','I':'b2','D':'y'}.get(k[0])]
    if k[-1] in'abc':L+=[m[k[0]+x] for x in'ab']
    if k[0] in'TM':L.append(('T',Z) if k[0]=='T' else('M',sel(m,'T'),Z))
    if k=='BO':L.append(('op',FK['L'][1],sel(m,'J'),'0'))
    if sec:
        tp=(S,mj(m,'X'),m['A'] or 'a','bid');c=chain(tp);L+=[SEC,c.get(k,c.get(k[0]))]
        if k=='BM':L.append(('ms',tp,JK))
        if k=='BO':L+=[('op',tp,JK,'0'),('op',tp,c['J'],'2')]
    return list(dict.fromkeys(L))
def menu(r,m,m1,sec):
    if r[3]=='*':
        if r[0]!='W2':return [{k:m[k] for k in WD},{}]
        o=[{},{'flag':0}]
        for X in'xy':o+=[dict(X0=X,X1=X,D=X,Pa=X,Pb=X,Ia='b2',Ib='b2',S0='f',S1='f',S2='f',A='a',L=FK['L'],BM=FK['BM'],**{s+x:FK[s] for s in'TMJ' for x in'abc' if s+x in m}),dict(X0=X,X1=X,A='f',Tc=FK['T'],Mc=FK['M'])]
        return o
    w=r[3].split();return [dict(zip(w,v)) for v in it.product(*[vals(k,m,m1,sec) for k in w])]
key=lambda m:tuple(m.values())
def play(F,e,res,wf=None,i0=0,S0=None):
    m={k:SEC for k in WD};m.update(flag=0,pr=None,tl=0);K=list(m);St={((),key(m),frozenset(WD),0,())};n=0
    if S0:St=S0
    for i,r in list(enumerate(R))[i0:]:
        g={}
        for x in St:g.setdefault(x[0],set()).add(x)
        if len(g)>1 and MODE!='one':St=N=0;return n+sum(play(F,e,res,wf,i,g.pop(h)) for h in list(g)) # views are compared a public history at a time
        N=set()
        for h,km,ta,t,vw in St:
            m=dict(zip(K,km));ms=[(h,m)]
            if wf and wf[0]==i:ms=[(h if wf[1] in CL else h+(str(v),),dict(m,**{wf[1]:v})) for v in vals(wf[1],m,m,0)]
            for h,m in ms:
                if r[5] and not m[r[5]]:N.add((h,key(m),ta,t,vw));continue
                m1=dict(m);t1,o=hon(r,m1,e,t);n+=1;W=set(WD if r[3]=='*' else r[3].split())
                if i not in F:
                    wr={k for k in WD if k in W and(m['flag'] or r[0][0] in'Ww') and not(r[0][0] in'FLN' and m1[k]==m[k])}|({'scr'} if r[1] or r[0]=='V' else set())
                    tb=ta-wr|(W if r[0][0] in'KQJ' and ta-CL-{'scr'} else set())
                    if o and bad(o,m['pr']):res.setdefault(bad(o,m['pr']),(e,h,o))
                    N.add((h,key(m1),tb,t1,vw+((o,t1),) if o else vw));continue
                rd=[k for k in WD if r[3]=='*' or k not in CL];inf=bool(ta&set(rd)) or any(bad(m[k],m['pr']) or m[k]==S for k in rd)
                if r[1]==1:inf=r[0][0] in'FW' or inf or any(m[k]==S or k in ta or bad(m[k],0) for k in CL)
                if r[0]=='Out' and inf:res.setdefault('Out reads a secret',(e,h,r[0]))
                for u in menu(r,m,m1,inf):
                    for d in([r[4]] if i==0 or MODE=='0' else range(r[4]+1) if sr(r) and not inf else {0,r[4]}):
                        m2=dict(m1,**u);tt=t1+d if r[0] in('Out','wait') else t+d
                        N.add((h if inf else h+((r[0],str(u),d),),key(m2),ta|W|{'scr'} if inf else ta-W,tt,vw+((o,tt),) if o else vw))
        St=N
        s={'Pb':'P','Ib':'I','TC':'T','MC':'M','Jb':'J'}.get(r[0])
        if s and MODE!='one': # closed stage: honest readers see sel only; taint and bad words are kept
            St=set()
            for h,km,ta,t,vw in N:
                m=dict(zip(K,km));ks=[s+x for x in'abc' if s+x in m];b=any(k in ta or bad(m[k],m['pr']) for k in ks);v=sel(m,s);m.update({k:v for k in ks})
                St.add((h,key(m),ta-set(ks)|({ks[0]} if b else set()),t,vw))
        if MODE=='0':St={((),a,b,0,()) for _,a,b,_,_ in St} # text 0: all choices public, only reads are tested
    V={}
    for h,km,ta,t,vw in St:V.setdefault(h,set()).add(vw)
    for h,v in V.items():
        if len(v)>1:res.setdefault('bit '+str(e['ex'])+' '+','.join(sorted({R[i][0] for i in F})[:1] if MODE=='one' else ''),(e,h[-2:],sorted(tuple((o[0],t) for o,t in a) for a in v)[:3]))
    return n
E=[dict(press=1,ex=x) for x in[0,'M','J','dead','img']+['cutA']*('cut' in O)]+[dict(press=0,ex=0)]
res={};n=0
for e in E:
    if MODE=='one':
        for i,r in enumerate(R):
            if r[2]<9:n+=play({i},e,res)
            if i>1:
                for k in WD[:3]+WD[4:-1]+['flag']:n+=play(set(),e,res,(i,k))
    else:n+=play({i for i,r in enumerate(R) if r[2]==int(MODE)},e,res)
print(' '.join(sys.argv[1:]),'| steps',n,'|',{k:str(v)[:200] for k,v in list(res.items())[:3]} or 'no finding',flush=True)
