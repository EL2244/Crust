# symbolic machine of the guarded rows with the wallet shell: overlays, exact scaled time, stale RAM, jumps, pairs. shell_machine.py MODE opts
# MODE one|0..6|jump|stale|pair ; opts: dh Draw hashes first; gate no row but W1,W2 without flag; tu stamp after Ub; stall host may stall Ua; td stamp after Draw; race screen write just before the press; pad W1 runs twice after a reset; cells no word faults; noise faults only in the noise word A, which mode one otherwise skips; controls skip nocmp noread; eI,J picks environments
import sys,itertools as it
MODE=sys.argv[1];O=set(sys.argv[2:]);N=None;SEC='SEC';BAD='bad';SB=9;Wt=3;T2=3
SH='V0,V1,V2,Ua,Ub,tu,tf,vV,vX'
R=('W1:s1:*:2 W2:p4:*:1 Ia:p0:Ia:1 Ib:p4:Ib:1 U0:p0:tu:1 Ua:p0:Ua:6 Ub:p4:Ub:1 '+'Tu:p0:tu:1 '*('tu'in O)+'V0:s1:V0:2 V1:s2:V1:2 V2:s3:V2:2 sV:s1::1 tV:p0:vV:1 Hold:p0::0 FA:p5:La,PG:2 FB:p6:Lb:2 Tf:p0:tf:1 C0:s1:X0:2 C1:s2:X1:2 C2:s3:X2:2 sX:s1::1 tX:p0:vX:1 Draw:p0:D,td:1 '+'Td:p4:tf:1 '*('td'in O)+'Pa:p0:Pa:6 Pb:p4:Pb:1 Noise:p0:A:1 F0:s1:S0:2 F1:s2:S1:2 F2:s3:S2:2 TA:s1:Ta:3 TB:s2:L,pk:3 sT:s1::1 KT:p0:Tb,bT:1 ?TC:s3:Tc,L:3 MA:s1:Ma:3 MB:s2:BM:3 sM:s1::1 KM:p0:Mb,bM:1 ?MC:s3:Mc,BM:3 ?sMC:s2::1 t1:p0:v1:1 Rest:p0::0 Ja:p0:Ja:9 Jb:p4:Jb:9 Tj:p0:pk:1 O:s1:BO:3 sO:s1::1 KO:p0:bO:1 ?OC:s3:BO:3 ?sOC:s2::1 wS:s2:S0,S1,S2:1 t2:p0:v2:1 Out:p0:f:1').split()
R=[(a.lstrip('?'),b[0]=='s',int(b[1]),[x for x in w.split(',') if x],int(d),a[0]=='?' and 'b'+a.lstrip('?s')[0]) for a,b,w,d in(x.split(':') for x in R)]
nm=[r[0] for r in R];ix=nm.index;sm=lambda a,b:sum(r[4] for r in R[ix(a):ix(b)])
WD='Ia Ib tu Ua Ub V0 V1 V2 vV La Lb tf X0 X1 X2 vX D td Pa Pb A S0 S1 S2 Ta Tb Tc L pk bT Ma Mb Mc BM bM v1 Ja Jb bO v2 BO PG scr'.split();K=WD+['f','l','sh','pr'];PUB=[w for w in WD if w[0]!='S']
TH=sm('V0' if 'tu'in O else'Ub','Hold');TD=sm('C0','Draw');T1=sm('Pb','Rest');T3=sm('O','Out')+1
pg=lambda q,v:1 if q==2 and v!='v' else q
GR={k:[w for w in WD if w[0]==k and len(w)==2 and w!='PG'] for k in'IUVLXPTMJ'}
def two(m,k):
    for a,b in it.combinations([m[w] for w in GR[k]],2):
        if a==b and a not in(N,BAD,SEC,'j'):return a
def ch(t):T=('T',('nd',t));return T,('J',('M',T,('ms',t,T)))
def bad(v,pr):
    if v in(SEC,'s'):return'secret'
    if isinstance(v,tuple):
        if v[0] in('nd','ms','op'):
            t=v[1]
            if t[0]!='s':return'secret' if t[0]==SEC else N
            if t[1][1] not in pr:return'unshown'
            return'twin' if v[0]=='ms' and v[2]!=ch(t)[0] or v[0]=='op' and v[2]!=ch(t)[1] else N
        for x in v[1:]:
            if bad(x,pr):return bad(x,pr)
tm=lambda x:x if isinstance(x,int) else 0
def scr(c): # scratch words a secret cell can write (memory protection rows)
    return [] if c in('wS','W1') else['BO','scr'] if c[0] in'VC' or c in('sV','sX') else['PG','scr'] if c in('sO','sOC','O','OC') else['BO','PG','scr']
def over(m,w,v): # overlays
    m[w]=v
    if w=='L':m.update({k:v and'j' for k in SH.split(',')})
    elif w in SH.split(',') and m['L']:m['L']='j'
    if w=='BM':m.update(La=v and'j',Lb=v and'j')
    elif w in('La','Lb') and m['BM']:m['BM']='j'
def show(m,e,x,t):
    m['sh']=x;y=e['unl'] if x==0 else e['press'] and x in(1,3);m['l']=t+2 if y else N
    if y and x:m['pr']=m['pr']|{x}
def hon(r,m,e,t,q):
    c,b=r[0],r[4]
    if c[0]=='W':
        m.update({w:N for w in WD})
        if c=='W2':m['f']=1;return max(t,T2)+1,N
        return t+b,N
    if c[0]=='s':m.update({w:N for w in scr(c)});return t+b,N
    if c=='wS':m.update(S0=N,S1=N,S2=N);return t+b,N
    if c[0]=='t':m.update({w:N for w in scr('s'+{'1':'M','2':'O'}.get(c[1],c[1]))});over(m,r[3][0],1);return t+b,N
    P=two(m,'P');rest=lambda w:max(t,(P[1] if isinstance(P,tuple) else tm(m['td'])+8)+w)
    if c in('Hold','Rest'):
        if c=='Rest':return rest(T1),N
        U=two(m,'U');return max(t,tm(m['tu'])+1+TH if 'tu'in O else(tm(U) if U else tm(m['tu'])+7)+TH),N
    if c[0] in'TMO' and r[1]:
        for w in r[3]:over(m,w,N)
        m.update(PG=N,scr=N,BO=N);t+=1;b-=1
    if not m['f']:return t,N
    if c[0]=='I':m[c]=N if e['ex']=='img' and c=='Ia' else'bid';return t+b,N
    if c=='U0':over(m,'tu',t);show(m,e,0,t);return t+b,('scr',0)
    if c in('Tu','Tf','Tj','Td'):over(m,r[3][0],t);return t+b,N
    if c in('Ua','Pa'):t=max(t,m['l']) if m['l'] else t+Wt
    if c[0]=='U':over(m,c,m['l'] if m['sh']==0 else N);return t+(b if c=='Ub' else e['st']),('rd',c)
    def once(w,v):over(m,w,v if m[w] in(N,'j') else m[w] if m[w]==v or 'skip'in O else BAD)
    un=two(m,'U') and two(m,'I')
    if c[0]=='V':once(c,'v' if un else N);m.update(BO=un and SEC,scr=un and SEC);return t+b*bool(un),N
    if c in('FA','FB'):
        v=two(m,'V') if m['vV']==1 else N;over(m,'L'+c[1].lower(),N)
        if not v:return t,N
        if c=='FA':m['PG']=pg(q,v)
        if m['PG']==pg(q,v) or 'nocmp'in O:over(m,'L'+c[1].lower(),('x',q,m['PG']))
        return t+b,('rd',c,t)
    if c[0]=='C':y=un and two(m,'L');once('X'+c[1],y if e['ex']!='key' else N);m.update(BO=y and SEC,scr=y and SEC);return t+b*bool(y),N
    X=two(m,'X')
    if c=='Draw':
        m['D']=N;t=m['td']=max(t,tm(m['tf'])+1+TD)
        if m['vX']!=1 or not X or 'dh'in O and m['PG']!=X[2]:return t+b,N
        m['D']=X;show(m,e,m['PG'],t);return t+b,('scr',m['PG'])
    if c[0]=='P':m[c]=(X,m['l']) if X and m['l'] and m['D']==X and(m['sh']==X[2] or 'noread'in O)and('td' not in O or c=='Pa' or m['l']>tm(m['tf'])) else N;return t+(c=='Pb'),N
    ok=X and isinstance(P,tuple) and P[0]==X;T,M,J,B=two(m,'T'),two(m,'M'),two(m,'J'),m['BO']
    op=ok and J and isinstance(B,tuple) and B[0]=='op' and B[2]==J and T==('T',('nd',B[1]))
    if c=='Out':
        m['f']=0
        if op and m['v1']==m['v2']==1 and M==('M',T,m['BM']):return max(t+1,tm(m['pk'])+1+T3),('sig',m['BM'],B)
        return rest(T1+T3+2*SB+1),('ref',)
    if c=='Noise':
        if ok and not m['A'] and e['ex']!='dead':m['A']=e.get('a',5)
    elif c[0]=='F':
        if not ok:return t,N
        m['S'+c[1]]='s';m['scr']=SEC
    elif c[0]=='J':
        m[c]=N
        if not(ok and m['v1']==1 and M and M[2:]==(m['BM'],)):return t,N
        if e['ex']!='J':m[c]=('J',M);b=2
    elif c=='KO':m['bO']=int(bool(op))
    elif c[0]=='K':
        s=c[1];x=m['L' if s=='T' else'BM'];y=ok and(m['pk'] if s=='T' else x and T);m[s+'b']=(('T',x if m['pk']=='pk' else'j') if s=='T' else('M',T,x)) if y else N;m['b'+s]=int(bool(y and m[s+'a']==m[s+'b']))
    else:
        S=[m['S'+i] for i in'012'];S=S[0] if S[0] in S[1:] else S[1] if S[1]==S[2] else'mix' if S.count(N)<2 else N
        tp=(S,X,m['A'],two(m,'I'));s=c[0]
        if not ok or N in tp or s!='T' and not T or s=='O' and not J:return t,N
        m.update(PG=SEC,scr=SEC,BO=SEC)
        if s=='O':m['BO']=('op',tp,J) if m['L']==('nd',tp) else'j';return t+b,N
        x=('nd',tp) if s=='T' else('ms',tp,T)
        if s=='M' and e['ex']=='M':return t+b,N
        for w in r[3]:over(m,w,'pk' if w=='pk' else x if w in('L','BM') else('T',x) if s=='T' else('M',T,x))
    return t+b,N
XS=[('x',2,1),('x',1,1)]
def vals(w,m,m1,inf,t):
    k=w[0];T=two(m,'T')
    if w=='f' or k in'bv':return[0,1]
    if k=='t':return[0,m1[w],t+9]
    L=[1,2] if w=='PG' else['j'] if w in('L','BM','BO','scr') else[0,'pk',t+9] if w=='pk' else XS if k in'XLD' else[(x,t) for x in XS] if k=='P' else{'I':['b2'],'U':[t],'V':['w','v'],'A':[9],'S':['z'],'T':[('T','j')],'M':[('M',T,'j')],'J':[('J','j')]}[k]
    if len(w)==2 and w[1] in'abc':L=L+[m[k+'a'],m[k+'b']]
    if inf and w=='BO' and two(m,'X'):L=L+[('op',('s',two(m,'X'),m['A'],'bid'),'j')]
    return list(dict.fromkeys(L+[N,m[w],m1[w]]+[SEC]*inf))
def menu(r,m,m1,inf,t):
    if r[0]=='W1':return[{},{w:m[w] for w in WD}]
    if r[0]=='W2':
        P=[{},{'f':0},dict(A=9,Tc=('T','j'),Ua=1,Ub=1,S0='z',S1='z',vV=1,vX=1,v1=1,v2=1,bT=1,bM=1,bO=1,tu=99,tf=99,td=99)]+[{w:m[w] for w in WD}]*inf
        for k,vs in(('X',XS),('V',['w','v'])):P+=[dict(zip([k+i for i in'012'],x)) for x in it.product([N]+vs,repeat=3)]
        return P+[dict(X0=XS[0],X1=XS[0],X2=XS[0],D=XS[0],Pa=(XS[0],1),Pb=(XS[0],1),La=XS[0],Lb=XS[0],PG=1)]
    return[dict(zip(r[3],x)) for x in it.product(*[vals(w,m,m1,inf,t) for w in r[3]])]
key=lambda m:tuple(m[k] for k in K);CH={'U0','Ua','Ub','FA','FB','Draw','Out'}
def play(F,e,res,wf=N):
    m={w:SEC for w in WD};m.update(f=0,l=N,sh=N,pr=frozenset());S={((),key(m),frozenset(WD),0,())};n=0;tag=' '.join(nm[i] for i in sorted(F)[:3])+(' w'+wf[1] if wf else'')
    for i,r in enumerate(R):
        U=set();c=r[0];W=set(WD if r[3]==['*'] else r[3])
        if 'L'in W:W|=set(SH.split(','))
        if 'BM'in W:W|={'La','Lb'}
        if r[1]:W|=set(scr(c))
        if c[0]=='t':W|=set(scr('s'+{'1':'M','2':'O'}.get(c[1],c[1])))
        for h,km,ta,t,vw in S:
            m=dict(zip(K,km))
            for h,m in([(h if wf[1][0]=='S' else h+(str(v),),dict(m,**{wf[1]:v})) for v in vals(wf[1],m,m,0,t)] if wf and wf[0]==i else[(h,m)]):
                if r[5] and m[r[5]]==1 or 'gate'in O and i>1 and not m['f']:U.add((h,key(m),ta,t,vw));continue
                m1=dict(m);t1,o=hon(r,m1,e,t,e['q'][c=='FB']);n+=1
                if i not in F:
                    if o and bad(o,m1['pr']):res.setdefault((bad(o,m1['pr']),tag),e)
                    cl={w for w in W if m1[w]!=m[w] or c[0] in'Wstw' or(m['f'] and c[0] not in'VCFN' and c!='Tj')}
                    U.add((h,key(m1),ta-cl|(W if c[0] in'KJ' and ta&set(PUB) else set()),t1,vw+(((o,t1),) if o else())));continue
                inf=(c[0] in'WVCF' or any(m[w] in('s',SEC) for w in WD) or bool(ta)) if r[1] else bool(ta&set(PUB)) or any(bad(m[w],m['pr']) for w in PUB)
                if inf and c in CH:res.setdefault(('dump',tag),e)
                for u in menu(r,m,m1,inf,t):
                    for sh in([0,1,2]+['swap']*('race'in O) if c in('Draw','U0') else[N]):
                        for d in(range(r[4]+1) if r[1] else{0,r[4],t1-t}):
                            m2=dict(m1)
                            for w,v in u.items():(over if r[3]!=['*'] else dict.__setitem__)(m2,w,v)
                            if r[1] and inf:m2.update({w:SEC for w in scr(c) if w not in u})
                            if sh=='swap':m2['pr']=m['pr'];show(m2,e,1,t+d-2);m2['sh']=2 # the finger lands just after a last write
                            elif sh is not N:m2['pr']=m['pr'];show(m2,e,sh,t+d)
                            U.add((h if inf else h+((str(u),d if d!=t1-t else'h',sh),),key(m2),ta|W if inf else ta-W,t+d,vw+(((c,t+d),) if c in CH else())))
        z={'V2':'V','C2':'X','TC':'T','MC':'M','Pb':'P','Jb':'J','Ib':'I','Ub':'U','FB':'L'}.get(c)
        if z and MODE.isdigit():
            Z=set()
            for h,km,ta,t,vw in U:
                m=dict(zip(K,km));ks=[w for w in WD if w[0]==z and len(w)==2 and w!='PG'];b=any(w in ta or bad(m[w],m['pr']) for w in ks);v=two(m,z);m.update({w:v for w in ks});Z.add((h,key(m),ta-set(ks)|({ks[0]} if b else set()),t,vw))
            U=Z
        if MODE in'0456':U={((),tuple(7 if isinstance(x,int) and x>3 and x!=8 else x for x in a[:-3])+(a[-3] and(8 if a[-3]>t or c not in('Draw','U0') and a[-3]==8 else 5),)+a[-2:],b,4,()) for _,a,b,t,_ in U} # public text: choices public, reads and bytes tested
        S=U
    V={}
    for h,_,_,_,vw in S:V.setdefault(h,set()).add(vw)
    if not F and not wf:print(e,V)
    x=max(map(len,V.values()))
    if x>1:res.setdefault(('bit' if x<3 else'bits',tag+' nopress'*(not e['press'])+' nounl'*(not e['unl'])),e)
    return n
E=[dict(press=1,unl=1,ex=x,q=(1,1),st=0) for x in[0,'M','J','dead','img','key']]+[dict(press=p,unl=u,ex=0,q=q,st=0) for p,u,q in((0,1,(1,1)),(0,0,(1,1)),(1,1,(2,2)),(1,1,(1,2)),(1,1,(2,1)))]+[dict(press=0,unl=1,ex=0,q=(1,1),st=4)]*('stall'in O)
for o in O:
    if o[0]=='e':E=[E[int(x)] for x in o[1:].split(',')]
res={};n=0
if MODE=='jump': # after W2, up to J jumps anywhere, honest cells, host varies plan and noise; bytes, and secrets read as times
    J=1 if'1'in O else 2
    for ex in[e['ex'] for e in E]:
        m={w:N for w in WD};m.update(f=1,l=N,sh=N,pr=frozenset());s=(2,key(m),J);seen={s};todo=[s]
        while todo:
            i,km,j=todo.pop();m=dict(zip(K,km));r=R[i];nx=[(k,km,j-1) for k in range(len(R))] if j else[]
            for q,a in([(1,5),(2,6),(3,5)] if r[0] in('FA','FB','Noise') else[(1,5)]):
                x=dict(m)
                if not(r[5] and m[r[5]]==1):
                    _,o=hon(r,x,dict(press=1,unl=1,ex=ex,st=0,a=a),5,q);x['td']=x['td'] and 5;x['l']=x['l'] and 7
                    if o and bad(o,x['pr']):res.setdefault((bad(o,x['pr']),r[0],'jumps %d'%(J-j)),ex)
                if i+1<len(R):nx.append((i+1,key(x),j))
            for s in nx:
                if s not in seen:seen.add(s);todo.append(s)
        n+=len(seen)
elif MODE=='stale': # reset on RAM that a faulted secret cell left; run rows i..j, pad with W1, then W2: does its end time move?
    for i in range(2,len(R)):
        for j in range(i,len(R)):
            ts=set()
            for a,b in it.product((0,50),(0,1)):
                m={w:SEC for w in WD};m.update(f=0,l=N,sh=N,pr=frozenset(),tu=a,td=a,tf=a,pk=a,bT=b,bM=b,bO=b);t=0
                for r in R[i:j+1]+[R[0]]*(1+('pad'in O))+[R[1]]:
                    if not(r[5] and m[r[5]]==1 or 'gate'in O and r[0][0]!='W'):t,o=hon(r,m,E[0],t,1);n+=1
                ts.add(t)
            if len(ts)>1 and i==j:res[('time',nm[i])]=ts
            elif len(ts)>1:res.setdefault('spans',1)
else:
    for e in E:
        if MODE=='one':
            for i in range(len(R)):
                n+='noise'not in O and play({i},e,res)
                for w in WD+['f'] if i>1 and 'cells' not in O else[]:n+=(w=='A')==('noise'in O) and play(set(),e,res,(i,w))
        elif MODE=='hon':play(set(),e,res)
        elif MODE=='pair':
            for F in it.combinations(range(len(R)),2):n+=play(set(F),e,res)
        else:n+=play({i for i,r in enumerate(R) if r[2]==int(MODE)},e,res)
if MODE=='pair':
    G={}
    for(a,b),e in res.items():G.setdefault(a+' np'*('nopress'in b or not e['press']),[]).append(b)
    res={k:(len(v),v[:400]) for k,v in G.items()}
print(' '.join(sys.argv[1:]),'| steps',n,'|',res if MODE=='pair' else dict(list(res.items())[:8]) or'no finding',flush=True)
