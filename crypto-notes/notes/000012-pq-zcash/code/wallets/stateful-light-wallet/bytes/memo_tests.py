# Body sizes, honest recovery, hostile classes and rule deletions on the byte model.
from memo_model import *
X,Y=Acct(b'x'),Acct(b'y')
print('sizes',[size(mine(X,plan(X,2,[(Y.addr(1)[0],0,m)],0,tailw=w))) for m,w in((1,0),(1,2),(0,0),(0,2))],size(mine(X,plan(X,3,[(Y.addr(1)[0],0,1)],0))),[size(mine(X,plan(X,1,[],1,post=b'p'*s))) for s in(510,1022)])
# honest
AC=[Acct(bytes([i])) for i in range(4)]; chain=[];exp=[{} for _ in AC]; ch={}; posts=[]
for t in range(3000):
    s=R.randrange(4);A=AC[s]; pays=[];who=[]
    if R.random()<.04:
        txt=bytes(R.randrange(1,256) for _ in range(510)); q=plan(A,1,[],1,post=txt); b=mine(A,q); posts.append((s,b['pairs'][idx(q,'own')[0]][0],txt))
    else:
        for _ in range(R.choice([0,1,1,1,2,3,5])):
            d=R.randrange(4); a=R.choice([R.randrange(6),2**54-1-R.randrange(2)]); i=R.randrange(V); key=(s,d,a,i); m=ch.get(key,0)
            if m>=MB: continue
            ch[key]=m+R.choice([1,1,2]); pays.append((AC[d].addr(a)[0],i,m)); who.append(d)
        idv=R.random()<.1 and R.randrange(1,2**64); nin=R.randrange(0 if idv else 1,5)
        q=plan(A,nin,pays,max(R.choice([0,0,1,2]),0 if pays else 1),idv or 0,R.choice([0,0,2,5])); b=mine(A,q,R.choice([0,10000,40000]))
    for p,a in enumerate(q['acts']):
        if a['k']=='pay': exp[[d for d in range(4) if AC[d].cache and any(v[0]==a['st'] for v in AC[d].cache.values())][0]][b['pairs'][p][0]]=(a['v'],a['text'])
        if a['k']=='own' and a['v']>0: exp[s][b['pairs'][p][0]]=(a['v'],a['text'])
    if q['w']>b['fee']: exp[s][b['cmchg']]=(q['w']-b['fee'],b'')
    chain.append(b)
R.shuffle(chain); tot=mis=fal=neq=0; ROWS[0]=0
for s,A in enumerate(AC):
    r=Rec(A,chain); sc=Scan(A,chain); neq+=r!=sc; tot+=len(exp[s]); mis+=sum(1 for c,(v,tx) in exp[s].items() if c not in r or (r[c][1],r[c][4])!=(v,tx)); fal+=sum(1 for c in r if c not in exp[s])
pr=sum(1 for s,c,tx in posts if any(credits(AC[s],b,{},True,True).get(c,(0,)*5)[4]==tx for b in chain if any(p[0]==c for p in b['pairs'])))
print('honest notes, missed, false, Rec!=Scan',tot,mis,fal,neq,'scan rows',ROWS[0],'of',4*len(chain),'posts read',pr,len(posts))
def flip(b,o): return setm(b,o,bytes([b['memo'][o]^(1<<R.randrange(8))]))
def shift(P,q,b):
    for j in range(40):
        m=bytearray(b['memo'])
        for s_ in idx(q,'spend'): m[2+16*s_+9+j//8]^=1<<(j%8)
        if b['cmchg'] in Rec(P,[dict(b,memo=bytes(m),fee=b['fee']+(1<<j))]): return True
    return False
def hostile(N):
    c={}
    def t(k,bad): c[k]=c.get(k,0)+bool(bad)
    for z in range(N):
        P,Q,E=Acct(rb(8)),Acct(rb(8)),Acct(rb(8)); a=R.randrange(2**30); st,fp,_=Q.addr(a); i=R.randrange(V); fp,ct,K=chan(P.ovk,st,i)
        q0=plan(P,2,[(st,i,0)],0,tailw=2,texts=False); b0=mine(P,q0); q1=plan(P,2,[(st,i,1)],0,tailw=2,texts=False); p1=idx(q1,'pay')[0]; q1['acts'][p1].update(x=1,text=b'hello'); b1=mine(P,q1)
        base=set(Rec(Q,[b0,b1])); assert len(base)==2
        qe=plan(E,2,[(E.addr(1)[0],0,1)],0,tailw=2); be=mine(E,qe); pe=idx(qe,'pay')[0]; qf=plan(E,2,[(E.addr(1)[0],0,0)],0); bf=mine(E,qf); pf=idx(qf,'pay')[0]
        en=b1['memo'][2+16*p1:18+16*p1]; cp=setm(be,2+16*pe,en)
        t('copied entry',set(Rec(Q,[b0,b1,cp]))-base); t('copy passes chk',chk(K,lo(cp['pairs'][pe][1]),en[:6],en[6:9]))
        t('copied opening',opens(Q,setm(bf,50,b0['memo'][50:1670])))
        for k,o in(('flip tag',R.randrange(6)),('flip chk',6+R.randrange(3)),('flip field',9+R.randrange(7))): t(k,paycm(b1,q1) in Rec(Q,[b0,flip(b1,2+16*p1+o)]))
        t('flip text',paycm(b1,q1) in Rec(Q,[b0,flip(b1,50+R.randrange(78))]))
        t('flip opening',opens(Q,flip(b0,50+R.choice([R.randrange(19),52+R.randrange(1568)]))))
        t('flip spend tag',b1['cmchg'] in Rec(P,[flip(b1,2+16*idx(q1,'spend')[0]+R.randrange(6))])); t('other fee',b1['cmchg'] in Rec(P,[dict(b1,fee=b1['fee']+1)])); t('w and fee shifted',shift(P,q1,b1))
        a_=q1['acts'][p1]; L=78; rc=rcmof(K,a_['psi'],en[:6],a_['v']+2**54,0,b'hello'.ljust(L,b'\0')); cm2=cmof(rc,Q.pk(a+1+FMT*2**120),a_['psi'],a_['v']); pr_=list(b1['pairs']); pr_[p1]=(cm2,a_['psi'])
        t('other pk',cm2 in Rec(Q,[b0,dict(b1,pairs=pr_)])); t('swapped memo',set(Rec(Q,[b0,dict(be,memo=b1['memo'])]))-base or Rec(P,[dict(be,memo=b1['memo'])]))
        e0=b0['memo'][2+16*idx(q0,'pay')[0]:18+16*idx(q0,'pay')[0]]
        for k,i2 in(('copied ct, same label',i),('copied ct, other label',(i+1)%V)): t(k,opens(Q,setm(setm(bf,50,mkop(st[33+16*i2:49+16*i2],fp,bf['D'][-1],ct,rb(33))),2+16*pf,e0)))
        se=E.addr(2)[0]; s2=se[:33]+st[33:97]+se[97:]; t('label of another account',opens(Q,mine(P,plan(P,1,[(s2,i,0)],0))))
        s3=st[:1]+se[1:33]+st[33:]; t('string with foreign pk',opens(Q,mine(P,plan(P,1,[(s3,i,0)],0))))
        q=plan(P,2,[],1); q['acts'][idx(q,'spend')[0]]['tag']=name(K,2); t('tag planted as coin',set(Rec(Q,[b0,b1,mine(P,q)]))-base)
        q=plan(P,2,[],1); s_=idx(q,'spend'); q['acts'][s_[0]]['tag']=q['acts'][s_[1]]['tag']; t('equal tags pressed',mine(P,q))
        q=plan(P,1,[(st,i,1)],0); q['acts'][idx(q,'pay')[0]]['x']=3; t('x = 3 pressed',mine(P,q)); t('i = V pressed',mine(P,plan(P,1,[(st,V,1)],0)))
        # hostile host
        q=plan(P,1,[(st,i,MB-1)],0); b=mine(P,q); t('host: far m missed by Scan',paycm(b,q) not in Scan(Q,[b0,b]))
        t('host: unopened K credited',Rec(Q,[b1])); q=plan(P,1,[(st,i,0)],0,texts=False); q['acts'][idx(q,'pay')[0]]['v']=0; bl=mine(P,q)
        t('host: missed after late opening',set(Scan(Q,[b1,bl]))!={paycm(b1,q1)}); t('host: gift-only change missed',b1['cmchg'] not in Scan(P,[b1]))
        # deletions
        q=plan(P,1,[(st,i,0)],0,texts=False); b=mine(P,q); q2=dict(q,acts=[dict(x) for x in q['acts']],words=2); q2['acts'][idx(q,'pay')[0]]['m']=9; FORCE[(K,9)]=name(K,0); bb=mine(P,q2); FORCE.clear()
        t('D bit: leaf of 0, no opening',paycm(bb,q2)==paycm(b,q) and not opens(Q,bb))
        q=plan(P,4,[(st,i,0)],0,texts=False,shuffle=False); q['acts'].reverse(); b=mine(P,q); q2=dict(q,acts=[dict(x) for x in q['acts']],words=3); q2['acts'][0].update(k='own',tag=name(K,0)); bb=mine(P,q2)
        t('D last: one D, no opening',bb['D'][-1]==b['D'][-1] and not opens(Q,bb))
        qa=plan(P,1,[(st,i,3)],0,texts=False); qb=plan(P,1,[(st,i,3)],0,texts=False); ba,bb=mine(P,qa),mine(P,qb); pa,pb=idx(qa,'pay')[0],idx(qb,'pay')[0]
        t('D pad twice',I(xor(ba['memo'][11+16*pa:18+16*pa],bb['memo'][11+16*pb:18+16*pb]))==qa['acts'][pa]['v']^qb['acts'][pb]['v'])
        q=plan(P,1,[(st,i,4)],1,tailw=1,texts=False,shuffle=False); q['acts'][1].update(x=1,text=b'a'); q['acts'][2].update(x=1,text=b'b'); b=mine(P,q); t('D overlap loses note',b and paycm(b,q) not in Rec(Q,[b0,b]))
        q=plan(P,1,[(st,i,0),(s2,i,0)],0,texts=False); b=mine(P,q); t('D equal labels show fp',b and xor(xor(parse(b)[1][0][19:51],parse(b)[1][1][19:51]),H('fp',PAR,s2))==fp)
        q=plan(P,1,[(st,i,MB+5)],0); b=mine(P,q); t('D m past bound strands',b and paycm(b,q) not in Scan(Q,[b0,b]))
        NC.clear()
    return c
print('all on, of 300 (0 = holds):',hostile(300))
for d in('nobit','noD','ctrpad','nochk','noover','nolab','nobound','nofit0','now'):
    DEL.clear();DEL.add(d); print('off',d,'of 40:',{k:v for k,v in hostile(40).items() if v})
DEL.clear()
# Rec minus Scan: an own output carried by a foreign bundle (made by a holder of vr)
P,E=Acct(b'p'),Acct(b'e'); q=plan(P,1,[],1,texts=False,shuffle=False); q['acts'][1]['v']=5; b=mine(P,q); qe=plan(E,1,[],1,texts=False,shuffle=False); be=mine(E,qe)
fb=dict(setm(be,18,b['memo'][18:34]),pairs=[be['pairs'][0],b['pairs'][1]]); print('planted own output in a foreign bundle: Rec',len(Rec(P,[fb])),'Scan',len(Scan(P,[fb])))

DEL.clear(); DEL.add('noand'); print('AND off: Rec',len(Rec(P,[fb])),'Scan',len(Scan(P,[fb])))

def keyed(N):
    c=dict(size=0,before=0,missRec=0,neq=0,other=0,foreign=0,foreign_neq=0)
    for t in range(N):
        P,Q,E=Acct(rb(4)),Acct(rb(4)),Acct(rb(4)); a=R.randrange(2**54); i=R.randrange(V); st=Q.addr(a)[0]
        K=chan(P.ovk,st,i)[2]; q=plan(P,1,[(st,i,R.randrange(1,MB))],0); b=mine(P,q); cm=paycm(b,q)
        tx=(b'PK'+(1).to_bytes(2,'little')+(4*a+i).to_bytes(7,'little')+K+b'\1\0\1').ljust(2046,b'\0')
        qp=plan(Q,1,[],1,post=tx,shuffle=False); bp=mine(Q,qp); c['size']=size(bp)
        c['before']+=cm in Rec(Q,[b]); c['missRec']+=cm not in Rec(Q,[b,bp]); c['neq']+=Rec(Q,[b,bp])!=Scan(Q,[b,bp]); c['other']+=cm in Rec(E,[b,bp])
        qe=plan(E,1,[],1,post=tx,shuffle=False); be=mine(E,qe)
        fb=dict(setm(be,18,bp['memo'][18:]),pairs=[be['pairs'][0],bp['pairs'][1]])
        c['foreign']+=cm in Rec(Q,[b,fb]); c['foreign_neq']+=Rec(Q,[b,fb])!=Scan(Q,[b,fb]); NC.clear()
    return c
DEL.clear(); print('keyed post, of 100:',keyed(100))
DEL.add('nopostfee'); print('post without its fee note, of 40:',keyed(40))

def relist(N):
    c=dict(sameK=0,notfound=0,recall=0,search=0)
    for t in range(N):
        P,Q=Acct(rb(4)),Acct(rb(4)); a=R.randrange(2**30); i=R.randrange(V); st=Q.addr(a)[0]
        q1=plan(P,1,[(st,i,0)],0); b1=mine(P,q1); r1=salt(P.ovk,st,i); K1=chan(P.ovk,st,i)[2]
        op=parse(b1)[1][0]; rec=xor(op[19:52],F(P.ovk,20,b1['D'][-1],op[:9],n=33)); c['recall']+=rec!=H('fp',PAR,st)+bytes([r1])
        SALT[(P.ovk,st,i)]=(r1+1+R.randrange(255))%256
        q2=plan(P,1,[(st,i,0)],0); b2=mine(P,q2); K2=chan(P.ovk,st,i)[2]; c['sameK']+=K1==K2
        r_=Rec(Q,[b1,b2]); c['notfound']+=paycm(b1,q1) not in r_ or paycm(b2,q2) not in r_
        q3=plan(P,1,[(st,i,5)],0); b3=mine(P,q3); p3=idx(q3,'pay')[0]; e3=parse(b3)[0][p3]
        hit=[(i_,x_) for i_ in range(V) for x_ in range(256) if chk(chan(P.ovk,st,i_,x_)[2],lo(b3['pairs'][p3][1]),e3[:6],e3[6:9])]
        c['search']+=(i,SALT[(P.ovk,st,i)]) not in hit; NC.clear()
    return c
DEL.clear(); print('salt, of 30:',relist(30)); DEL.add('nosalt'); print('salt off, of 10:',relist(10))
# malformed bundles and plans are refused
DEL.clear(); st=Y.addr(1)[0]; q=plan(X,4,[(st,0,0)],0,tailw=4,texts=False,shuffle=False); q['acts'][4].update(x=1,text=b'a'); b=mine(X,q); assert Rec(Y,[b])
for x in dict(D=[]),dict(D=b['D'][1:]),dict(pairs=b['pairs'][1:]),dict(n=0): assert parse(dict(b,**x)) is None and not Rec(Y,[dict(b,**x)]) and not Scan(Y,[dict(b,**x)])
for x in dict(x=-1,text=b''),dict(v=-1),dict(i=-1),dict(m=-1): assert press(X,dict(q,words=99,acts=q['acts'][:4]+[dict(q['acts'][4],**x)])) is None
assert press(X,dict(q,acts=[])) is None
