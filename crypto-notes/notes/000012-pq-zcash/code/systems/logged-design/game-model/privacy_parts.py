# aimed scripts: spoiled parts under equal roots, moved roots, no dummy, one intent on two branches, node types
from privacy_objects import *
class ZParts(ZObjects):
    def run(s,N):
        R=s.R; Z.run(s,0); s.post(s.tips[-1],EMPTY,-1); s.post(s.tips[-1],EMPTY,-1)
        for a in [a for a,m in s.am.items() if m['kind']=='a']: s.show(a)
        t=s.tips[-1]; r=rule(t,t.t); c=[(A,x[1]) for A in s.A for x in s.scan(t,A,'b0') if x[5] and x[3]>36]; R.shuffle(c)
        if len(c)<5 or not s.strs: return
        k,v=max(t.utxo.items(),key=lambda x:x[1][1]); st,ad=R.choice(s.strs); kk=s.z(); T=[]
        q=Req(0,None,'pA',r.name,0,2,1,-v[1],0,((k+(v[2],),),()),(),(None,None),(('s',st,45,('z','z')),),v[1]-45,20,LB-1,s.z(),(s.z(),),(0,),0,0,0,())
        for ov in ((),((('part',1),(1,s.z())),)):
            P=build(q._replace(over=ov),s.ZF,fkd(s.ZF)); n=len(s.objs); s.fin(t,P,t.t,20,{0:s.z(),1:s.z()},{0:(Fk(s.zz),0,kk)},{0:aprove(r.name,P.m,0,s.zz,kk,s.z())})
            if len(s.objs)==n or not passes(t,s.objs[-1]): return
            s.post(t,close(t,s.objs[-1]),-1); T.append(s.tips[-1])
        s.post(t,EMPTY,-1); T.append(s.tips[-1]); A=s.am[ad]['A']; i=s.scan(T[0],A,'b0')[-1][1]; p=s.plain(T[0],A,i,2); p2=s.plain(T[0],*c[0],3); H_=[]
        for u in T:
            for x in (p,p2):
                if x is not None: H_+=[s.rel(x,u,'c')]; R.random()<.6 and s.rel(x,u,'z')
        H_=[h for h in H_ if h is not None]
        for a in H_:
            for u in T:
                s.do('Join',a,R.choice(H_),u); x=s.do('Seal',a,u)
                if x is not None and R.random()<.3: s.post(u,s.do('Publish',x),-1); [s.scan(s.tips[-1],B) for B in s.A]
        u=T[2]; x=s.plain(u,*c[-1],5); o=[s.rel(x,u,'z',fr=f) for f in (0,1)] if x is not None else [None]
        if all(o):      # sheaves of two releases of one core, mixed by a stranger
            (k0,f,s0),(k1,_,s1)=o[0].forms[0],o[1].forms[0]; sm=(s0[0],s1[1])+s0[2:]; k=fkey(f,sm); y=Obj(((k,f,sm),),tuple(('c',k,g) for g in range(3)),{('full',k,g):(o[g//2].mat['full',(k0,k1)[g//2],g]) for g in range(3)})
            hs=[s.do('Take',y,u),s.rel(x,u,'c'),s.rel(x,u,'c',fr=1)]; hs+=[z[0] for h in hs for z in [s.do('Merge',[h],[(step(rule(u,u.t),idx(rule(u,u.t),u.t)),3,[0,1,2])],0,0,None,u)] if z]; cu=[s.do('Cut',h,ix,u) for h in hs for ix in ([0,1],[2])]
            for a in cu:
                for b in cu: s.do('Unite',a,b,u); z=s.do('Join',a,b,u); z is None or R.random()<.8 or s.post(u,s.do('Publish',s.do('Seal',z,u)),-1)
            s.scan(s.tips[-1],c[-1][0]); c=c[:-1]
        two=[(A,i,j) for A,i in c[1:] for B,j in c[1:] if A==B and i<j and A.t==1]
        if two:
            A,i,j=two[0]; v=s.nt[i]['v']+s.nt[j]['v']; I_=Int(A,'pA',2,(i,j),(),(0,),('b0',)*3,False,0,0,None,(),v,40,40); mk=dict(open=False,nk=False,bl=False,rcm=[False]*3); u=T[2]
            for br in range(len(t.rules)):
                x=s.do('Plan',I_,br,0,0,mk)
                while u.t<t.rules[br].t0+2 and br: s.post(u,EMPTY,-1); u=s.tips[-1]
                if x is None: continue
                s.pl[x]=(I_,mk,br,0,0); s.am['c',x]=mk; hs=[s.do('Release',x,u,u.t,40,0,0,tr,True,to) for tr in ((0,0),(1,0)) for to in 'cz'][::2]; r=rule(u,u.t)
                m=[y[0] for h in hs if h is not None for K in r.Ks for y in [s.do('Merge',[h],[(K,1,[0])],0,0,None,u)] if y]
                for a in m:
                    for b in m: s.do('Unite',a,b,u)
privacy.Z=ZParts
