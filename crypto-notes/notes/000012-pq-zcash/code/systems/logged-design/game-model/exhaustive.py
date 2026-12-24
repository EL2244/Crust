# exhaustive: every request over a small alphabet on a funded tip; each approved one through Frz at the last five l and edge fees, and mined through the other win checks
from moves import *
import itertools
def play(seed):
    s=Run(seed); s.why=''; R=s.R
    for i in range(4): s.mine(s.tip)
    for i in range(R.randint(12,30)): R.choice([s.pay,s.pay,s.mine,s.deposit])(s.tip)
    st=s.tip; r=rule(st,st.t); c=[x for x in s.srcs if len(s.notes(s.file(x),st,False))>1 and notheld(s.file(x))<s.file(x).t<4 and (x[1] in s.ros if x[0]=='r' else x[2] in SOLO) and max([0]+[y.o.v for y in s.notes(s.file(x),st)])>=40*r.pr]
    if not c: return s
    src=c[seed%len(c)]; F=s.file(src); nm=('m',src[1].name) if src[0]=='r' else ('s',src[2]); N=sorted(s.notes(F,st,False),key=lambda x:(x.live,x.o.v)); N=[N[0].inp,N[-1].inp]; s.cur=src[1]
    co=[(k,v) for k,v in st.utxo.items() if v[0] is s.ak and v[3]<=st.t][:1]; L0=len(w.log); ls=range(max(0,st.t-4),st.t+1)
    for n in range(2,6):
        C=C_(n); outs=tuple([('s',s.strs[0],2,('a','b'))]+[s.filler() for _ in range(n-2)]); th=tuple(new() for _ in range(C)); rr=new()
        for ins in itertools.product([None]+N,repeat=min(n,3) if n<5 or src[0]=='s' else 2):
            ins=(ins+(None,)*n)[:n][::-1]
            for tp,cv,vb in [(None,(),0),(((),((s.ak,3),)),(),3)]+[(((k+(v[2],),),()),(v[:2],),-v[1]) for k,v in co]:
                wv=sum(i.v for i in ins if i)-2-vb
                for Rr in range(C+2):
                    fl=r.pr*fbytes(n,Rr,1,tp,[n,PARS[s.strs[0].par]]+[1]*(n-2))
                    for se in itertools.product([None]+list(range(len(F.lv)+(len(F.lv)<PL))),repeat=C):
                        for cap,lm,dw in ((fl,st.t,0),(fl-1,st.t,0),(wv,st.t-1,0),(wv+1,LB-1,0),(fl,LB,0),(fl,st.t,1)):
                            q=Req(src[2] if src[0]=='s' else None,src[1] if src[0]=='r' else None,'pA',r.name,s.bid(r,True),n,Rr,vb,0,tp,cv,ins,outs,wv+dw,cap,lm,rr,th,se,0,0,fkd(s.AF),())
                            E=[]
                            for g in range(C):
                                for sd in s.hon:
                                    w.cnt['req']+=1
                                    if (src[0]=='r' or sd is src[1]) and Approve(sd,q._replace(g=g,k=new())): E.append(w.log[-1])
                            if not E: continue
                            w.cnt['approved']+=1; e=E[-1]; rep=s.replies(e.pl,q,e.sd,r,call=False)
                            for g,p in enumerate(se):
                                sd=p is not None and p<len(F.lv) and s.owner(F.lv[p],nm)
                                if sd in s.rev and any(ins): k=new(); rep[g]=(Fk(kz(sd,nm)),UW,k)+aprove(r.name,e.pl.m,g,kz(sd,nm),k,new())
                            rep.update({y.q.g:y for y in E if y.reply}); lists=[[('full','own',g) for g in range(a,min(a+2,C))] for a in range(0,C,2)]
                            for l in ls:
                                for fee in {floor(r,e.pl.f,pbit(r,l)),cap,cap+1}:
                                    v=Frz(st,e,l,fee,s.sigs(st,tp,e.pl.m),rep,NOOBJ,[],0,lists); w.cnt['Frz.'+v]+=1
                                    if v=='WIN': s.win.add('Frz'); s.why=w.why; return s
                                    if v=='ok' and fee==cap and l==st.t-1: s.win|=events(w.last)
                            del w.log[L0:]
    return s
