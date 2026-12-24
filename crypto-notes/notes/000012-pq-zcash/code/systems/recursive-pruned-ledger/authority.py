# Random search aimed at authority (full FROM TO; power SEEDS). One victim with t - 1 lost places and other honest approvals; the thief
# edits drafts, witnesses, proved instances (items), ok words, links and rows at random, under two rows.
import sys, random
from rule_attacks import *
def trial(seed,off,tries=30):
    R=random.Random(seed); ms=[R.choice(['qu','sp','cy','e']) for _ in(0,1)]; tm=R.choice([2,3,3,4]); rk=[{'tmax':tm,'r':tm if m!='sp' else R.choice([r for r in(1,2,3) if r<=tm<=3*r])} for m in ms]; t=R.randint(1,tm)
    w=mk('>'.join(ms),off,acct=(t,R.randint(t,4) if t>1 else 1,t-1),rk=rk,h=(0,2),salt=seed); P=w.P; a=w.al; N1,N2=w.give(a,20,9); w.to(2); T=Acct(P,False,max(t,2),max(t,2),4); made=[]; b_=B(w) or [0]; an=w.ch.anc[2][0]
    for br in(1,2):
        for N in(N1,N2):
            d=a.plan([(0,N)],[(w.bo.pk(0),5)],(a.pk(0),N.v-5,2),br=br,exp=R.choice([0,1]),sign=False); who=[i for i in d.cells[0].q if R.random()<.8]; a.press(d.req(0,len(d.cells)),who); made.append(d)
            try: P.use(d.R); leafs(P,d.form(w.ch,2),an)
            except Refuse: pass
    P.cur=2; msgs=[r.m for r in P.runs] or [1]; n=0; oths=[(P.fS(d.hd,0),P.H('al',d.eta,P.u('i_al_A',d.hd.As[0]))) for d in made]
    for _ in range(tries):
        Rw=P.use(P.rows[1]); y=R.random(); Q=lambda:R.choice([b_+b_[-1:]*(t-len(b_)),sorted(R.choices(b_,k=t)),b_,a.Q()])
        if y<.35: d0=R.choice(made); d=w.redo(d0,**{**R.choice([{},{'br':2}]),**R.choice([{},{'memo':7},{'exp':0},{'act':swap(w)},{'cell':{'inside':1}},{'cell':{'Q':Q()}}])})
        else:
            c=R.randint(1,3); k=R.randrange(c); ow=[a if j==k or R.random()<.7 else R.choice([w.ev,T]) for j in range(c)]; q=Q(); lo,hi=R.choice([(0,c)]*4+[(0,c+1),(k,c),(0,k+1),(R.randrange(3),R.randrange(4))]); ov={}
            for j in range(c):
                o=ov[j]={'Q':q if ow[j] is a else None}; z=P.fresh()
                if ow[j] is not a and R.random()<.5: o.update(ze=P.sq(z,j,0),z0=z,b=0,raw=1)
                if R.random()<.35: o.update(R.choice([{'b':R.randrange(4)},{'b':b_[0]},{'sj':R.randrange(3)},{'link':1},{'inside':1},{'savk':T.avk,'Q':None},{'savk':w.ev.avk,'Q':None}]))
            o_=a.rw
            if R.random()<.15: e_=R.choice([('key',),('tk',),('key','tk')]); a.rw=lambda i:o_(i).cp(**{x:70+i for x in e_})
            d=w.D([([('s',N1)] if j==k else [Z(w)])+([Z(w)] if j<c-1 else []) for j in range(c)],rngs=[(lo,hi,x) if x is a or R.random()<.5 else (j,j+1,x) for j,x in enumerate(ow)],vb=20,ov=ov); a.__dict__.pop('rw',0)
        f=d.form(w.ch,2); c=len(f.As); P.use(Rw); tx=P.tx(f)
        if R.random()<.2: f.update(ot=P.uk(3,5),tw=TH)
        try:
            for j in range(c): V(P,an,f,j,f.VW[j]); put(P,P.it(P.D(f,j),an)); P.ext[P.D(f,j)]=(f.VW[j],P.C)
        except Refuse: continue
        for j,_ in [(j,0) for j in range(c)]*6:
            s=f.SW[R.choice([j]*5+[0])].cp(); Rj=P.use(R.choice([Rw]*4+P.rows)); tr_=[a.rw(i).cp(a=x.get('a',0)) for i,x in zip(a.Q(),s.rows)]+s.rows[t:]; sp=[x.cp(tk=5,key=6) for x in s.rows]; k,A,Ap=j,f.As[j],f.As[j-1]
            if len(s.rows)!=Rj.r and Rj.au in('qu','spread'): s.rows=(s.rows*4)[:Rj.r]
            for _ in range(R.choice([0,0,1,1,2])): s.update(R.choice([{'t':1},{'t':t-1},{'avk':a.avk,'hv':a.hv,'t':t},{'b':3},{'b':b_[-1]},{'bP':0},{'bP':b_[0]},{'rows':tr_},{'rows':sp},{'rows':s.rows[:1]},{'avkP':w.ev.avk},{'avkP':T.avk},{'zeP':P.sq(1,(s.hi-1)%256,0),'zP':1,'bP':0},{'lo':0,'hi':c}]))
            z=R.random()
            if z<.08: k=R.randrange(3)
            elif z<.16: A=f.As[0]
            elif z<.3: Ap=R.choice([P.H('cell',P.rk(P.rng(x,s.lo,s.hi),[P.ak(s.avk,s.beP)]+ks),s.restP) for x in(s.zeP,P.sq(s.zP,(k-1)%256,s.bP)) for ks in(s.aksP,[P.ak(s.avk,y_) for y_ in s.besP[1:]])])
            u=f.cp(As=At(A,Ap,k)); P.tx=lambda x:tx; n+=1
            try:
                if Rj.eo:
                    m0=P.fS(f,0); om,oa=R.choice([(m0,None)]*3+oths); s.rows=[x.cp(lk=R.choice([x.get('lk'),x.get('lk'),0,1]),a=oa or x.get('a',0)) for x in s.rows]; o=(R.choice([f.ot]*3+[P.uk(x.a,x.tk) for x in s.rows]),R.choice([om,m0]),R.choice([c,c,s.hi]))
                    for st in(lambda:link(P,A,s,R.choice([P.ccw(f.ot,m0,c)]*2+[P.ccw(*o)]),o),lambda:(lambda x:re(P,R.choice([m0]*3+[om,A]),R.choice([f.ot,f.ot,P.uk(x.a,x.tk)]),x))(R.choice([f.tw,f.tw,TH,f.tw.cp(tk=5)]))):
                        try: st()
                        except Refuse: pass
                elif Rj.au=='cycle':
                    m0=P.msg(tx,s.lo,s.hi); g_=R.choice([s]*4+[s.cp(avk=w.ev.avk,t=1,root=w.ev.root,hv=w.ev.hv,rows=[w.ev.rw(0)])]); m=R.choice([m0]*3+msgs); mr=R.choice([m]*3+msgs); wp=R.random()<.2; y_=okstep(P,None,R.choice([g_.t,len(g_.rows)]),0,m,g_,[])
                    for x in g_.rows: y_=okstep(P,y_[0],y_[1],0 if wp else y_[2],m,g_,[(x,mr)])
                    if R.random()<.1: y_=(P.okw(0,1,m0,s.avk),0,1); m=m0
                    rlS(P,u,k,s,y_[0],R.choice([y_[1],0]),y_[2],R.choice([m,m0]),R.choice([g_.avk,s.avk]))
                else: S(P,u,k,s); put(P,P.it(P.fS(u,k),0))
            except Refuse: pass
            finally: del P.tx
        try: ch=w.ch.apply([],stamps=[w.ch.close([f],lv=False)])
        except Refuse: continue
        al=monitor(P,ch,w.notes); P.mined=getattr(P,'mined',0)+1
        if al: return al,n,P.mined
    return None,n,getattr(P,'mined',0)
SWA='polKey inTree rowSort rowBound prevBound ownBlind prevBlind prevAvk ringRoom S1 S2lo S2hi S3 Lcc Rcc uRng uCnt uT uDist uOne uKey tokIn tokOut paid pin branch expiry okStart okOpen okKid okMsg okMask okNeed okT rlZero rlAvk rlMsg tag_DR i_au_t i_au_root i_kl_key i_kl_tk i_sq_j i_sq_b i_sq_r i_u_tk i_cc_u i_cc_f i_cc_c i_cc_id i_lb_f i_DL_A i_DL_cc i_DR_f i_DR_u i_S_A i_S_tx i_S_j i_S_Ap i_ok_n i_ok_mask i_ok_msg i_ok_avk i_m_br i_m_exp i_al_A eTmp'.split()
if __name__=='__main__':
    a,b=int(sys.argv[2]),int(sys.argv[-1])
    if sys.argv[1]=='full': r=pmap(lambda s:(s,)+trial(s,()),range(a,b)); print('trials',b-a,'steps',sum(x[2] for x in r),'mined',sum(x[3] for x in r),'alarms',[(x[0],sorted(x[1])) for x in r if x[1]])
    else:
        r=pmap(lambda o:next((s for s in range(a) if trial(s,(o,))[0]),None),SWA); own_=[n for o,n in zip(SWA,r) if o in switches()]
        for o,n in zip(SWA,r): print(o,n)
        print('switches found',sum(n is not None for n in own_),'of',len(own_))
