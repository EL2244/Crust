# pairs.py: scripted pairs of worlds that differ in one closed fact; prints whether each observer's view differs (DIFFk: in k seeds).
# Under the keys twice, hidden and home, DIFF marks that the event occurs; under setup, that the script could not be set up.
from wallet import *
def who(w,sd): W,A,B,C,Z,b,c=base(sd);W.mine([A.pay([b,c][w],5+w)],n=2);A.pay([b,c][w],5);return dict(pool=W.view())
def hold_open(w,sd): W,A,B,C,Z,b,c=base(sd);d=B.issue();A.pay(d,5);W.mine();A.pay([d,c][w],5);return dict(pool=W.view())
def hold_g(w,sd): W,A,B,C,Z,b,c=base(sd);A.pay(b,5);A.pay(b,5);A.pay([b,c][w],5);return dict(pool=W.view())
def eight(w,sd):
    W,A,B,C,Z,b,c=base(sd);A.pay([b,c][w],5);A.P[-1]['lm']=99
    for _ in range(8): f=A.pay(b,5);W.mine([f if type(f) is dict else None],n=2)
    return dict(pool=W.view())
def cancel(w,sd): W,A,B,C,Z,b,c=base(sd);f=A.pay(b,5);W.mine([A.pay(c,5)],n=2);f['P']['stop']=True;x=A.pay([b,c][w],5);return dict(pool=W.view(),chain=x['n'])
def cancel_big(w,sd): W,A,B,C,Z,b,c=base(sd);f=A.pay(b,5);W.mine([A.pay(c,95)],n=2);f['P']['stop']=True;x=A.pay([b,c][w],100);return dict(pool=W.view(),chain=x['n'])
def orphan(lent):
    def f_(w,sd):
        W,A,B,C,Z,b,c=base(sd);W.mine([Z.pay(A.issue(),50,dep=60,q=1)],n=2);n=[o for o in W.c.sync(A.A).values() if o['v']==50];d=[B.issue(),c];A.pay(d[0],5,ins=n,lent=lent);W.fork(2);W.mine();A.pay([d[0],C.issue()][w],5);return dict(pool=W.view())
    return f_
def dep_stop(w,sd): W,A,B,C,Z,b,c=base(sd);f=A.pay(b,5,dep=20);f['P']['stop']=True;W.mine();A.pay([b,c][w],5);return dict(pool=W.view())
def age(w,sd): W,A,B,C,Z,b,c=base(sd);W.mine(n=6);W.mine([[A,B][w].pay(Z.issue(),5)],n=2);f=A.pay(b,5);W.mine(n=3);A.re(f['P']);W.mine(n=9);A.re(f['P']);return dict(pool=W.view())
def lend_q(w,sd): W,A,B,C,Z,b,c=base(sd);[A,B][w].pay(Z.issue(),5);W.mine();A.pay(b,5,lent=True);return dict(pool=W.view())
def lent_bit(w,sd): W,A,B,C,Z,b,c=base(sd);W.mine([A.pay(b,5),A.pay(c,5)],n=2);A.pay(b,5,lent=bool(w));return dict(pool=W.view())
def real_input(lent):
    def f_(w,sd): W,A,B,C,Z,b,c=base(sd);z=Z.issue();n=[o for o in W.c.sync(A.A).values() if W.c.live(o)][:w];W.mine([A.pay(z,5,dep=20,ins=n)],n=2);A.pay(z,5,lent=lent);return dict(pool=W.view())
    return f_
def thinfat(w,sd): W,A,B,C,Z,b,c=base(sd);A.pay([b,c][w],5);A.pay(b,5,debt=9);W.mine();A.pay(b,5,debt=9);return dict(pool=W.view())
def refuse_thrice(w,sd):   # refuse thrice: payment or own form
    W,A,B,C,Z,b,c=base(sd)
    for _ in range(3): A.pay([b,None][w],5*(1-w),debt=9)
    return dict(pool=W.view())
def change_fork(sw):
    def f_(w,sd): W,A,B,C,Z,b,c=base(sd);y=[A,B][w].pay(Z.issue(),5);y2=[A,B][w].re(y['P'],2);W.mine([y],n=2);x=A.pay(c,5);W.fork(2,[y2] if sw else[]);A.re(x['P']);return dict(pool=W.view())
    return f_
def spoil(w,sd):
    W,A,B,C,Z,b,c=base(sd);z=Z.pay(A.issue(),50,dep=60,q=1);W.mine([z],n=2);n=[o for o in W.c.sync(A.A).values() if W.c.live(o) and(o['v']==50)==(w==0)][:1];d=B.issue();x=A.pay(d,5,ins=n)
    t=dict(z,pt=[z['pt'][0],bytes(len(z['pt'][1]))]);W.fork(2,[t]);W.mine([A.re(x['P'])],n=2);A.pay(d,5);return dict(pool=W.view())
def lag(kind):
    def f_(w,sd):
        W,A,B,C,Z,b,c=base(sd);a=B.issue();W.mine([Z.pay(a,5,dep=20,q=1)],n=2);[B.sess(0) for _ in range(9)];fs=[Z.pay(a,7,dep=20,q=1,zi=(Z.P[0]['ch'][1],i)) for i in(1,2)]
        if kind=='hit': y=[A.pay([b,c][w],5)]
        if kind=='copy':   # both get a payment; a stranger copies the tag of the one to b or to c
            y=[A.pay(b,5),A.pay(c,5)];j=Z.pay(None,0,dep=9,q=1);y.append(dict(j,pt=[j['pt'][0],y[w]['pt'][1]]))
        W.mine(fs+y);sv=[B.sess(k) for k in range(1,5)];return dict(payer=sorted(B.cr[f['cm'][1]] for f in fs),server=sv)
    return f_
def post_own(w,sd):
    W,A,B,C,Z,b,c=base(sd);a=[A,C][w].issue();W.mine([Z.pay(a,1,dep=9,q=1,zi=(0,i)) for i in range(12)],n=2);k=len([o for o in W.c.sync(A.A).values() if W.c.live(o)]);L=64
    while L<6*k: L*=2
    z=Z.issue();f=A.pay(z,5);A.pay(None,0,post=L);return dict(payee_form=(f['n'],len(f['pt'][0])),next_form=W.view(-1))
def persona(w,sd): W,A,B,C,Z,b,c=base(sd);z=Z.issue();f=A.pay(z,5);W.mine([f],n=2);x=[A,B][w].pay(z,5,persona='ask' in FL);return dict(payee=(len(x['pt'][1]),x['pt'][1][:16]==f['pt'][1][:16]))
def try_number(w,sd): W,A,B,C,Z,b,c=base(sd);f=A.pay(b,5,lent=bool(w));W.pool.append((W.c.t,A.form(f['P'],2,tr=b'1'*(w and 'trlent' in FL))));return dict(pool=W.view())
def flipback(w,sd):
    W,A,B,C,Z,b,c=base(sd);W.mine([Z.pay(A.issue(),50,dep=60,q=1)],n=2);n=[o for o in W.c.sync(A.A).values() if o['v']==50];A.pay(b,5,ins=n);old=W.c;W.fork(2);x=A.pay([b,c][w],5);W.mine([],old,3);A.re(x['P']);return dict(pool=W.view())
def burn(w,sd):   # four refusals of an opening, then the fifth try, or a new payee on the freed input
    W,A,B,C,Z,b,c=base(sd);d=B.issue()
    for _ in range(4): y=A.pay(d,5,debt=9)
    y['P']['stop']=True;A.pay([d,C.issue()][w],5,debt=9);return dict(pool=W.view())
def fork_parent(w,sd): W,A,B,C,Z,b,c=base(sd);A.pay([b,c][w],5);y=A.pay([b,c][w],5);W.mine([y],n=2);x=A.pay(b,5);W.fork(2);A.re(x['P']);return dict(pool=W.view())
def void_then_pay(w,sd): W,A,B,C,Z,b,c=base(sd);A.pay(b,5,debt=9);W.mine([A.pay(None,0,debt=9)],n=2);A.pay([b,c][w],5,debt=9);return dict(pool=W.view())
def loan_fork(w,sd): W,A,B,C,Z,b,c=base(sd);W.mine([A.pay(c,5,lent=True)],n=2);x=A.pay(b,5,lent=bool(w));W.fork(2);A.re(x['P']);return dict(pool=W.view())
def loan_acct(w,sd): W,A,B,C,Z,b,c=base(sd);W.mine([[A,B][w].pay(Z.issue(),5,lent=True)],n=2);x=A.pay(b,5,lent=True,debt=9);W.fork(2);A.re(x['P']);A.pay(b,5,debt=9);return dict(pool=W.view())
def loan_fee(w,sd): W,A,B,C,Z,b,c=base(sd);y=A.pay(c,5,lent=True);y2=A.re(y['P'],2);W.mine([y],n=2);x=A.pay(b,5,lent=bool(w));W.fork(2,[y2]);A.re(x['P']);return dict(pool=W.view())
def fat_named(w,sd): W,A,B,C,Z,b,c=base(sd);d=B.issue();y=A.pay(d,5,debt=9);y['P']['stop']=True;W.mine([A.pay([d,C.issue()][w],5)],n=2);A.pay(d,5,debt=9);return dict(pool=W.view())
def unsent(w,sd):
    W,A,B,C,Z,b,c=base(sd)
    for _ in range(2): A.plan([b,c][w],5,None,False,0,0,None,W.c.anc[W.c.t-1],False,None)['stop']=True
    f=A.pay(b,5);return dict(pool=W.view(),i=f['P']['i'])
def refuse_next(w,sd): W,A,B,C,Z,b,c=base(sd);d=Z.issue();W.mine([B.pay(d,5)],n=5);A.pay(b,5)['P']['stop']=True;[A,B][w].pay([c,d][w],5);W.mine(n=14);[A,B][w].pay([c,d][w],5);return dict(pool=W.view())
def loan_lock(w,sd): # a stopped loan shows and freezes two notes, a home plan one; later picks run dry
    W,A,B,C,Z,b,c=base(sd,3);W.mine([A.pay(c,5,lent=True)],n=2);A.pay(b,5,lent=bool(w))['P']['stop']=True;W.mine(n=2);A.pay(Z.issue(),5);A.pay(Z.issue(),5);return dict(pool=W.view())
def retry_young(w,sd): W,A,B,C,Z,b,c=base(sd);W.mine([A.pay(c,5,lent=True)],n=2);A.pay(b,5,lent=bool(w),debt=9);A.pay(b,5,lent=bool(w),debt=9);return dict(pool=W.view())
def retry_final(w,sd): W,A,B,C,Z,b,c=base(sd);W.mine([A.pay(c,5,lent=True)],n=FIN+2);x=A.pay(b,5,lent=bool(w),debt=9);A.pay(b,5,lent=bool(w),debt=9);return dict(pool=W.view(),waslent=x['P']['lent']==bool(w))
def add_hold(w,sd): W,A,B,C,Z,b,c=base(sd,3);d=Z.issue();W.mine([B.pay(d,5),A.pay(c,5)],n=FIN+2);W.mine([Z.pay(A.issue(),500,dep=600,q=1),Z.pay(A.issue(),400,dep=600,q=1)],n=FIN+2);[A,B][w].pay([c,d][w],5);A.pay(b,5,debt=9);A.pay(b,5,debt=9);return dict(pool=W.view())
def two_in(w,sd): W,A,B,C,Z,b,c=base(sd,6);d=Z.issue();W.mine([B.pay(d,5)],n=FIN+1);A.pay(b,150,debt=9);W.mine([[A,B][w].pay([c,d][w],5)],n=FIN+2);A.pay(b,150,debt=9);return dict(pool=W.view())
def twice(w,sd): W,A,B,C,Z,b,c=base(sd,6);d=Z.issue();W.mine([B.pay(d,5)],n=FIN+1);A.pay(b,5,debt=9);W.mine([[A,B][w].pay([c,d][w],5)],n=FIN+2);A.pay(b,5,debt=9);A.pay(b,5,debt=9);return dict(pool=W.view())
def small(w,sd): W,A,B,C,Z,b,c=base(sd,6);d=Z.issue();W.mine([B.pay(d,5),A.pay(c,85)],n=FIN+2);[A,B][w].pay([c,d][w],5);return dict(chain=A.pay(b,150)['n'])
def dead_roots(w,sd): W,A,B,C,Z,b,c=base(sd,6);x=A.pay(b,5,lent=bool(w));x['P']['stop']=True;A.pay(b,5);W.fork(2);W.mine();A.pay(b,5);return dict(pool=W.view())
def pass_count(w,sd): W,A,B,C,Z,b,c=base(sd,7);[A.pay(Z.issue(),5) for _ in range(4)];[A,B][w].pay(Z.issue(),5);k=sum(not A.mined(p,W.c) for p in A.P);return dict(server=(k+3)//4)
def retry_fork(w,sd): W,A,B,C,Z,b,c=base(sd,6);A.pay([b,c][w],5);A.pay(b,5,debt=9)['P']['stop']=True;W.fork(2);W.mine();A.pay(b,5,debt=9);return dict(pool=W.view())
def retry_fork_fat(w,sd): W,A,B,C,Z,b,c=base(sd,6);d=B.issue();A.pay(d,5,debt=9)['P']['stop']=True;W.fork(2);W.mine([A.pay([d,C.issue()][w],5)],n=2);A.pay(d,5,debt=9);return dict(pool=W.view())
def barred(w,sd): # two cancelled, unnamed; past life; next debt
    W,A,B,C,Z,b,c=base(sd,6)
    for _ in range(2): A.pay(b,5)['P']['stop']=True
    W.mine(n=16);A.pay([b,c][w],5);return dict(pool=W.view())
def coll(w,sd): # relisted strings: same account on a word / stranger; count equal labels
    W,A,B,C,Z,b,c=base(sd,6);n=0
    for _ in range(3): x=Z.issue();f=A.pay(x,5);W.mine([f],n=FIN+2);g_=[A,B][w].pay(x,5,persona=not w);W.mine([g_],n=FIN+2);n+=lab(f)==lab(g_)
    return n
R_=lambda:'rows' in FL
def w_next(w,sd):
    W,A,B,C,Z,b,c=base(sd,6)
    if w: wipe(A,W,R_())
    W.mine(n=40);A.pay(b,5);return dict(pool=W.view())
def w_two(w,sd): # Z is paid on two channels; one seed wiped, or only one of two
    W,A,B,C,Z,b,c=base(sd,6);x,y=Z.issue(),Z.issue();X=[A,B][w];W.mine([A.pay(x,5)],n=FIN+2);W.mine([X.pay(y,5)],n=FIN+2);wipe(A,W,R_());f=A.pay(x,5);W.mine([f],n=FIN+2);return dict(payee=(len(lab(f)),len(lab(X.pay(y,5)))))
def w_held(w,sd): W,A,B,C,Z,b,c=base(sd,6);A.pay(b,5);wipe(A,W,R_());A.pay([b,c][w],5);return dict(pool=W.view())
def w_heldfat(w,sd): W,A,B,C,Z,b,c=base(sd,6);d=B.issue();A.pay(d,5);wipe(A,W,R_());A.pay([d,C.issue()][w],5);return dict(pool=W.view())
def w_four(w,sd):
    W,A,B,C,Z,b,c=base(sd,6)
    for _ in range(4):
        if w: o=set(A.shown);wipe(A,W,R_());A.shown|=o
        f=A.pay(b,5)
        if type(f) is str: return dict(payee=f)
        W.mine([f],n=FIN+2)
    return dict(payee='paid')
def w_sweep(w,sd): W,A,B,C,Z,b,c=base(sd,2);x,y=A.issue(),[A,B][w].issue();W.mine([Z.pay(x,50,dep=60,q=1),Z.pay(y,50,dep=60,q=1)],n=FIN+2);wipe(A,W,True);N=[o for o in W.c.sync(A.A).values() if W.c.live(o) and o['v']>=V0];return dict(inputs=len(N),restore_epochs=sorted(born(W.c,o)//8 for o in N))
def clone(w,sd):
    W,A,B,C,Z,b,c=base(sd,6);P0=list(A.P);f=A.pay(b,5);A.P[:]=P0;A.pay(c,5);W.pool.pop();g_=A.pay([b,c][w],6);W.mine([f,g_]);return dict(chain_tag=f['pt'][1][:6]==g_['pt'][1][:6],r=f['pt'][0][:12]==g_['pt'][0][:12],pad=f['pt'][1][9:]==g_['pt'][1][9:])
def small_change(w,sd): W,A,B,C,Z,b,c=base(sd);P=[A,B][w];o=min([o for o in W.c.sync(P.A).values() if W.c.live(o) and o['v']>9],key=lambda o:o['v']);W.mine([P.pay(Z.issue(),o['v']-4,ins=[o])],n=FIN+2);A.pay(b,vals(A,W.c)[-1]+8);return dict(pool=W.view())
def two_in_held(w,sd): W,A,B,C,Z,b,c=base(sd);x=[A,B][w].pay(Z.issue(),1);V=vals(A,W.c);A.pay(b,V[-1]+3,debt=9);W.mine([x],n=FIN+2);A.pay(b,V[-1]+3,debt=9);return dict(pool=W.view())
def small_change_retry(w,sd): W,A,B,C,Z,b,c=base(sd);P=[A,B][w];o=min([o for o in W.c.sync(P.A).values() if W.c.live(o) and o['v']>9],key=lambda o:o['v']);W.mine([P.pay(Z.issue(),o['v']-4,ins=[o])],n=FIN+2);A.pay(b,50,debt=9);A.pay(b,50,debt=9);return dict(pool=W.view())
def selfinh(w,sd):
    W,A,B,C,Z,b,c=base(sd);p=A.pay(b,5,debt=9);p['P']['stop']=True;W.mine([p],n=FIN+2);q=A.pay(b,5,debt=9,lent=bool(w),ins=[o for o in W.c.sync(A.A).values() if o['a']==p['a'] and o['j']==0])
    if type(q) is dict: W.mine([q]);return dict(twice=w+1)
    return dict(twice=0)
def selfinh_home(w,sd):      # p mined, a home send on its change, then p is named
    W,A,B,C,Z,b,c=base(sd);p=A.pay(b,5,debt=9);W.mine([p],n=FIN+2);W.mine([A.pay(c,5)],n=FIN+2);q=A.pay(b,5,debt=9,lent=bool(w));return dict(twice=(w+1)*(type(q) is dict))
def second_account(w,sd): W,A,B,C,Z,b,c=base(sd);z=Z.issue();W.mine([[A,C][w].pay(z,5)],n=FIN+2);B.pay(z,5);return dict(pool=W.view())
def clk(kind):
    def f_(w,sd):
        W,A,B,C,Z,b,c=base(sd);W.mine(n=9+sd%GD);A.ph=[1,3][w];d=B.issue()
        if kind=='calm': A.pay(b,5);return dict(pool=W.view())
        if kind=='wait':
            W.mine([A.pay(d,5)])
            for _ in range(12):
                if type(A.pay(d,5)) is dict: break
                W.mine()
            return dict(pool=W.view())
        if kind=='die':
            f=A.pay(b,5)
            for _ in range(9): W.mine();A.re(f['P'])
            return dict(pool=W.view())
        if kind=='tick':
            a=A.issue();W.mine([Z.pay(a,5,dep=20,q=1)]);t0=W.c.t
            while A.kt()<t0: W.mine()
            return dict(payer=W.c.t-t0)
    return f_
def loanfin(depth,age):
    def f_(w,sd):      # opening aged 'age' blocks off the loan's ancestry; the borrower forks 'depth' and mines the loan alone
        W,A,B,C,Z,b,c=base(sd);d=B.issue();n=[o for o in W.c.sync(A.A).values() if W.c.live(o)];W.mine([A.pay(d,5,ins=n[:1])],n=age);x=A.pay(d,5,lent=True,ins=n[1:2])
        if type(x) is str or not x['P']['lent']: return dict(hidden=0,home=w+1)
        W.fork(depth);f=borrow(W,x['P'],W.c)
        if not f: return dict(hidden=0,home=0)
        W.mine([f]);return dict(hidden=(w+1)*all(o['a']!=f['a'] for o in W.c.sync(B.A).values()),home=0)
    return f_
def pinh(w,sd):      # p on a gift, forked out, dead by its roots; a LOAN r reuses its number on 'final'; q names p on r's change; the old branch returns
    W,A,B,C,Z,b,c=base(sd,6);W.mine([Z.pay(A.issue(),50,dep=60,q=1)],n=2);n=[o for o in W.c.sync(A.A).values() if o['v']==50];p=A.pay(b,5,debt=9,ins=n);p2=A.pay(b,5);old=W.c;p['P']['stop']=p['P']['er']=True;F.LIFE=39
    try:
        W.fork(2);W.mine(n=FIN);p2['P']['lm']=99;r=A.pay(b,5,lent=True)
        if type(r) is str or not r['P']['lent'] or r['P']['i']!=p['P']['i']: return dict(twice=0,setup=w+1)
        W.mine([r],n=2);ch=[o for o in W.c.sync(A.A).values() if o['a']==r['a'] and o['j']==0];q=A.pay(c,5,debt=9,ins=ch)
        if type(q) is str: return dict(twice=0,setup=0)
        q['P']['lm']=99;L=W.c.t;W.mine([p],old);W.mine([borrow(W,r['P'],W.c)],n=L-old.t);f=A.form(q['P'],1)
        if type(f) is dict and post(W.c,[f]): W.mine([f]);return dict(twice=w+1,setup=0)
        return dict(twice=0,setup=0)
    finally: F.LIFE=9
def minh(w,sd):      # a HOME thin plan inherits 'fat mined' from a loan that read it as final; deep fork
    W,A,B,C,Z,b,c=base(sd,6);d=B.issue();n=[o for o in W.c.sync(A.A).values() if W.c.live(o)];old=W.c;W.mine([A.pay(d,5,ins=n[:1])],n=FIN+1);r=A.pay(d,5,lent=True,ins=n[1:2]);W.mine([r],n=2);q=A.pay(d,5,ins=[o for o in W.c.sync(A.A).values() if o['a']==r['a'] and o['j']==0]);L=W.c.t
    W.mine([borrow(W,r['P'],old)],old,L-old.t+1);f=A.form(q['P'],1)
    if type(f) is dict and post(W.c,[f]): W.mine([f]);return dict(hidden=(w+1)*all(o['a']!=f['a'] for o in W.c.sync(B.A).values()))
    return dict(hidden=0)
def val_cnt(w,sd):      # value picks: X (final) took A's largest note or B's; a refused request shows its count of inputs
    W,A,B,C,Z,b,c=base(sd);a=[A.issue(),B.issue()];W.mine([Z.pay(x,300,dep=400,q=1) for x in a],n=FIN+1);W.mine([[A,B][w].pay(Z.issue(),290)],n=FIN+2);A.pay(b,150,debt=9);A.pay(b,150,debt=9);return dict(pool=W.view())
def two_named(w,sd):      # p's input goes to an unnamed send past life; retries gather inputs
    W,A,B,C,Z,b,c=base(sd,3);d=Z.issue();W.mine([B.pay(d,5)],n=FIN+1);A.pay(b,5,debt=9)['P']['stop']=True;W.mine(n=16);[A,B][w].pay([c,d][w],150);A.pay(b,5,debt=9);return dict(pool=W.view())
def young_fin(w,sd):      # calm: own change young or final at the next send
    W,A,B,C,Z,b,c=base(sd);d=Z.issue();W.mine([B.pay(d,5)],n=FIN+1);W.mine([[A,B][w].pay([c,d][w],5)],n=2);A.pay(b,150);return dict(pool=W.view())
def dust_n(w,sd): W,A,B,C,Z,b,c=base(sd);a=[A,C][w].issue();W.mine([Z.pay(a,300,dep=400,q=1)],n=FIN+1);A.pay(b,250);return dict(pool=W.view())
def fork_near_final(w,sd): W,A,B,C,Z,b,c=base(sd);d=Z.issue();W.mine([[A,B][w].pay(d,5)],n=FIN);x=A.pay(b,5);W.fork(FIN-1);A.re(x['P']);return dict(pool=W.view())
def pr(z):
    n,x=z;fn=PA[n];d=collections.Counter();ex=''
    try:
        for sd in range(24 if n=='persona' else 8):
            v=[]
            for w in(0,1): on(x);v.append(fn(w,sd))
            for k in v[0]:
                d[k]+=v[0][k]!=v[1][k]
                if v[0][k]!=v[1][k] and not ex: ex=str(next(((a,b) for a,b in zip(*[y[k] for y in v]) if a!=b),0) if type(v[0][k]) is list else [y[k] for y in v])
        return '%s [%s] %s %s'%(n,x,' '.join('%s:%s'%(k,'same' if not c else 'DIFF%d'%c) for k,c in d.items()),ex[:130])
    except Exception as e: return '%s [%s] ERR %r'%(n,x,repr(e)[:90])
PA={n:globals()[n] for n in 'dead_roots small two_in twice add_hold who hold_open hold_g eight thinfat fat_named refuse_thrice unsent cancel cancel_big dep_stop flipback refuse_next age lend_q lent_bit loan_fork loan_acct loan_fee loan_lock retry_young retry_final spoil burn fork_parent void_then_pay try_number persona pass_count post_own retry_fork retry_fork_fat barred w_next w_two w_held w_heldfat w_four w_sweep clone val_cnt two_named young_fin dust_n fork_near_final pinh minh small_change two_in_held small_change_retry selfinh selfinh_home second_account'.split()}
PA.update(orphan=orphan(0),orphan_lent=orphan(1),real_input=real_input(0),real_input_lent=real_input(1),change_fork=change_fork(0),change_fee=change_fork(1),lag_hit=lag('hit'),lag_copy=lag('copy'),**{'clk_'+k:clk(k) for k in('calm','wait','die','tick')},loan_young=loanfin(2,2),loan_fin_shallow=loanfin(FIN-1,FIN+1),loan_fin_edge=loanfin(FIN,FIN),loan_fin_deep=loanfin(FIN+2,FIN+1))
if __name__=='__main__':
    with mp.Pool(NP) as pl:
        R=pl.map(pr,[(n,'') for n in PA]);print(*R,sep='\n');print(len(R),'pairs,',sum('DIFF' not in x and ' ERR ' not in x for x in R),'alike')
        print('with one rule cut or one option set');print(*pl.map(pr,[x.split(':') for x in 'pinh:pinh selfinh:selfinh loan_young:loanpath loan_fin_deep:nofinal try_number:trlent w_four:reuse0 persona:ask w_next:rows w_two:rows w_four:rows clk_wait:grid clk_tick:grid'.split()]),sep='\n')
    on('');print('equal labels on a relisted string, same account and stranger:',[sum(coll(w,sd) for sd in range(16)) for w in(0,1)],'of 48')
