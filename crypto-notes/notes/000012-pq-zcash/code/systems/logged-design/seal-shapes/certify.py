#!/usr/bin/env python3
# certify.py: checks every line of seal_shapes.txt with rounds.py: room for the table, derived words, least bits over all rounds
# One round of each inner level is budgeted at the target of 133 bits, so a printed 133.00 means that every round meets the target.
import os; from rounds import *
lam=133;worst=[]
for ln in open(os.path.dirname(os.path.abspath(__file__))+'/../../../shared/logged-design/seal_shapes.txt'):
    a=list(map(int,ln.split(',')));cells=50*a[0];b=min(steps(lam).values())
    for i in range(a[3]):
        w,nco,t,gq,gf,p,t3,_,lk,lm,H,gz,D,aa,A,r=a[4+16*i:20+16*i];n=nco<<lk;assert 4*w*(H<<lm)>=cells
        if i+1==a[3]: x=last(lam,w,lm,H,n,t,gq,gf,D);assert (x['p'],x['gz'],x['A'],x['r'])==(p,gz,A,r)
        else: x=inner(lam,w,lm,H,n,t,gq,gf,t3,gz);assert (x['tau'],x['D'],x['a'],x['A'],x['j'])==(p,D,aa,A,r);cells=x['N1']
        b=min(b,*x['bits'].values())
    assert b+1e-8>=lam;worst.append(b);print('calls',a[0],'levels',a[3],'least bits %.2f'%(int(100*b+1e-6)/100))
print('shapes',len(worst),'least bits %.2f'%(int(100*min(worst)+1e-6)/100))
