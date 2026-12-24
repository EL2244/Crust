#!/usr/bin/env python3
# Evaluates the bound of Theorem E for set W, with ideal values for the hash.
# Most output lines name a set, changes to it, a load, a variant and options. They then give log2 q at which the bound
# reaches 1/2, 2^-10 and 2^-20, and log2 of its least value ("floor"), each for the hash bounds R, Y, M and M2 (called D in the code).
# W134 is set W. The changes d and om are the bits of a digest and of cm.
# Variants: key is the searched variant, read the read variant, and pins the ledger with pins.
# Options: K gives part (a) of the theorem, and KL part (b) without epsilon_u.
# Loads: caps is the fullest chain, time is forty years, u64 and u512 charge more units for a step, and s28 gives each transaction its own block proof.
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/ledger-readings'))
import flat_bound as B
from flat_bound import *
def steps(a): B.STEPS=a[0];r=a[1](a[2]);B.STEPS=1;return '%d steps a query: %s'%(a[0],r)
def sums(a): nm,rt,x,p=a;return J_(['sum at the fixed choice',nm,rt,x,[round(total(SETS[nm],63,LOADS['caps'],r,rt,'KL',fix=(P(x)*SETS[nm]['ep'][6],*p)),3) for r in RD]])
def luck(a):   # the main term over q^2 times the round error, and its share of the bound with kappa, at the best parameters for q = 2^x
    nm,rt,x=a;S=SETS[nm];L=LOADS['caps'];eh=max(v*P(-k) for v,k in zip(S['ep'],S['b']));o=[]
    for r in RD:
        v,p=opt(S,x,L,r,rt,'KL');g={};eng(S,x,L,r,p,rt,'KL',log_=g);m=1.002*1.0274*g['main']/p[1];k=rest(S,x,L,r,rt,'KL');o.append((round(m/P(2*x)/eh,1),round((m+k[0])/(v+sum(k)),2)))
    return J_(['main/q2e and share at the best choice',nm,rt,x,*o])
if __name__=='__main__':
    W=SETS['W134']
    A,AB=(('key','K'),('read','K')),(('key','KL'),('read','KL'))
    F=(.7,.005,.2,4,.25,.5,15,80,4)   # the choice of Section S13, in the order of flat_bound.opt
    print('ground errors',[round(b-lg(e),2) for e,b in zip(W['ep'],W['b'])],'body, calls, lanes',[size(W,be) for be in(17,21,29)])
    print('classical L, L at 2^-20',classical(W)[:2],'base',classical(SETS['base'])[:2])
    print('classical L by cm',[(o,classical(dict(W,om=8*o))[0]) for o in(57,58,59,61)],'by digests',[(d,classical(dict(W,d=8*d))[0]) for d in(54,56,57)])
    print('Lev on Y',r1(lev(W,63,LOADS['caps'],'Y','')),flush=True)
    show([(fix,('W134',{},63,'caps','key','KL',(P(116)*W['ep'][6],*F))),(sums,('W134','key',116,F)),(sums,('W134','read',116,F)),(luck,('W134','key',63.3))]
      +[(row,('W134',{},'caps',*u)) for u in A+AB+(('pins','K'),)]
      +[(row,(nm,v,ld,*u)) for nm,v,ld in(('W134',{},'time'),('W134',dict(d=456),'caps'),('middle',dict(d=472,om=480),'caps')) for u in AB]
      +[(row,('W134',{},ld,*u)) for ld in('u64','u512','s28') for u in AB]
      +[(steps,(3,row,('W134',{},'caps',*u))) for u in AB]
      +[(mix,('W134',{},60,*u)) for u in AB]
      +[(lay,('W134',v,*u)) for v,u in(({},('key','K',None)),({},('key','KL',None)),({},('pins','K',None)),({},('pins','K',1)),(dict(look=P(33)),('pins','K',1)))])
