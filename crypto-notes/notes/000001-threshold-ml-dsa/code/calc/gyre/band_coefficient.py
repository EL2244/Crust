"""One coefficient of band opening, over all its values: both directions of the bijection with stock passes (Lemma 2 of proofs/band-opening.md),
the size of the band (step 2 of Lemma 3), and that a coefficient outside the band has one verdict under each mask tried.

Run: python3 band_coefficient.py (needs numpy; about four minutes)
The verdict is that of A.9 in specs/gyre.md. All q values of w, xi, psi and psi' are run, but only a few values of the rest:
four offsets, two digits u, three values of c s1 or c s2, five of c t0 and three masks. Each check has a control with one rule changed.
"""
import sys
import numpy as np
q=8380417; b=196; g2=261888; F=261880; W=32768; Wp=8192; Y=523776
def dec(w):
    r0=w%523776; r0=np.where(r0>261888,r0-523776,r0); hi=(w-r0)//523776; top=(w-r0)==q-1
    return np.where(top,0,hi),np.where(top,r0-1,r0)
def verdict(o,w1,e,x,margin=16*b,zero=1):
    r=(x+w1)//16-F; ok=(o+margin<=x)&(x<o+q-margin)&(np.abs(r)<g2-b)
    h=(r+e>g2)|(r+e<np.where((w1==0)&(zero==1),-g2,-g2+1)); return np.where(ok,h.astype(int),-1),r
def low(offsets,digits,**rule):
  w=np.arange(q,dtype=np.int64); ahead=back=0
  for o in offsets:
    for u in digits:
      x=(16*(w+F)+u)%q; X=o+(x-o)%q; w1=(u-X)%16
      for s in (-196,0,196):
        P=(x-16*s)%q; hi,lo=dec((w-s)%q); h0,_=dec(w)
        for e in (-200704,-197,-196,197,198):
          v,r=verdict(o,w1,e,P,**rule); acc=v>=0
          hh,_=dec((w-s+e)%q)
          ahead+=int(np.sum(acc&((hi!=w1)|(h0!=w1)|(lo!=r)|((hh!=hi).astype(int)!=v))))
        # backward: a stock pass that fits finds the same w1 and P
        P2=(16*(lo+F)+u-hi)%q; v2,_=verdict(o,hi,0,P2,**rule); fit=(v2>=0)&(np.abs(lo)<g2-b)
        back+=int(np.sum(fit&((P2!=P)|(hi!=w1))))
  return ahead,back
true,bare,flat=low((0,-112,-129,-255),(0,15)),low((0,-255),(0,),margin=0),low((0,),(0,15),zero=0)
print("low part, forward and backward failures: %d, %d; with no margin of 16 beta %d, %d; with no term for w1 = 0 %d, %d"%(*true,*bare,*flat))
x=np.arange(q,dtype=np.int64); ins=lambda y,m=8*b:(m<=y)&(y<q-m)
def response(margin=8*b,wrap=False):
  ahead=back=0; t=np.arange(2**23,dtype=np.int64); y,l=t//8-2**19+1,t%8      # all pairs of a stock nonce and three low bits
  for s in (-196,0,196):
    p=(x+8*s)%q; z=p//8-Y; ahead+=int(np.sum(ins(p,margin)&((z!=x//8-Y+s)|(np.abs(z)>=2**19-b))))
    p=8*(y+s+Y)+l; fit=ins(p%q if wrap else p,margin)&(np.abs(y+s)<2**19-b); xi=(p-8*s)%q; back+=int(np.sum(fit&((xi//8-Y!=y)|(xi%8!=l))))
  return ahead,back
z=[response(),response(margin=0),response(wrap=True)]
print("response, forward and backward failures: %d, %d; with no margin of 8 beta %d, %d; with the fit read modulo q %d, %d"%(*z[0],*z[1],*z[2]))
print("accepted z lies in [%d, %d]"%(8*b//8-Y,(q-8*b-1)//8-Y))
def sizes(width):
  worst=0;least=q;mono=0
  for o in (0,-128,-255):
    for w1 in (0,1,15):
      for e in (-200704,-197,0,198,200704):
        a,_=verdict(o,np.int64(w1),e,x-16*(width-1)); c,_=verdict(o,np.int64(w1),e,x); dcd=(a==c)&(c>=0)
        n=q-int(dcd.sum()); worst=max(worst,n); least=min(least,n)
        for m in (1,4096,8190):
          t,_=verdict(o,np.int64(w1),e,x-16*m); mono+=int(np.sum(dcd&(t!=c)))
  return worst,least,mono
worst,least,mono=sizes(Wp); half=sizes(Wp//2)[2]; band=q-int((ins(x-8*(W-1))&ins(x)).sum())
print("band of the low part: most %d, bound %d, least %d; verdicts outside the band that a mask changes %d, with windows half as wide %d"%(worst,32*(Wp-1)+6416,least,mono,half))
print("band of z %d, formula %d"%(band,8*(W-1)+3136))
good=sum(true)+sum(z[0])+mono==0 and min(*bare,flat[0],*z[1],z[2][1],half)>0 and worst<=32*(Wp-1)+6416 and band==8*(W-1)+3136
print("ok   no check fails, and each control does" if good else "FAIL a check or a control")
sys.exit(0 if good else 1)
