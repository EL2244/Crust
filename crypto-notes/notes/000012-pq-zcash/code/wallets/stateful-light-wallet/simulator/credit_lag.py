# blocks from mining to credit at three session spacings (one step is 16 blocks)
from scenes import *
HO=lambda s,ad,m,v=20:W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=v,off=False,ad=ad)[0]
P.E=256;P.lag=32;P.fin=6
for gap in (24,72,128):
    L=[];bar=0
    for ph in range(0,gap,max(gap//6,1)):
        W.setR(b=1,lagT=1,TR=64,G=16,day=72); s=S(ph,warm=2); A,B=s.w; xs=[B.issue() for _ in range(4)]; born={}; sh={}; rd={}; m=0
        while s.tip.l<5*P.E:
            fs=[]
            if s.tip.l%19==7 and s.tip.l<3*P.E+40: fs=[HO(s,xs[m%4],m//4)]; m+=1; born[fs[0].pairs[0][0]]=s.tip.l+1
            s.mine(fs)
            if s.tip.l%gap==ph:
                s.sync(B)
                for c in born:
                    if c in B.notes:
                        rd.setdefault(c,s.tip.l)
                        if B.clean(B.notes[c][0],(born[c]-1)//P.E): sh.setdefault(c,s.tip.l)
        L+=[sh.get(c,9999)-born[c] for c in born]; bar+=sum(sh.get(c)!=rd.get(c) for c in born)
    print('a session each',16*gap,'blocks:',len(L),'notes, mean lag',16*sum(L)//len(L),'max',16*max(L),'(%.2f E); barred at first read'%(max(L)/P.E),bar,'; over 1 E',sum(x>P.E for x in L),flush=True)
