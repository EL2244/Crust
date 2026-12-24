# hops.py: the undetectability (UD) hops of Theorem 1 at toy widths. On the same random draws, each side of a hop must give the public values of its hybrid.
from games import *
def hyb(s,P,top,draw,ud=None):
    # chains with a < top start from a uniform x_max(top,a+1); with ud=(p,real) those with a < p take x_p from the oracle
    ch=set();col=set()
    def ev(T,M): col.add(T);return s.Th(P,T,M)
    def plant(l,al,i,a,M,V):
        p0=W-1 if a>=W-2 else max(top,a+1)
        if ud and a<ud[0]:
            T=(1,l,al,i,ud[0]);ch.add(T);return ud[0],(s.F(P,T,draw((l,al,i,ud[0]+1))) if ud[1] else draw((l,al,i,ud[0])))
        return p0,draw((l,al,i,p0))
    tb=s.table(lambda T:draw(T),ev,plant);assert not ch&col;return pubview(tb)
bad=0
for r in range(600):
    H=Fn(('u',r));s=Sch(H,4,6,4,0);draw=lambda T:H('c',T)%64;k=lambda t:({a:b for a,b in t[0].items()},t[2],t[3])
    for p in(2,1): bad+=k(hyb(s,7,p+1,draw))!=k(hyb(s,7,p+1,draw,(p,1)));bad+=k(hyb(s,7,p,draw))!=k(hyb(s,7,p+1,draw,(p,0)))
print('UD hops: mismatches',bad,'of 2400')
