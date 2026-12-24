# The run-time comb on four lanes: a chain of doublings in the slope plane, four tables and column sums, then Horner's rule.
import random
from kit import *
# ---------------------------------------------------------------- the layout, as data
RUN=(95,96,96); COLS=24
TABLE=['D']+['A']*7                      # one doubling, seven additions, in each of four lanes
L1=[(0,1),(0,1),(2,3),(2,3)]             # lane l of a level-1 record adds the entries of table lanes L1[l]
L2=[(l%2,l%2+2) for l in range(4)]       # lane l of a level-2 record adds lanes L2[l] of a level-1 record
HORNER=['D']*4+['A']
def simulate():
    "whole operation with points as integers mod an odd prime n: k'P must come out; returns the counts"
    n=2**384-2**128-2**96+2**32-1        # any odd modulus does for the integer check
    k=random.randrange(1,2**384,2); s=(k>>1)+2**383; dig=[1 if s>>i&1 else -1 for i in range(384)]
    assert sum(d<<i for i,d in enumerate(dig))==k
    d=lambda j,c: sum(dig[96*j+4*c+b]<<b for b in range(4))
    P=random.randrange(1,n); D=A=0
    # window of the state: (v, 2v, 4v), it describes the middle one; the entry holds one doubling
    mid=2*P%n; D+=1; saved=[P]
    for r in RUN:
        for _ in range(r): mid=2*mid%n; D+=1
        saved.append(mid)
    assert saved==[pow(2,96*j,n)*P%n for j in range(4)] and D==288==1+287
    tab=[{2*i+1:(2*i+1)*q%n for i in range(8)} for q in saved]; assert len(TABLE)==8 and TABLE.count('A')==7
    T=lambda j,v:(tab[j][v] if v>0 else -tab[j][-v])%n
    rec1=[]; 
    for i in range(12):
        col=[2*i,2*i+1,2*i,2*i+1]
        rec1.append([(T(L1[l][0],d(L1[l][0],col[l]))+T(L1[l][1],d(L1[l][1],col[l])))%n for l in range(4)]); A+=4
    rec2=[]
    for i in range(6):
        a,b=rec1[2*i],rec1[2*i+1]; r=[]
        for l in range(4): src=(a,b)[l//2]; r.append((src[L2[l][0]]+src[L2[l][1]])%n); A+=1
        rec2.append(r)
    colsum=[rec2[c//4][c%4] for c in range(24)]
    assert all(colsum[c]==sum(d(j,c)*saved[j] for j in range(4))%n for c in range(24))
    assert A==72==48+24
    acc=colsum[23]; hd=ha=0
    for c in range(22,-1,-1):
        for o in HORNER:
            if o=='D': acc=2*acc%n; hd+=1
            else: acc=(acc+colsum[c])%n; ha+=1
    assert acc==k*P%n and (hd,ha)==(92,23)
    assert D+hd==380==4*95 and A+ha==95
    return True
for _ in range(20): simulate()
# ---------------------------------------------------------------- drawing
s=SVG(540,640,"Run-time comb: a chain of 288 doublings in the slope plane yields four bases, their digits form 24 columns, and a short chain combines the column sums.")
s.title("Run-time comb for variable-base\nmultiplication in four lanes","P-384, four bases. Each cell is a four-bit signed digit.")
O,B,V,GR=P['orange'],P['blue'],P['vermil'],P['g3']
xr,x0,c,y0,dy=40,150,15,168,62; HC=9
X=lambda col:x0+(23-col)*c
s.text(24,y0-42,"288 doublings\nin the slope plane",size=16,color="#b87d00",bold=True,lh=1.15)
s.rect(xr-4,y0+11,8,3*dy,fill=O)
yS=y0+3*dy+22+66; yC=yS+22+74
s.rect(X(HC)-3,y0-8,c+4,yS+28-(y0-8),fill=P['blueWash'])
for j,t in enumerate(("P","2^{96}P","2^{192}P","2^{288}P")):
    y=y0+j*dy; s.line(xr,y+11,x0-6,y+11,color=P['g2'],w=1.2); s.dot(xr,y+11,r=5)
    s.math(xr+16,y+4,t,size=18)
    for col in range(COLS): s.rect(X(col),y,c-2,22,fill=B if col==HC else P['g4'])
for j in range(4): s.line(X(HC)+c/2-1,y0+j*dy+24,X(HC)+c/2-1,(y0+(j+1)*dy-2) if j<3 else yS-4,color=B,w=1.4,arrow=(j==3))
s.text(516,y0-14,"one table per base",size=15.5,color=P['sub'],anchor="end")
s.text(X(HC)-10,yS-22,"24 sums: 72 additions in parallel",size=16,color=B,bold=True,anchor="end")
for col in range(COLS): s.rect(X(col),yS,c-2,22,fill=B)
s.text(x0-10,yS+17,"column sums",size=16,color=B,anchor="end")
s.math(X(HC)+c+8,yS-20,"S_c",size=19,color=B)
s.rect(X(23)+c/2-1,yC-4,23*c,8,fill=GR)
for col in range(COLS):
    xx=X(col)+c/2-1; s.line(xx,yS+25,xx,yC-10,color=P['line'],w=1)
    if col<23: s.rect(xx-2,yC-9,4,18,fill=V)
s.dot(X(23)+c/2-1,yC,r=4.5,color=B)
s.text(x0-10,yC+5,"chain",size=16,color=P['sub'],anchor="end")
s.text(x0,yC+36,"92 doublings",size=16,color=P['sub'],bold=True); s.text(x0+116,yC+36,"23 additions",size=16,color=V,bold=True)
s.line(x0+226,yC+31,x0+322,yC+31,color=P['g2'],w=1.3,arrow=True); s.math(516,yC+37,"[k]P",size=19,anchor="end")
s.h=yC+56
s.save("04-split")
