# aes_rows.py par.json out : the relation itself in circuit rows: a box = 8 conjugate words of y, one row x(y^128 + Y y^2) = sqrt x + Y y
import sys,os;src=open(os.path.dirname(os.path.abspath(__file__))+'/generator.py').read();sys.argv=[0,sys.argv[1],'1',sys.argv[2]];exec(src[:src.index('class R:')])
LC=[0x05,0x09,0xf9,0x25,0xf4,0x01,0xb5,0x8f];used=[u for u in range(ng) if x[u]];ct=[0]
def nv():
  with SH:y=op('rd',0,72+8*ct[0],8)
  ct[0]+=1;return op('hv',y)
fr_=[v for v in range(ng,NV-1)];r=[[nv()] for _ in used+fr_]
for s in range(7):
  for a,y in zip(r,sqs([a[-1] for a in r])):a.append(y)
zero([X(a[0],y) for a,y in zip(r[len(used):],sqs([a[-1] for a in r[len(used):]]))],'byte')
val={NV-1:(O,O)}
for u,a in zip(used,r):val[u]=[X(*[S(kf(IO[LC[j]],t),a[(j+t)%8]) for j in range(8)]) for t in(0,7)]
for v,a in zip(fr_,r[len(used):]):val[v]=(a[0],a[7])
for v in val:
  if len(by[v])>MAT and v<ng:val[v]=[op('dot',y) for y in val[v]]
for u,a in zip(used,r):
  xv,sx=[X(*[S(io[c],val[v][t]) for v,c in x[u]]) for t,io in((0,IO),(1,IO7))];zero([op('dot',xv,a[7],sx),op('dot',xv,a[1],a[0])],'box')
w=[X(*[S(1<<i,val[v+i][0]) for i in range(8)]) for v in range(ng,NV-1,8)]+[X(*[S(km(IO[c],1<<i),val[v][0]) for i in range(8) for v,c in lin[8*q+i]]) for q in range(len(lin)//8)];k_=[Z]*4
if not HID:zero(w[-2:],'out');w=w[:-2]
for i in range(0,len(w),8):k_=hc(Z,k_,w[i:i+8])
for i in range(4):op('pub',i+1,k_[i])
open(sys.argv[3],'w').write('# 1 %d\n'%(8*ct[0])+'\n'.join(L)+'\n');print('boxes',len(used),'free bytes',len(fr_))
