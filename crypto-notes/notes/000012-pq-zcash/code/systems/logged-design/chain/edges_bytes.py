# edges_bytes.py : blocks whose bytes no honest program writes, each beside the block that it was made from, for other validators (DUMP). The chain starts at height 30, and its record admits a fourth route
import os; os.environ.update(T0='30',BR='0:M:64:ROUTES=15:SUB=100000000')
from hostile import *
d=Device(Z32); A=Host(d,4); W=Twin(); me=d.tkey(4); b,x=b'b'*32,b'x'*32; odd=bytes(12)+tq(2,x+tq(4,b)); o=[]      # odd: the address that a route with no signature would open
def t(n,v,raw): r=why(valid,W.F,raw); o.append(r==v or(n,r))
W.add(forge(W.F,[],out=[(me,10**6),(odd,10**6)])); W.mine(n=4); c=A.coins(W.F); co=[(4,q,y[1]) for q,y in W.F.ut.items() if y[0]==odd]; raw=forge(W.F,[]); n=164+len(leb(2))
t('empty block','',raw); t('height 0','parse',bytes(4)+raw[4:]); t('a length in ten bytes','parse',raw[:164]+b'\x82'+b'\x80'*8+b'\2'+raw[n:])
p=A.ask(A.plan(W.F,[],Z32,ins=[],tin=c)); o.append(why(A.job,p,W.F,Z32,l=T0)=='' or 'anchor at the first height'); r=zrel(A,p,W.F,l=T0); t('anchor at the first height','',forge(W.F,[r]))
t('anchor before the first height','anchor',forge(W.F,[r],col=lambda c:c.__setitem__(1,bytes([c[1][0]-1])+c[1][1:])))
def route(c): k=len(r.f.tp)+128; i=c[1].index(leb(k+SL)); c[1]=c[1][:i]+leb(k)+c[1][i+3:]; c[7]=b'\3'+r.f.tp[1:]+Z+b+x; c[11]=b''
with off('tr.aw','tr.sig'): r=zrel(A,A.plan(W.F,[],Z32,ins=[],tin=co),W.F); raw=forge(W.F,[r],col=route)
t('route 3','parse',raw); print(len(o),'edges,',[x for x in o if x is not True] or 'all as named')
