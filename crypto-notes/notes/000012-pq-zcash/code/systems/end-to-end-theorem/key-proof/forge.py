# One forgery for each check of verify.py: it must be refused by that check, and accepted without it. Then invalid challenges, from an oracle that is told what to answer. Output: forge.out
from common import *; import verify as V
x=inputs(random.Random(5)); cheat=lambda n:host(112,[x],'-DCHEAT=%d'%n)[0]; good=host(112,[x])[0]; at=len(good)-sum(SETS[112][3])-1
for what,p,check in (('one more byte',good+b'\0','length'),('no grinding',cheat(13),'grinding'),('another sibling',good[:at]+bytes([good[at]^1])+good[at+1:],'hash'),
    ('another blinded key',cheat(2),'V0'),('another g',cheat(8),'g'),('another z1',cheat(10),'z'),('another z2',cheat(11),'z'),('another z3',cheat(12),'z')):
  print('%-20s refused by %-9s without %s: %s'%(what,verify(112,x[1],p)+';',check,verify(112,x[1],p,(check,))))
class Told:   # every answer is 32 zero bytes, then a and b
  def __init__(s,*_,**k): pass
  def digest(s,n=32): return (bytes(32)+a.to_bytes(16,'little')+b.to_bytes(16,'little')).ljust(n,b'\0')[:n]
V.blake3=Told; z=1<<64   # a is zeta and xi, b is tau
for what,a,b in (('valid',z,1),('tau = 0',z,0),('zeta in B',emb(5),1),('xi in the subfield',2,z),('tau xi in the subfield',z,finv(z))): print('challenges %s: %s'%(what,'taken' if coins(112,x[1],bytes(219)) else 'refused'))
