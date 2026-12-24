# test_checker.py lib dir: checker's own tests: four refused words fail Derive, three do not; tables on another matrix are refused
import checker,sys,glob,os,subprocess
from relation import *
f=sorted(glob.glob(sys.argv[2]+'/*.stm'))[0]; rd=lambda e:open(f[:-3]+e,'rb').read(); subprocess.run([sys.argv[1]+'/dump64',f,'tables.txt'],check=True); T=checker.tabs('tables.txt'); a=rd('stm'),rd('stub'),rd('body'); o=[]
for i in(1,2,3,4):
    for n in(3,4):
        def g(role,d,k=32): r=Gr(role,d,k); s=64+16*(i==4); return r[:s]+bytes(16*n)+r[s+16*n:] if role=='q' and len(d)==256+64*i else r
        checker.Gr=g
        if n==4 or i==4: o.append((i,n,checker.check(T,*a)))      # four refused words are tried in each of the four draws, and three only in the last
checker.Gr=Gr; T['M'][0][5]^=1; o.append(checker.check(T,*a)); print(o); os.remove('tables.txt')
