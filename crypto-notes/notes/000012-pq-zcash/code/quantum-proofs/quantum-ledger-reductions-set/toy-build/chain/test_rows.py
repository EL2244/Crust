# test_rows.py: the rows (fill, chk) against relation.py on exported releases and false witnesses
from relation import *
import glob,sys
Q=C.CDLL(sys.argv[1]); Q.rw_init(Gr('mx',PID+b'\0',128)); o=C.create_string_buffer(1024); p=C.create_string_buffer(PL); rd=lambda f:open(f,'rb').read(); ok=n=0
for f in sorted(glob.glob(sys.argv[2]+'/*.stm')):
    s,w=rd(f),rd(f[:-3]+'wit'); r=Q.rw_run(s,w,p,1,o); g=r==0 and p.raw==pport(ports(ustm(s),uwit(w))); ok+=g; n+=1
    if not g: print(f,r,o.value)
print('true',ok,'of',n)
for f in sorted(glob.glob(sys.argv[3]+'/*.stm')): print(os.path.basename(f),Q.rw_run(rd(f),rd(f[:-3]+'wit'),rd(f[:-3]+'po'),0,o),o.value.decode())
