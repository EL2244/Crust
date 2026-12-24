# Source mutants of the code and the wrappers against the quick tests; for mutants of the arithmetic, how often Lift or the inverse departs on random inputs.
import os, shutil, subprocess as S, tempfile, ctypes as C, random
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__))
CM=[('q+=k;m+=k&d;','q+=k;'),('q+=k;m+=k&d;',''),('k=~lt(m,d);q-=k;m-=k&d;',''),('(p>>64)+1','(p>>64)'),('h=z[3]>>7','h=0'),('z[1]<<57|z[0]>>7','z[1]<<57'),
('u128 p=(u128)a[i]*m+c;o[i]=(u64)p;c=p>>64;','u128 p=(u128)a[i]*m;o[i]=(u64)p+c;c=p>>64;'),('/UQ+1)>>75','/UQ)>>75'),('-UQ+4095','-UQ+4096'),('-UQ+4095','-UQ+4094'),('memcpy(z,X,24)','memcpy(z,X,23)'),
('y-1+zero(y)','y'),('y-1+zero(y)','y-1'),('*5042>>19','*5041>>19'),('a,104+o,y','a,104,y'),('(104*v+1-o));','(104*v+1));'),('l[i]+UQ)','l[i])'),('104+zero(v[i])','104'),('B[3]=1','B[3]=2'),
('(lo(u+1)-lo(u)-1)&','1&'),('>>i%8);','>>(7-i%8));'),('coins+128,56','coins+127,56'),('u128 s=(u128)t[i]*B[j]+p[i+j]+c;p[i+j]=(u64)s;','u128 s=(u128)t[i]*B[j]+p[i+j];p[i+j]=(u64)s+c;'),
('u128 s=(u128)t[i]*B[j]+p[i+j]+c;p[i+j]=(u64)s;','u128 s=(u128)t[i]*B[j]+c;p[i+j]+=(u64)s;'),('u128 s=(u128)t[i]*B[j]+p[i+j]+c;p[i+j]=(u64)s;','u128 s=(u128)t[i]*B[j]+p[i+j]+(j<3?c:0);p[i+j]=(u64)s+(j<3?0:c);'),
('p[i+4]=c;',''),('for(int i=0;i<7;i++){u64 c','for(int i=1;i<7;i++){u64 c'),('for(int i=0;i<7;i++){u64 c','for(int i=3;i<7;i++){u64 c'),('memcpy(B,B0,32)','memcpy(B,B0,24),B[3]=1'),('(-o&(','(0&('),('(104+o)<<57','104ULL<<57'),('+104*v+1-o;','+104*v+1;'),('|h<<12',''),('memset(X,0,1688);','memset(X,1,1688);'),
('i<sizeof*a','i<2304'),('i<sizeof*a','i<sizeof*a-1'),('unsigned i=0','unsigned i=2048')]
PM=[("s.ok('scope',s.scope(dt,d)==j)\n","True\n"),("e==c if s.on('lift')","e[:-16]==c[:-16] if s.on('lift')"),("e==c if s.on('lift')","e[1688:]==c[1688:] if s.on('lift')"),("; t&=lifted(ct,p)",""),("t&=s.ok('coin',s.coin(*p)==mj); ",""),
("t&=s.ok('enc',lifted(encaps(p[5],p[4])[1],p[:4]))","t&=lifted(ct,p[:4])"),("if x[0]),hit[0])","if 0),hit[0])"),("if t else None","if 1 else None"),("'ms.lift',s.id,mu","'ms.lift',mu"),("'ms.lift',s.id,mu","'ms.lift',s.id"),("ad),d,s.on('sg',sg),n=184","ad),n=184"),
("'mk.coin',mu,","'mk.coin',"),("s.F(dt,'sg',s.id,d)","s.F(dt,'sg',s.id)"),("bytes([j]),n=64","b'0',n=64"),("0x80 if","0x20 if"),("0x60 if","0x40 if"),("'fill.bytes',n=s.ny+s.nt","'fill.bytes',n=s.ny"),("s.on('u.h',h)","b''"),("y if s.on('u.padded') else s.read(y)[1]","s.read(y)[1]"),
("s.on('t.u',u)","b''"),("s.on('t.w',w)","b''"),("s.on('t.x',x)","b''"),("s.on('t.sg',sg)","b''"),("s.on('t.K',K)","b''"),("'ks.m',ad,d,sg,h","'ks.m',ad,d,sg"),("'ks.l',ad,d,sg,h","'ks.l',ad"),("'ks.n',ad","'ks.n'"),("'ks.w',u)); return","'ks.w')); return"),("if s.ok('scope',s.scope(dt,d)==j)&","if "),
("t==s.tag(K,s.sg(dt,d),u,w,x)","t[:8]==s.tag(K,s.sg(dt,d),u,w,x)[:8]"),("+n.to_bytes(8,'little')","+bytes(8)"),("salt=i.to_bytes(8,'little')","salt=bytes(8)")]
def one(m):
    f,a,b=m; d=tempfile.mkdtemp()
    for x in('code.c','wrappers.py','tests.py','reference.py','libuc.so'): shutil.copy(H+'/'+x,d)
    t=open(d+'/'+f).read(); assert a in t,a; open(d+'/'+f,'w').write(t.replace(a,b,1)); r=''
    if f=='code.c':
        S.run(['cc','-O2','-w','-shared','-fPIC','-o',d+'/libuc.so',d+'/code.c',H+'/kem.c'],check=True)
        A,B,g,k,n=C.CDLL(H+'/libuc.so'),C.CDLL(d+'/libuc.so'),random.Random(2),0,0; o=[C.create_string_buffer(2336) for _ in range(4)]
        while n<100000 and k<200:
            c,z=g.randbytes(1568),g.randbytes(184); n+=1
            for l,w,x in((A,*o[:2]),(B,*o[2:])): l.uc_lift(c,z,w); l.uc_inv(w,x)
            k+=o[1].raw!=o[3].raw
        r=' | code words differ on %d of %d'%(k,n)
    dead=S.run(['python3',d+'/tests.py','quick'],capture_output=True).returncode!=0; shutil.rmtree(d)
    return dead,'%s %s: %s -> %s%s'%('dies ' if dead else 'LIVES',f,a.strip(),b.strip() or '(nothing)',r)
assert S.run(['python3',H+'/tests.py','quick'],capture_output=True).returncode==0
with ThreadPoolExecutor(6) as P: R=list(P.map(one,[('code.c',*m) for m in CM]+[('wrappers.py',*m) for m in PM]))
for d,t in R: print(t)
print('%d of %d mutants die (code %d of %d, wrappers %d of %d)'%(sum(d for d,_ in R),len(R),sum(d for d,_ in R[:len(CM)]),len(CM),sum(d for d,_ in R[len(CM):]),len(PM)))
