# test_abi.py LIB DIR: release ABI on chain files (stm, wit, form): pay_stm against the chain's statement, refusals
import ctypes as C,sys,glob,random,struct; random.seed(1)
L=C.CDLL(sys.argv[1]);L.pay_init(open(sorted(glob.glob(sys.argv[2]+'/*.stm'))[0],'rb').read()[48:80]);z=(C.c_uint64*8)();L.pay_sizes(z);y=(C.c_uint64*11)();L.pay_offsets(y);G=y[1];rd=lambda f:open(f,'rb').read();S=C.create_string_buffer(z[0]);B=C.create_string_buffer(z[2]+64);T=C.create_string_buffer(500);W=C.create_string_buffer(z[6])
def mk(s,f,e=None): e=struct.unpack_from('<I',s,8)[0] if e is None else e; return L.pay_stm(S,s[48:79],f,C.c_size_t(len(f)),s[528:624],s[624:],e,16,2,4)
eq=n=same=bad=ref=sg=free=0;fs=sorted(glob.glob(sys.argv[2]+'/*.stm'))
for x in fs:
    s,f=rd(x),rd(x[:-3]+'form');r=mk(s,f);n+=1;eq+=r==0 and S.raw[:176]==s[:176] and S.raw[208:]==s[208:];a=S.raw;o=30+4*(f[1]&1);c1=o+f[o-2]+256*f[o-1] if f[1]&2 else 0;c0=c1-32*f[o] if c1 else 0      # c0..c1: transparent signatures, outside the statement
    if c1>c0: sg+=1;free+=mk(s,f[:c0]+bytes([f[c0]^1])+f[c0+1:])==0 and S.raw==a
    for _ in range(100):
        g=bytearray(f);k=random.randrange(3)
        if k==0:g[random.randrange(len(g))]^=1<<random.randrange(8)
        elif k==1:g=g[:random.randrange(len(g))]
        else:g[random.randrange(40)]=random.randrange(256)
        if g[:c0]+g[c1:]!=f[:c0]+f[c1:]: r=mk(s,bytes(g));bad+=1;ref+=r!=0;same+=r==0 and S.raw[208:240]==a[208:240]
print('equal but id',eq,'of',n,'; mangled',bad,'refused',ref,'same nx',same);print('other transparent signature, same statement',free,'of',sg)
x=fs[3];s,f,w=rd(x),rd(x[:-3]+'form'),rd(x[:-3]+'wit');mk(s,f);a=S.raw;print('prove',L.pay_prove(a,w,bytes(32),T,B,0),'check',L.pay_check(a,T,B),'weights',L.pay_weights(a,T,W),'forcing',L.pay_prove(a,w,bytes(32),T,B,1))
print('foreign Stm: all refused',all(L.pay_check(b,T,B)==L.pay_weights(b,T,W)==L.pay_prove(b,w,bytes(32),T,B,0)==-2 for b in [s]+[a[:i]+bytes([a[i]^1])+a[i+1:] for i in range(0,len(a),7)]))
o=z[1]-2*(2720+1936*((z[0]-624)//64));print('out of range refused',[L.pay_prove(a,w[:i]+bytes([w[i]^v])+w[i+1:],bytes(32),T,B,0)!=0 for i,v in[(o,2),(o+5,1),(o+9,16),(o+22,8),(17286,8),(17295,1),(o+2724,4),(o+28,128)]])
mk(s,f);a=S.raw;t=[];fl=lambda b,i:b[:i]+bytes([b[i]^1])+b[i+1:];L.pay_prove(a,w,bytes(32),T,B,0)
for i in range(592,624): r=mk(fl(s,i),f);t.append(r==0 and S.raw[208:240]!=a[208:240] and L.pay_check(S.raw,T,B)>0)
print('other zid: other nx, proof refused',sum(t),'of 32; other pid refused',sum(mk(fl(s,i),f)!=0 for i in range(48,79)),'of 31')
T2=C.create_string_buffer(500);B2=C.create_string_buffer(z[2]+64);mk(fl(s,600),f);L.pay_prove(S.raw,w,bytes(32),T2,B2,0);print('one ck, other zid: equal lanes past the ports',sum(B.raw[i:i+8]==B2.raw[i:i+8] for i in range(G,z[2]-8,8*61)),'key equal',B.raw[:32]==B2.raw[:32])
N=z[1]-2*(2720+1936*((z[0]-624)//64));r1=N==17480;P=32+(320 if r1 else 1056);print('from nu on, equal lanes of ports',sum(B.raw[i:i+8]==B2.raw[i:i+8] for i in range(P,G-8*r1,8)))
mk(s,f);w0=w[:17184]+bytes(64)+w[17248:N-32*r1]+bytes(32*r1)+w[N:];L.pay_prove(a,w0,bytes(32),T2,B2,0);k=C.create_string_buffer(w0);L.pay_keys(a,k,bytes(32));print("caller's k, nu, ke = 0: same bytes",B.raw==B2.raw,'nu = pay_keys',k.raw[17216:17248]==B.raw[P:P+32])
from params import Gr
u=bytearray(w0);I=(z[1]-N)//2
for o in(N+192,N+I+192): u[o:o+32]=bytes(32)
p=C.create_string_buffer(32);L.pay_params(p);q=C.create_string_buffer(32);L.pay_build(q);g=Gr('kk',bytes(32)+u+a+p.raw+q.raw,160);print('= Gr(kk)',g[:64]==k.raw[17184:17248] and (not r1 or g[64:96]==k.raw[N-32:N]) and all(k.raw[N+i*I+192:N+i*I+224]==(bytes(32) if w[N+i*I] else g[96+32*i:128+32*i]) for i in(0,1)))
mk(s,f);print('ty = Gr(id), 88 B',S.raw[176:208]==Gr('id',s[48:80]+f[10:14]+s[:8]+struct.pack('<3I',16,2,4)+p.raw))
