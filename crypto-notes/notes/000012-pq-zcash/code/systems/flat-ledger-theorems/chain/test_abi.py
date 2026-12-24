# test_abi.py LIB DIR: release ABI on chain files (stm, wit, ck, form): pay_stm against the chain's statement, refusals
import ctypes as C,sys,glob,random,struct
L=C.CDLL(sys.argv[1]);L.pay_init();z=(C.c_uint64*8)();L.pay_sizes(z);rd=lambda f:open(f,'rb').read();S=C.create_string_buffer(z[0]);B=C.create_string_buffer(z[2]+64);T=C.create_string_buffer(320);W=C.create_string_buffer(z[6])
def mk(s,f,e=None): e=struct.unpack_from('<I',s,8)[0] if e is None else e; return L.pay_stm(S,s[48:79],f,C.c_size_t(len(f)),s[528:592],s[592:],e,16,2,4)
random.seed(1);eq=n=same=bad=ref=sg=free=0;fs=sorted(glob.glob(sys.argv[2]+'/*.stm'))
for x in fs:
    s,f=rd(x),rd(x[:-3]+'form');r=mk(s,f);n+=1;eq+=r==0 and S.raw==s;a=S.raw;o=30+4*(f[1]&1);c1=o+f[o-2]+256*f[o-1] if f[1]&2 else 0;c0=c1-32*f[o] if c1 else 0      # c0..c1: transparent signatures, outside the statement
    if c1>c0: sg+=1;free+=mk(s,f[:c0]+bytes([f[c0]^1])+f[c0+1:])==0 and S.raw==a
    for _ in range(100):
        g=bytearray(f);k=random.randrange(3)
        if k==0:g[random.randrange(len(g))]^=1<<random.randrange(8)
        elif k==1:g=g[:random.randrange(len(g))]
        else:g[random.randrange(40)]=random.randrange(256)
        if g[:c0]+g[c1:]!=f[:c0]+f[c1:]: r=mk(s,bytes(g));bad+=1;ref+=r!=0;same+=r==0 and S.raw[208:240]==a[208:240]
print('equal',eq,'of',n,'; mangled',bad,'refused',ref,'same nx',same);print('other transparent signature, same statement',free,'of',sg)
x=fs[3];s,f,w=rd(x),rd(x[:-3]+'form'),rd(x[:-3]+'wit');mk(s,f);a=S.raw;print('prove',L.pay_prove(a,w,bytes(32),T,B,0),'check',L.pay_check(a,T,B),'weights',L.pay_weights(a,T,W),'forcing',L.pay_prove(a,w,bytes(32),T,B,1))
print('foreign Stm: all refused',all(L.pay_check(b,T,B)==L.pay_weights(b,T,W)==L.pay_prove(b,w,bytes(32),T,B,0)==-2 for b in [a[:i]+bytes([a[i]^1])+a[i+1:] for i in range(0,len(a),7)]))
o=17448;print('out of range refused',[L.pay_prove(a,w[:i]+bytes([w[i]^v])+w[i+1:],bytes(32),T,B,0)!=0 for i,v in[(o,2),(o+5,1),(o+9,16),(o+22,8),(17286,8),(17295,1),(o+2724,4),(o+28,128)]])
