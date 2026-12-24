# ranks.py : library exports against approval.py; wire negatives; block ranks of the hiding condition at full size; error terms; the draw of columns
from approval import *;import ctypes as C,random
from math import comb,log2;from fractions import Fraction as Fr
def rank(M):
    M=M.copy();r=0
    for c_ in range(M.shape[1]):
        z=np.nonzero(M[r:,c_])[0]
        if len(z):
            p=r+z[0];M[[r,p]]=M[[p,r]];M[r]=bm(M[r],bi(M[r,c_]));f=M[:,c_].copy();f[r]=0;M^=bm(f[:,None],M[r][None]);r+=1
            if r==len(M):break
    return r
padr=lambda r:rank(np.concatenate([NL(x,24)[0] for x in r],1))
N64=Nb(om(np.arange(64)),64);WM=mm(I64,bm(N64[:,16:17],N64[:,:45]))
def mr(z,k=45):
    A=np.zeros((44+k,61+len(z)),U);A[np.arange(44),[i for i in range(45) if i!=15]]=1;A[44:,:61]=WM[:61,:k].T;A[44:,61:]=Nb(z,45)[:,:k].T;assert not A[:,15].any();return rank(A)
lib=C.CDLL('../approval/build/libapproval.so');V=[json.loads(l) for l in open('../approval/build/vectors.jsonl')]
for d in V:
    b={k:bytes.fromhex(v) for k,v in d.items() if isinstance(v,str)};m=b['in'][96:128];s=derive(b['ty'],m,d['g'],b['hm'],d['cap'],d['bound'],b['stub']);print('pads',padr(s.r),'/24 columns',rank(s.Nz[:,16:45]),'/29 (M0,M1)',mr(s.z),'/89 traces',[int(Tr(x)[0])&3 for x in s.r],end=' ')
    if d['cap']==129:
        lib.ap_init(b['pid'],b['hm']);o=C.create_string_buffer(150000);lib.ap_coef(m,d['g'],b['stub'],o);w0,c0=s.wts(None);da=np.stack([[sc(bp(AL[j],1<<(16-j)%16),s.de[i,8+j]) for j in range(16)] for i in range(3)])
        e=b''.join(x.tobytes() for x in(w0,s.de,c0,s.rho,s.ze,s.z1,s.z2,s.la,s.zk,da))+s.lk+s.Ga.tobytes()+np.array(s.J+[len(s.C),s.draws],U).tobytes();w=b['wire'];B=unpack(s,w);y=b''.join(B['lf']+sum(B['nd'],[])+B['subroots'])+B['m2']+B['m3'];print('coef',o.raw[:len(e)]==e,len(e),'c0 free of g',(s.wts(L(B['m2'][3232:]).reshape(4,3,16,8))[1]==c0).all(),end=' ')
        ck=lambda w,st=b['stub'],m=m,g=d['g']:lib.ap_check(m,g,st,w[32:144],w[:32]+w[144:],C.c_size_t(len(w)-112));lib.ap_expand(m,d['g'],b['stub'],w[32:144],w[:32]+w[144:],C.c_size_t(len(w)-112),o);e=13616+64*len(s.C)
        ng=[w[:-1],w+b'\0',w[:e],w[:e]+b'\1'+w[e+1:],w[:-1]+b'\x80',w[:13616]+w[13680:13744]+w[13616:13680]+w[13744:],w[:4278]+w[4600:4922]+w[4278:4600]+w[4922:],w[:13616]+bytes(64)+w[13616:-64]];print('expand',o.raw[:len(y)]==y,'honest',ck(w),'refused',[ck(x) for x in ng if x!=w],ck(w,g=d['g']+4096),ck(w,g=d['g']^1),end='')
    else:print('cap',d['cap'],'(the library has cap 129 only)',end='')
    print()
r=s.r.copy();a=r.copy();a[0,4:]=0;c2=r.copy();c2[1]=ph(r[0],16);print('controls: r in the 64-bit field',padr(a),'conjugate r',padr(c2),'30 columns',rank(Nb(om(np.arange(30)+40),45)[:,16:]),'/30, a point on a cell',rank(Nb(om(np.arange(29)+15),45)[:,16:]),'/29; M1 one short',mr(s.z,44),'/89; 30 columns',mr(om(np.arange(30)+40)),'/90')
# ch: polynomials in (leaves, open inner nodes); nc = S - l + open inner nodes
def cnt(S,lv,l):
    f=[[1],[1]]
    def mu(a,b):
        o=[[] for _ in range(min(l,len(a)+len(b)-2)+1)]
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                if i+j<=l:
                    t=o[i+j];t+=[0]*(len(x)+len(y)-1-len(t))
                    for u,p in enumerate(x):
                        if p:
                            for v,q in enumerate(y):t[u+v]+=p*q
        return o
    for _ in range(lv):f=mu(f,f);f=[f[0]]+[[0]+x for x in f[1:]]
    t=f
    for _ in range(S-1):t=mu(t,f)
    return t[l]
lg=lambda x:log2(x.denominator)-log2(x.numerator);t=cnt(32,5,29);assert sum(t)==comb(1024,29);lo=min(i for i,x in enumerate(t) if x)+3;print('co-path least',lo,'fixed draw',len(cop(range(29))),'most',len(t)+2,'mean %.2f'%(sum((i+3)*x for i,x in enumerate(t))/sum(t)))
for J in[random.sample(range(1024),29) for _ in range(50)]:assert len(cop(J))==3+len({(a,j>>a) for j in J for a in range(1,6)})
S2=[[1]]
for i in range(1,52):S2.append([0]+[(S2[-1][k]*k if k<i else 0)+S2[-1][k-1] for k in range(1,i+1)])
from math import perm
few=Fr(sum(S2[51][k]*perm(1024,k) for k in range(29)),1024**51)
for cap,bd,a in((129,255,64),(129,255,63),(129,255,65),(128,255,64)):
    ch=sum(x for i,x in enumerate(t) if i+3<=cap);p=(1-few)*Fr(ch,comb(1024,29));eg=Fr(46*comb(1024,46),comb(a,45)*2**368);Lm=Fr(comb(1024,45),comb(a,45));print(cap,bd,a,'p %.5f draws %.3f few 2^-%.1f fixed draw 2^-%.1f eG %.2f log L %.2f e1 %.3f (b 3: %.2f) e3 %.3f (less 1/q %.3f) bytes'%(p,1/p,lg(few),lg((1-p)**bd),lg(eg),-lg(Lm),lg(eg+Lm*Fr(4*2669,2**128)**3),lg(eg+Lm*Fr(8*2669,2**128)**3),lg(Fr(comb(a-1,29),ch)+(1-p)**bd+Fr(1,2**128)),lg(Fr(comb(a-1,29),ch))),32+112+2070+69*16+960+29*322+64*cap)
