# writes bin/keccak.h: Keccak-f[1600] on KW slots of rows of L words
R=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]; RC=[]; s=1
for r in range(24):
    v=0
    for j in range(7): v^=(s&1)<<(1<<j)-1; s=(s<<1^(s>>7)*0x71)&255
    RC.append(v)
def N(x,y,i):
    for _ in range(i): y=(x+2*y)%5
    return x+5*y
ro=lambda a,n:'RO(%s,%d)'%(a,n%64) if n%64 else a
def sc(i,P,rc):
    o=[]; s=''; f=[]
    for x in range(5):
        c=sorted(range(x,25,5),key=lambda j:P[j]); g=P[c[0]]; s+='c%d=a%d;'%(x,c[0])+''.join('c%d^=%s;'%(x,ro('a%d'%j,P[j]-g)) for j in c[1:])
        if i==3 and g: s+='c%d=%s;'%(x,ro('c%d'%x,g)); g=0
        f.append(g)
    o.append(s)
    for x in range(5):
        g=f[x-1]; o.append('d=c%d^%s;'%((x-1)%5,ro('c%d'%((x+1)%5),f[(x+1)%5]+1-g))+''.join('a%d=d^%s;'%(j,ro('a%d'%j,P[j]-g)) for j in range(x,25,5)))
        for j in range(x,25,5): P[j]=g
    for y in range(5):
        b={(x+2*y)%5:(N(x,y,i+1),R[N(x,y,1)]+P[N(x,y,i+1)]) for x in range(5)}; s=''
        for x in range(5): (p,u),(q,v),(r,w)=b[x],b[(x+1)%5],b[(x+2)%5]; s+='c%d=a%d&~%s;'%(x,r,ro('a%d'%q,v-w)); z=x+y==0; s+='c%d=%s;'%(x,'a%d^%s'%(p,ro('c%d'%x,w-u)) if z else 'c%d^%s'%(x,ro('a%d'%p,u-w))); b[x+5]=(u if z else w)%64
        for x in range(5): s+='a%d=c%d;'%(N(x,y,i+1),x); P[N(x,y,i+1)]=b[x+5]
        o.append(s+('a0^=%s;'%ro(rc,-P[0]) if y==0 else ''))
    return o
def ve(i,rc):
    o=[''.join('C%d=E3(E3(A%d,A%d,A%d),A%d,A%d);'%(x,x,x+5,x+10,x+15,x+20) for x in range(5))]; rot={N(x,y,i+1):R[N(x,y,1)] for x in range(5) for y in range(5)}
    for x in range(5): o.append('D=RX(C%d,C%d);'%((x-1)%5,(x+1)%5)+''.join('A%d=XR(A%d,D,%d);'%(j,j,rot[j]) if rot[j] else 'A%d^=D;'%j for j in range(x,25,5)))
    for y in range(5):
        b={(x+2*y)%5:N(x,y,i+1) for x in range(5)}; o.append(''.join('C%d=BX(A%d,A%d,A%d);'%(x,b[x],b[(x+2)%5],b[(x+1)%5]) for x in range(5))+''.join('A%d=C%d;'%(N(x,y,i+1),x) for x in range(5))+('A0^=%s;'%rc if y==0 else ''))
    return o
P=[0]*25; sc(3,P,''); P0=P[:]; S=[]; V=[]
for i in range(4): S+=sc(i,P,'p[%d]'%i); V+=ve(i,'p[%d]'%i)
assert P==P0
# input: rows 0-3 from x, 4-7 from w, row 8 = u, row 16 = z, others zero; output rows 0-15
ld=lambda i:'LD(%s,%d)'%('xw'[i//4],i%4) if i<8 else 'T{}+u' if i==8 else 'T{}+z' if i==16 else 'T{}'
o='// made by gen_keccak.py\nstatic const u64 KRC[24]={'+','.join(map(hex,RC))+'''};
#define RO(a,n) ((a)<<(n)|(a)>>(64-(n)))
#define LD(x,i) (*(const T*)(x+L*i))
#if ISA=='n'&&defined __ARM_FEATURE_SHA3
typedef uint64x2_t T;
#define E3 veor3q_u64
#define RX vrax1q_u64
#define XR(a,d,n) vxarq_u64(a,d,64-n)
#define BX vbcaxq_u64
#else
#if ISA=='a'
typedef u64 T __attribute__((vector_size(32)));
#else
typedef u64 T;
#endif
#define E3(a,b,c) ((a)^(b)^(c))
#define RX(a,b) ((a)^RO(b,1))
#define XR(a,d,n) RO(a^d,n)
#define BX(a,b,c) ((a)^(b)&~(c))
#endif
#if defined __aarch64__&&!defined __ARM_FEATURE_SHA3&&!defined PLAIN
NI void kec(const u64*x,const u64*w,u64*y,u64 u,u64 z){u64 c0,c1,c2,c3,c4,d,'''+','.join('a%d=%s'%(i,ro(ld(i),-P[i])) for i in range(25))+';for(const u64*p=KRC;p<KRC+24;p+=4){\n'+'__asm__ volatile("");\n'.join(S)+'}\n'+''.join('y[L*%d]=%s;'%(i,ro('a%d'%i,P[i])) for i in range(16))+'''}
#else
NI void kec(const u64*x,const u64*w,u64*y,u64 u,u64 z){T C0,C1,C2,C3,C4,D,'''+','.join('A%d=%s'%(i,ld(i)) for i in range(25))+';for(const u64*p=KRC;p<KRC+24;p+=4){\n'+'\n'.join(V)+'}\n'+''.join('*(T*)(y+L*%d)=A%d;'%(i,i) for i in range(16))+'''}
#endif
enum{KW=sizeof(T)/8};
#undef E3
#undef RX
#undef XR
#undef BX
#undef RO
#undef LD
'''
open('bin/keccak.h','w').write(o)
