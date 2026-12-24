# kernels.py: run inside port.py; writes the bit-sliced and PCLMUL kernels into the generated sources
def pmul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>128:a^=(1<<128)|0x87
    return r
def solve(cols,t):
    B={}
    for i,c in enumerate(cols):
        m=1<<i
        while c:
            h=c.bit_length()
            if h in B:c^=B[h][0];m^=B[h][1]
            else:B[h]=(c,m);break
    o=[]
    for x in t:
        m=0
        while x:h=x.bit_length();m^=B[h][1];x^=B[h][0]
        o.append(m)
    return o
if 'PSI' not in T or T['PSI']=='0':
    a,e,r=3,(2**128-1)//255,1
    while True:
        r,b,k=1,a,e
        while k:
            if k&1:r=pmul(r,b)
            b=pmul(b,b);k>>=1
        x,ok=r,0
        for i in range(255):
            p=[1]
            for j in range(8):p.append(pmul(p[-1],x))
            if p[8]^p[4]^p[3]^p[1]^1==0:ok=1;break
            x=pmul(x,r)
        if ok:break
        a+=1
    im=p[:8];c=p[5]^1
    for n in range(4):
        c=solve([pmul(1<<i,1<<i)^pmul(c,1<<i) for i in range(128)],[1])[0]; im+=[pmul(v,c) for v in im]
    T['PSI']=','.join('0x%xULL,0x%xULL'%(v&(2**64-1),v>>64) for v in im+solve(im,[1<<i for i in range(128)]))
t=open(H+'/clmul.h').read(); assert '@PSI@' in t; F['clmul.h']=t.replace('@PSI@',T['PSI'])
ed('rounds.h',(r'NI void fold1\(.*\n.*\n','#include "clmul.h"\n'),(r'static K point\(.*\n',''),(r'PF for\(int n=0;n<NC;n\+\+\)for\(int l=0;l<NL;l\+\+\)dots\(W1[^;]*;','pfold2(Lb);'),
 (r' PF for\(int e=0;e<32;e\+\+\)for\(int j=0;j<nu2.*\n.*\n.*\n',''' pwl(); PF for(int j=0;j<nu2;j++){TQ_ U2&u=UI[j]; K t[32]; for(int l=u.lo;l<u.hi;l++)kv2p(UV[j]+l,SQ->c[l]); for(int e=0;e<32;e++)t[e]=p2t(pdt(SQ->c[u.lo],(K*)(W1+((long)u.c*32+e)*NL+u.lo),64*(u.hi-u.lo))); _Pragma("omp critical") for(int e=0;e<32;e++)XI[e][u.i]^=t[e];}
 PF for(int n=0;n<NC;n++){TQ_ int h=n>>2,s=n&3,m=MN[n]|256; if(m==256)continue; for(int j=G0[n];j<G0[n+1];j++)if(GS_[j]>yOa-6&&GS_[j]<yAN-6)m&=255; const Ln*w=(Ln*)(W1+(long)n*32*NL); pext(*w,SQ->x[0],0,1600); if(m&12)pext(*w,SQ->x[0],1648,1664);
  for(int p=0;p<128;p++){K y[NSY]; symP(p<32?w+p*NL:(Ln*)SQ->x[p-32],h<13?RCP[0][s][p]:RCP[1][s][0],p<96||m&12?m:m&~(15|mAN),s,y); for(int j=G0[n];j<G0[n+1];j++){int g=GS_[j]; if(p<96||!(D3[j>>6]>>(j&63)&1))S2[j>>6][p][j&63]=p2t(g==1?pdt(y+4,JP[s]+4,4):y[g?g+6:0]);}}}}
'''))
ed('abi.h',(r'ntk=0;','ntk=0; clmul_init();'))

def paar(cols,name):  # cols[i] = image of bit i; greedy common pairs
    rows=[{i for i in range(8) if cols[i]>>o&1} for o in range(8)];n=8;c=[]
    while True:
        cnt={}
        for r in rows:
            for a in r:
                for b in r:
                    if a<b:cnt[a,b]=cnt.get((a,b),0)+1
        if not cnt or max(cnt.values())<2:break
        a,b=max(cnt,key=cnt.get);c.append('t%d=t%d^t%d'%(n,a,b))
        for r in rows:
            if a in r and b in r:r-={a,b};r.add(n)
        n+=1
    k=len(c)+sum(len(r)-1 for r in rows)
    return k,'AI void %s(T*r){T %s; %s}'%(name,','.join(['t%d=r[%d]'%(i,i) for i in range(8)]+c),''.join('r[%d]=%s;'%(o,'^'.join('t%d'%i for i in sorted(r))) for o,r in enumerate(rows)))
best=None
for g2 in range(2,256):
    Q=[1]
    for i in range(8):Q.append(mt(Q[-1],g2))
    if Q[8]^Q[4]^Q[3]^Q[1]^1:continue
    k,s=paar([mt(g2,1<<i) for i in range(8)],'mulg')
    if not best or k<best[0]:best=(k,s,Q)
Q=best[2];f2=[0]
for i in range(8):f2+=[v^Q[i] for v in f2]
k2,s2=paar([f2.index(1<<i) for i in range(8)],'tostd')
t=open(H+'/sliced.h').read(); assert '@GEN@' in t; F['sliced.h']=t.replace('@GEN@',best[1]+'\n'+s2+'\nstatic const u8 PHI[256]={'+','.join(map(str,f2))+'};')
ed('rounds.h',(r'static void round1\(.*\n( .*\n)+',''),(r'static void rounds_init\(','#include "sliced.h"\nstatic void rounds_init('))
ed('abi.h',(r'clmul_init\(\);','clmul_init(); b_init();'))
if d=='avx2':
    ed('field.h',(r'AI void kp8\(V\*A\)\{.*','''template<int n,int s,int t> AI void rd4(const Y*RS A,Y*RS E,Y*C,u64 rc){Y D[5]; UN for(int x=0;x<5;x++)D[x]=C[(x+4)%5]^yrol(C[(x+1)%5],1); UN for(int y=0;y<n;y++){Y B[5]; UN for(int x=0;x<5;x++){int c=(x+3*y)%5,l=c+5*x; B[x]=yrol(A[s*l]^D[c],RHO[l]);} UN for(int x=0;x<5;x++){Y e=B[x]^_mm256_andnot_si256(B[(x+1)%5],B[(x+2)%5]); if(!(x|y))e^=_mm256_set1_epi64x(rc); E[t*(x+5*y)]=e; C[x]=y?C[x]^e:e;} asm volatile("":::"memory");}}
template<int n> NI void kp4(Y*A){Y E[25],C[5]; UN for(int x=0;x<5;x++)C[x]=A[2*x]^A[2*x+10]^A[2*x+20]^A[2*x+30]^A[2*x+40]; for(int r=0;r<10;r+=2)rd4<5,2,1>(A,E,C,RCi(r)),rd4<5,1,2>(E,A,C,RCi(r+1)); rd4<5,2,1>(A,E,C,RCi(10)); rd4<n,1,2>(E,A,C,RCi(11));}
template<int n=5> AI void kp8(V*A){kp4<n>(&A->a); kp4<n>(&A->b);}'''))
    ed('commit.h',(r'for\(int r=0;r<11;r\+\+\)\{rd8\(A\);[^}]*\} rd8\(A\); A\[0\]=vx\(A\[0\],S1\(RCi\(11\)\)\);','kp8<2>(A);'),(r'kp8\(A\); tq8\(A,o\);','kp8<2>(A); tq8(A,o);'))
    ed('blake3.h',(r'#define A3.*\n#define B3G.*\n.*\nstatic __attribute__.*\n.*\n','''#define AD _mm256_add_epi32
#define B3G(a,b,c,d,x,y) v[a]=AD(AD(v[a],x.H_),v[b]);v[d]=yror(v[d]^v[a],16);v[c]=AD(v[c],v[d]);v[b]=yror(v[b]^v[c],12);v[a]=AD(AD(v[a],y.H_),v[b]);v[d]=yror(v[d]^v[a],8);v[c]=AD(v[c],v[d]);v[b]=yror(v[b]^v[c],7);
struct M2_{Y H_,o;}; NI void b3c8(const M2_*cv,const M2_*m,Y ctr,u32 len,u32 fl,M2_*out,M2_*hi){Y v[16]; UN for(int i=0;i<8;i++)v[i]=cv[i].H_; UN for(int i=0;i<4;i++)v[8+i]=_mm256_set1_epi32(B3IV[i]); v[12]=ctr;v[13]=ctr^ctr;v[14]=_mm256_set1_epi32(len);v[15]=_mm256_set1_epi32(fl); B3ALL
 if(hi){UN for(int i=0;i<8;i++)hi[i].H_=v[8+i]^cv[i].H_;} UN for(int i=0;i<8;i++)out[i].H_=v[i]^v[8+i];}
AI void b3c16(const V*cv,const V*m,V ctr,u32 len,u32 fl,V*out,V*hi){b3c8((M2_*)cv,(M2_*)m,ctr.a,len,fl,(M2_*)out,(M2_*)hi); b3c8((M2_*)&cv->b,(M2_*)&m->b,ctr.b,len,fl,(M2_*)&out->b,hi?(M2_*)&hi->b:0);}
'''))

# products of K planes: operands change basis once
ed('bytes.h',(r'AI V gm\(V a,V b\)\{a=s2t\(a\); b=s2t\(b\); ','AI V gmt(V a,V b){'),(r'struct TB0','AI V gm(V a,V b){return gmt(s2t(a),s2t(b));} AI V b0t(V a){return vx(SH(T16(%s),nlo(a)),SH(T16(%s),nhi(a)));}\nstruct TB0'%(J(mt(ph(0x21),i) for i in range(16)),J(mt(ph(0x21),16*i) for i in range(16)))))
ed('products.h',(r'gm\(e\[','gmt(e['),(r'gm\(a\[2\*i\+1\],VB0\)','b0t(a[2*i+1])'),(r'part<P>\(([^;]+),t\); ex8<0>\(t,e\); part<P>\(b,t\);',r'partt<P>(\1,t); ex8<0>(t,e); partt<P>(b,t);'),(r'AI void hi16','template<int P> AI void partt(const V*a,V*t){part<P>(a,t); UN for(int i=0;i<8;i++)t[i]=s2t(t[i]);}\nAI void hi16'))
# AoS products and scalars by PCLMUL
i=F['clmul.h'].index('static void kv2p'); F['clmul_base.h']=F['clmul.h'][:i]; F['clmul.h']=F['clmul.h'][i:]
ed('kernels.h',(r'#define sm smf','#include "clmul_base.h"\nNI K smp(K a,K b){return p2t(pm(t2p(a),t2p(b)));}\n#define sm smp'),(r'static void kmul\(.*','static void kmul(const K*a,const K*b,K*o,int n){for(int i=0;i<n;i++)_mm_storeu_si128(o+i,p2t(pm(t2p(_mm_loadu_si128(a+i)),t2p(_mm_loadu_si128(b+i)))));}'))

ed('abi.h',(r'#include "fold.h"','#include "fold.h"\n#include "clmul_words.h"'))
ed('kernels.h',(r'NI void tha\(.*','NI void tha(const KV*RS y,KV*RS o,const u64(*TM)[16]=::TM){V n[32]; UN for(int i=0;i<16;i++)n[2*i]=nlo(y->p[i]),n[2*i+1]=nhi(y->p[i]); asm volatile(""::"r"(n):"memory"); for(int q=0;q<16;q++){V r=ZV; UN for(int i=0;i<16;i++){const u8*t=NT_+TM[q][i]; r=vx3(r,SH(BC4(t),n[2*i]),SH(BC4(t+16),n[2*i+1]));} o->p[q]=r;}}'))
