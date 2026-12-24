// kernels.h: prover kernels
static V IDT,IDR,PXL,PXH,IL0,IL1; static u64 MT[4096][4];
AI V bc(F a){return _mm512_broadcast_i32x4(a);}
#define MACV(l,h,m,x,y) l=vx(l,CL(x,y,0)),h=vx(h,CL(x,y,0x11)),m=vx3(m,CL(x,y,1),CL(x,y,0x10))
AI V rd(V l,V h,V m){return vred(vx(l,_mm512_bslli_epi128(m,8)),vx(h,_mm512_bsrli_epi128(m,8)));}
static F dot(const F*a,const F*b,int n){F r=fdot(a,b,n&~3);for(int i=n&~3;i<n;i++)r^=fm(a[i],b[i]);return r;}
static void axpy(F*o,F c,const F*a,int n){V x=bc(c);int i=0;for(;i+4<=n;i+=4)VS(o+i,vx(VL(o+i),vm(x,VL(a+i))));for(;i<n;i++)o[i]^=fm(c,a[i]);}
static void eql(const F*r,int n,F*o){o[0]=F1;for(int b=0;b<n;b++){int s=1<<b;if(s<4)for(int i=0;i<s;i++)o[s+i]=fm(o[i],r[b]),o[i]^=o[s+i];else{V x=bc(r[b]);for(int i=0;i<s;i+=4){V y=VL(o+i),z=vm(x,y);VS(o+s+i,z);VS(o+i,vx(y,z));}}}} // low bit first
AI void m8(const F*c,V*lo,V*hi){V a=VL(c),b=VL(c+4);*lo=AF(IDR,_mm512_permutex2var_epi8(a,PXL,b));*hi=AF(IDR,_mm512_permutex2var_epi8(a,PXH,b));}
static void mkm(V*M,const F*c){V l[8],h[8];U_ for(int b=0;b<8;b++)m8(c+8*b,l+b,h+b);t8(l);t8(h);U_ for(int o=0;o<8;o++)M[o]=l[o],M[8+o]=h[o];}
// o[g] (8 instances) = sum over nc chunks of the weighted bits of x[g*gs+c*cs], g<ng
AI V sum8(V*a){V b[4];U_ for(int i=0;i<4;i++)b[i]=UL(a[2*i],a[2*i+1])^UH(a[2*i],a[2*i+1]);U_ for(int i=0;i<3;i++)b[i&1]=_mm512_shuffle_i64x2(b[2*i&2],b[2*i&2|1],0x88)^_mm512_shuffle_i64x2(b[2*i&2],b[2*i&2|1],0xdd);return PB(b[0]);}
static void ws(E*o,const V*x,int ng,long gs,long cs,int nc,const V*M,int add){for(int h=0;h<2;h++)for(int g=0;g<ng;g+=2){const V*p=x+g*gs,*q=p+(g+1<ng?gs:0),*m=M+8*h;V a[8]={},b[8]={};if(nc&1){U_ for(int i=0;i<8;i++)a[i]=AF(*p,m[i]),b[i]=AF(*q,m[i]);p+=cs;q+=cs;m+=16;}
  for(int k=nc/2;k--;m+=32,p+=2*cs,q+=2*cs){V u=*p,v=*q,w=p[cs],z=q[cs];U_ for(int i=0;i<8;i++){V y=m[i],t=m[16+i];a[i]=vx3(a[i],AF(u,y),AF(w,t));b[i]=vx3(b[i],AF(v,y),AF(z,t));}}V*d=&o[g].l+h;*d=add?*d^sum8(a):sum8(a);if(g+1<ng)d[2]=add?d[2]^sum8(b):sum8(b);}}
// fold 64 instances (x[i]) with matrices MF[a][o]; o[e*es+pos], e<ne
static void fold64(E*o,long es,int ne,const V*x,const u64*MF){V y[8][8];for(int a=0;a<8;a++){V t[8];U_ for(int k=0;k<8;k++)t[k]=x[193*(8*a+k)];t8(t);U_ for(int b=0;b<8;b++)y[b][a]=AF(IDT,PB(t[b]));}
 for(int b=0;b<8;b++){V c[16];U_ for(int i=0;i<16;i++)c[i]=ZE;for(int a=0;a<8;a+=2){V u=y[b][a],v=y[b][a+1];const u64*m=MF+16*a;U_ for(int i=0;i<16;i++)c[i]=vx3(c[i],AF(u,_mm512_set1_epi64(m[i])),AF(v,_mm512_set1_epi64(m[16+i])));}
  t8(c);t8(c+8);for(int e=0;e<ne;e++)o[e*es+b]={PB(c[e]),PB(c[8+e])};}}
// o[pos] = sum over all instances of nO octets (stride os); M[oct][a][byte] holds lane-wise matrices
static void foldall(F*o,const V*x,long os,int nO,const V*M){V y[nO][8][8];for(int q=0;q<nO;q++)for(int a=0;a<8;a++){V t[8];U_ for(int k=0;k<8;k++)t[k]=x[q*os+8*a+k];t8(t);U_ for(int b=0;b<8;b++)y[q][b][a]=AF(IDT,PB(t[b]));}
 for(int b=0;b<8;b++){V c[16];U_ for(int i=0;i<16;i++)c[i]=ZE;for(int a=0;a<8*nO;a+=2){V u=y[a/8][b][a%8],v=y[a/8][b][a%8+1];const V*m=M+16*a;U_ for(int i=0;i<16;i++)c[i]=vx3(c[i],AF(u,m[i]),AF(v,m[16+i]));}t8(c);t8(c+8);V l=PB(vx3(vx3(c[0],c[1],c[2]),vx3(c[3],c[4],c[5]),vx(c[6],c[7]))),h=PB(vx3(vx3(c[8],c[9],c[10]),vx3(c[11],c[12],c[13]),vx(c[14],c[15])));VS(o+8*b,_mm512_permutex2var_epi64(l,IL0,h));VS(o+8*b+4,_mm512_permutex2var_epi64(l,IL1,h));}}
static void mkall(V*M,const F*w,int nO,int n){for(int a=0;a<8*nO;a++){F c[64];for(int i=0;i<64;i++){int I=512*(a/8)+64*(i/8)+8*(a%8)+7-i%8;c[i]=I<n?w[I]:F0;}mkm(M+16*a,c);}}
static void mkf(u64*MF,const F*w){for(int a=0;a<8;a++){F c[8];for(int k=0;k<8;k++)c[k]=w[8*a+7-k];m8(c,(V*)(MF+16*a),(V*)(MF+16*a+8));}}
template<int n>AI void ext(V*o,const V*x){if constexpr(n==0)*o=*x;else{constexpr int s=n==1?1:n==2?3:n==3?9:27;ext<n-1>(o,x);ext<n-1>(o+s,x+(1<<n-1));for(int i=0;i<s;i++)o[2*s+i]=vx(o[i],o[s+i]);}}
// rows (P, Q) with totals T = <P,Q> + linear part; o = weighted values at 0, 1, inf; an absent row is zero
struct KT{E*P,*Q;F*T,*C;int np,n;};
static void kq(KT&t,const F*w,F*o){if(t.n&1)memset(t.P+t.n*t.np,0,128*t.np),memset(t.Q+t.n*t.np,0,128*t.np),t.T[t.n++]=F0;for(int q=0;2*q<t.n;q++){E*a=t.P+2L*q*t.np,*b=t.Q+(a-t.P);A3 s={};for(int i=0;i<t.np;i++)mc3(&s,ex(a[i],a[t.np+i]),ex(b[i],b[t.np+i]));o[0]^=fm(w[q],t.T[2*q]);o[1]^=fm(w[q],t.T[2*q+1]);o[2]^=fm(w[q],t.C[q]=rd3(s));}}
static void kq2(KT&t,const F*w,F*o){while(t.n&3)memset(t.P+t.n*t.np,0,128*t.np),memset(t.Q+t.n*t.np,0,128*t.np),t.T[t.n++]=F0;int n=t.np;F*D=t.C+t.n/2;for(int q=0;4*q<t.n;q++,D+=3){E*a=t.P+4L*q*n,*b=t.Q+(a-t.P);A3 s[5]={};for(int i=0;i<n;i++){E u=ex(a[i],a[n+i]),v=ex(b[i],b[n+i]),y=ex(a[2*n+i],a[3*n+i]),z=ex(b[2*n+i],b[3*n+i]);mc3(s,u,v);mc3(s+1,y,z);mc3(s+4,ex(u,y),ex(v,z));mc3(s+2,ex(a[i],a[2*n+i]),ex(b[i],b[2*n+i]));mc3(s+3,ex(a[n+i],a[3*n+i]),ex(b[n+i],b[3*n+i]));}
  for(int i=0;i<4;i++)o[i/2*3+i%2]^=fm(w[q],t.T[4*q+i]);for(int i=0;i<2;i++)o[3*i+2]^=fm(w[q],t.C[2*q+i]=rd3(s[i]));for(int i=0;i<3;i++)o[6+i]^=fm(w[q],D[i]=rd3(s[2+i]));}} // two variables
static void kfold(KT&t,F x){E X=eb(x);F y=fs(x)^x;t.n/=2;for(E*T:{t.P,t.Q})for(int q=0;q<t.n;q++){E*a=T+2L*q*t.np,*o=T+(long)q*t.np;for(int i=0;i<t.np;i++)o[i]=ex(a[i],em(ex(a[i],a[t.np+i]),X));}for(int q=0;q<t.n;q++)t.T[q]=t.T[2*q]^fm(x,t.T[2*q]^t.T[2*q+1])^fm(y,t.C[q]);}
static void kfold2(KT&t,F x,F y){kfold(t,x);F*D=t.C+t.n;for(int q=0;2*q<t.n;q++,D+=3)t.C[q]=D[0]^fm(x,D[0]^D[1])^fm(fs(x)^x,D[2]);kfold(t,y);}
// GF(2^16) products on (lo,hi) byte planes
static LM EMI; static u16 un16(F a){return lm_ap(&EMI,a)[0];}
static void mt16(u64*o,F t){u8 c[4][8];for(int k=0;k<16;k++){u16 y=un16(fm(t,WF[1<<k]));c[k/8][k%8]=y;c[2+k/8][k%8]=y>>8;}for(int i=0;i<4;i++)o[i]=mat_cols(c[i]);}
AI void mtx(u64*o,u32 t){for(int i=0;i<4;i++)o[i]=MT[t&2047][i]^MT[2048+(t>>11)][i];}
#define BF(a,b,m) {V l_=vx3(a[0],AF(b[0],(m)[0]),AF(b[1],(m)[1])),h_=vx3(a[1],AF(b[0],(m)[2]),AF(b[1],(m)[3]));a[0]=l_;a[1]=h_;b[0]=vx(b[0],l_);b[1]=vx(b[1],h_);}
// radix-8 pass on levels k+2..k of buf[512][nw]
static void r8(V*buf,int nw,int k,int s0,int s1,V(*Mb)[4]){for(int s=s0;s<s1;s+=8<<k){V m[7][4];for(int j=0;j<7;j++){int lv=j<1?2:j<3?1:0,t=(s>>k+lv)+2*(j<1?0:j<3?j-1:j-3);U_ for(int i=0;i<4;i++)m[j][i]=vx(Mb[k+lv][i],_mm512_set1_epi64(MT[t][i]));}
  long st=(long)nw<<k;V*p=buf+(long)s*nw;for(long i=0;i<st;i+=2){V a[8][2];U_ for(int j=0;j<8;j++)a[j][0]=p[i+j*st],a[j][1]=p[i+j*st+1];
   U_ for(int j=0;j<4;j++)BF(a[j],a[j+4],m[0]) U_ for(int j=0;j<4;j++)BF(a[j/2*4+j%2],a[j/2*4+j%2+2],m[1+j/2]) U_ for(int j=0;j<4;j++)BF(a[2*j],a[2*j+1],m[3+j])
   U_ for(int j=0;j<8;j++)p[i+j*st]=a[j][0],p[i+j*st+1]=a[j][1];}}}
AI void kf8(V*s){kd8(s);}
static void pk_init(){u8 b[64];for(int i=0;i<64;i++)b[i]=i%8*8+i/8;PM=VL(b);IDT=_mm512_set1_epi64(0x8040201008040201);IDR=_mm512_set1_epi64(0x0102040810204080);for(int i=0;i<64;i++)b[i]=16*(7-i%8)+i/8;PXL=VL(b);PXH=_mm512_add_epi8(PXL,_mm512_set1_epi8(8));IL0=_mm512_setr_epi64(0,8,1,9,2,10,3,11);IL1=_mm512_setr_epi64(4,12,5,13,6,14,7,15);
 F c[128],iv[128];for(int i=0;i<128;i++)c[i]=fm(uf((K)1<<i/16),WF[1<<i%16]);if(!lm_inv(c,iv))abort();lm_make(&EMI,iv);u64 bs[16][4];for(int i=0;i<16;i++)mt16(bs[i],WF[1<<i]);for(int t=1;t<2048;t++)for(int i=0;i<4;i++){int z=__builtin_ctz(t);MT[t][i]=MT[t&t-1][i]^bs[z][i];if(t<32)MT[2048+t][i]=MT[2048+(t&t-1)][i]^bs[11+z][i];}}
