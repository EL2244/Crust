// keyword tables: bins at cubic primes, chained cells.  A value at a prime is the residue polynomial.
#include "box.h"
typedef __m512i V;
#define VP _mm512_set1_epi16((short)PP)
#define B16(x) _mm512_set1_epi16((short)(x))
#define Z0 _mm512_setzero_si512()
static u16 PI_,R2,GP[61440];static int GN; // GP[e] = g^e; g is no cube
IL u32 mu(u32 a,u32 b){return a*b%PP;} IL u32 sb(u32 a,u32 b){return(a+PP-b)%PP;} static u32 pm(u32 b,u32 e){u32 r=1;for(;e;e>>=1,b=mu(b,b))if(e&1)r=mu(r,b);return r;}
static void finit(){for(GN=2;pm(GN,30720)==1||pm(GN,20480)==1||pm(GN,12288)==1;GN++);GP[0]=1;for(int i=1;i<61440;i++)GP[i]=mu(GP[i-1],GN);u32 x=1;for(int i=0;i<5;i++)x*=2-PP*x;PI_=x;R2=(1ULL<<32)%PP;}
IL V vsub(V a,V b){V t=_mm512_sub_epi16(a,b);return _mm512_mask_add_epi16(t,_mm512_cmplt_epu16_mask(a,b),t,VP);}
IL V vadd(V a,V b){return vsub(a,_mm512_sub_epi16(VP,b));}
typedef struct{V w,q;}C;
IL V vm(V x,C c){return vsub(_mm512_mulhi_epu16(x,c.w),_mm512_mulhi_epu16(_mm512_mullo_epi16(x,c.q),VP));}
IL C mk(V w){w=vm(w,(C){B16(R2),B16(R2*PI_)});return(C){w,_mm512_mullo_epi16(w,B16(PI_))};}
IL V mm(V x,V y){return vm(x,mk(y));}
#define HO(s,c,p) {V t_=s[2];s[2]=vsub(s[1],vm(t_,p[2]));s[1]=vsub(s[0],vm(t_,p[1]));s[0]=vsub(c,vm(t_,p[0]));} // s = s X + c mod the prime
static void cross(V*o,const V*a,const V*b){for(int i=0;i<3;i++)o[i]=vsub(mm(a[(i+1)%3],b[(i+2)%3]),mm(a[(i+2)%3],b[(i+1)%3]));}
static V dot3(const V*a,const V*b){return vadd(vadd(mm(a[0],b[0]),mm(a[1],b[1])),mm(a[2],b[2]));}
static __mmask32 vdiv(V*u,const V*r,const V*m,const C*p){V c[3][3],x[3][3];for(int j=0;j<3;j++){memcpy(c[j],j?c[j-1]:m,192);if(j)HO(c[j],Z0,p)}for(int j=0;j<3;j++)cross(x[j],c[(j+1)%3],c[(j+2)%3]);V d=dot3(x[0],c[0]),y=d;C e=mk(d);for(int i=14;i>=0;i--){y=mm(y,y);if(PP-2>>i&1)y=vm(y,e);}for(int j=0;j<3;j++)u[j]=mm(dot3(x[j],r),y);return _mm512_cmpeq_epi16_mask(d,Z0);} // u = r/m
static void vmul3(V*o,const V*a,const V*b,const C*p){V s[3]={Z0,Z0,Z0};for(int i=2;i>=0;i--){HO(s,Z0,p)C c=mk(b[i]);for(int j=0;j<3;j++)s[j]=vadd(s[j],vm(a[j],c));}memcpy(o,s,192);}
// 32 bins: in[i] = prime (3), value (3), live flag
static int interp(V*Qv,V*Mb,V(*in)[7],int n,int E){V*M=Mb+3;memset(Qv,0,64L*E);memset(Mb,0,64L*(E+8));M[0]=B16(1);V q[3]={Z0,Z0,Z0},m[3]={B16(1),Z0,Z0};int bad=0;
 for(int i=0;i<n;i++){C p[3],g[3],u[3],h[3];V r[3],y[3];__mmask32 on=_mm512_test_epi16_mask(in[i][6],in[i][6]);for(int j=0;j<3;j++)p[j]=mk(in[i][j]),g[j]=mk(vsub(Z0,in[i][j])),r[j]=vsub(q[j],in[i][3+j]),h[j]=mk(in[i+1<n?i+1:i][j]);
  bad|=!!(vdiv(y,r,m,p)&on);for(int j=0;j<3;j++)u[j]=mk(_mm512_maskz_mov_epi16(on,y[j])),q[j]=m[j]=Z0;int d=3*i+3;M[d]=m[0]=M[d-3];V a=Z0,b=Z0,c=M[d-3];
  for(d--;d>=0;d--){V e=M[d-3],x=vsub(vsub(vsub(Qv[d],vm(a,u[0])),vm(b,u[1])),vm(c,u[2])),z=vsub(vsub(vsub(e,vm(a,g[0])),vm(b,g[1])),vm(c,g[2]));Qv[d]=x;M[d]=z;HO(q,x,h)HO(m,z,h)a=b;b=c;c=e;}}return bad;}
typedef struct{int h,m,n;u16*pt,(*tw)[2];}Dom; // m cosets of the subgroup of order h
static Dom dom(int h,int m){Dom d={h,m,h*m,malloc(2*h*m),malloc(4*h*m)};int e[h];for(int j=0;j<m;j++){e[1]=j*h/2;for(int i=1;i<h;i++){if(i>1)e[i]=(e[i/2]+(i&1)*30720)/2;u32 r=GP[e[i]],w=mu(r,65536%PP);d.tw[j*h+i][0]=w;d.tw[j*h+i][1]=w*PI_;if(2*i>=h)d.pt[j*h+2*i-h]=r,d.pt[j*h+2*i-h+1]=PP-r;}}return d;}
IL void fft(V*a,int n,u16(*tw)[2]){for(int h=n/2,k=1;h;h/=2)for(int s=0;s<n;s+=2*h,k++){C c={B16(tw[k][0]),B16(tw[k][1])};for(int i=s;i<s+h;i++){V t=vm(a[i+h],c),x=a[i];a[i+h]=vsub(x,t);a[i]=vadd(x,t);}}}
// BLAKE3's compression, 16 lanes
#define RR(x,n) ((x)>>(n)|(x)<<(32-(n)))
#define GG(a,b,c,d,x,y) v[a]+=v[b]+m[x];v[d]=RR(v[d]^v[a],16);v[c]+=v[d];v[b]=RR(v[b]^v[c],12);v[a]+=v[b]+m[y];v[d]=RR(v[d]^v[a],8);v[c]+=v[d];v[b]=RR(v[b]^v[c],7);
#define RD(a,b,c,d,e,f,g,h,i,j,k,l,o,p,q,r) GG(0,4,8,12,a,b)GG(1,5,9,13,c,d)GG(2,6,10,14,e,f)GG(3,7,11,15,g,h)GG(0,5,10,15,i,j)GG(1,6,11,12,k,l)GG(2,7,8,13,o,p)GG(3,4,9,14,q,r)
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};static const vx ZV[8];
static void b3(vx*o,const u32*k,const vx*x,const vx*y,u32 c0,u32 c1,u32 len,u32 fl){vx m[16],v[16],z={0};for(int i=0;i<8;i++)m[i]=x[i],m[8+i]=y[i],v[i]=z+k[i];for(int i=0;i<4;i++)v[8+i]=z+IV[i];v[12]=z+c0;v[13]=z+c1;v[14]=z+len;v[15]=z+fl;
 RD(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)RD(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)RD(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1)RD(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)RD(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4)RD(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7)RD(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
 for(int i=0;i<8;i++)o[i]=v[i]^v[8+i];}
static void hs(u32*o,const u8*d,long n,u32 tag){u32 k[8],b[16];memcpy(k,IV,32);vx m[16],y[8];for(long i=0;!i||i<n;i+=64){int l=n-i<64?n-i:64;memset(b,0,64);memcpy(b,d+i,l);for(int j=0;j<16;j++)m[j]=ZV[0]+b[j];b3(y,k,m,m+8,i/64,tag,l,n-i<=64?8:0);for(int j=0;j<8;j++)k[j]=y[j][0];}memcpy(o,k,32);}
#define U0 16 // units 0..51, one chain a cell from a checkpoint at 0, the range is 16..51
#define UB 36
#define UT 52
#define KL 1400
typedef struct{int id,n,k,kp,nq,T,cap,E,W1,W2,k1,nl;long s1,s2,ls[32],nsur;Dom X,A;i16*Qc,*S1,*S2;Lin L1,L2,Lc;u8*lst[UT];int ln[UT];vx*lev[32];u32 salt[8],rt[8];double th,ti,tl,te,tx,tc,tt;}Tb;
IL u32 rp(u32 x){return(u64)x*PP>>32;}
typedef struct{u16 p[3];int a;u64 pr;}Key;
IL Key key0(const Tb*t,const vx*h,int l){u32 x0=rp(h[0][l]),x1=rp(h[1][l]),x2=rp(h[2][l]);if(!x1&&!x2)x2=rp(h[6][l]),x1=rp(h[7][l])?:1;u32 e=mu(mu(3*GN,x1),x2),nn=(mu(GN,mu(x1,mu(x1,x1)))+mu(GN*GN,mu(x2,mu(x2,x2))))%PP,s=mu(x0,x0);
 return(Key){{sb(sb(mu(e,x0),mu(s,x0)),nn),sb(3*s%PP,e),sb(0,3*x0%PP)},(u64)h[3][l]*t->k>>32,(u64)h[4][l]<<32|h[5][l]};} // minimal polynomial of x0 + x1 th + x2 th^2, th^3 = g
static void hk(const Tb*t,vx*h,const vx*w){vx m[8]={0},o[8];b3(h,t->salt,w,ZV,0,0,32,27);for(int l=0;l<16;l++){Key k=key0(t,h,l);m[0][l]=k.p[0]|(u32)k.p[1]<<16;m[1][l]=k.p[2];}b3(o,t->salt,m,ZV,1,0,6,27);h[0]=m[0];h[1]=m[1];h[3]=o[0];} // the bin is a hash of the prime
IL Key key(const Tb*t,const vx*h,int l){return(Key){{h[0][l],h[0][l]>>16,h[1][l]},(u64)h[3][l]*t->k>>32,(u64)h[4][l]<<32|h[5][l]};}
static void tr(vx*H,const void*d,long n){vx m[8];for(long i=0;i<n;i+=512){memset(m,0,512);memcpy(m,(u8*)d+i,n-i<512?n-i:512);b3(H,IV,H,m,i/512,n,64,16);}} // transcript, 16 lanes
static void head(u32*o,int b){u32 s[8]={77};xof(o,32,s,5,b,0);}
static void words(const Tb*t,int b,vx*w){u32 s[8]={78};xof(w,512L*((t->n+15)/16),s,t->id,b,0);} // test data
static void lay(Tb*t,int b){if(b<U0)return;const i16*q=t->Qc+(long)b*t->E*t->kp;for(int i=0;i<t->E;i+=32)for(int a=0;a<t->k;a++){i16*x=t->S1+a*t->s1+t->T-1+(b-U0)*t->W1,*y=t->S2+a*t->s2+2+(b-U0)*t->W2;for(int j=i;j<i+32&&j<t->E;j++)x[j]=y[j]=q[(long)j*t->kp+a];}}
static int SKIP=-1; // a liar's table omits this word
static void ja(void*_,int b){Tb*t=_;int g=(t->n+15)/16,nv=t->kp/32,cn[t->kp];vx*w=al(512L*g),h[8],y[8];V(*in)[7]=al(448L*t->cap*nv),*Qv=al(64L*t->E),*M=al(64L*(t->E+8));u32 hd[8];head(hd,b);words(t,b,w);t->lst[b]=malloc(11*KL);int ln=0;
 double t0=now();memset(cn,0,sizeof cn);memset(in,0,448L*t->cap*nv);for(int i=0;i<g;i++){hk(t,h,w+8*i);b3(y,hd,w+8*i,ZV,t->id,0,32,27);for(int l=0;l<16&&16*i+l<t->n;l++){Key k=key(t,h,l);u32 pl=16*i+l;if(pl==SKIP)continue;
   if(cn[k.a]==t->cap){if(ln==KL)puts("list full"),exit(1);memcpy(t->lst[b]+11*ln,&k.pr,8);memcpy(t->lst[b]+11*ln+++8,&pl,3);continue;}
   u16*o=(u16*)in[k.a/32*t->cap+cn[k.a]++]+k.a%32;for(int j=0;j<3;j++)o[32*j]=k.p[j];o[96]=(rp(y[0][l])+pl%PP)%PP;o[128]=(rp(y[1][l])+pl/PP)%PP;o[160]=rp(y[2][l]);o[192]=1;}}
 double t1=now();for(int v=0;v<nv;v++){int n=0;for(int l=0;l<32;l++)n=cn[32*v+l]>n?cn[32*v+l]:n;if(interp(Qv,M,in+v*t->cap,n,t->E))puts("equal primes in a bin"),exit(1);
  for(int i=0;i<t->E;i++)_mm512_storeu_si512(t->Qc+((long)b*t->E+i)*t->kp+32*v,_mm512_mask_sub_epi16(Qv[i],_mm512_cmpgt_epu16_mask(Qv[i],B16(PP/2)),Qv[i],VP));}
 double t2=now();lay(t,b);t->ln[b]=ln;double t3=now();LK;t->th+=t1-t0;t->ti+=t2-t1;t->tl+=t3-t2;if(b>=U0)t->nsur+=ln;UL;free(w);free(in);free(Qv);free(M);}
static void jb(void*_,int j){Tb*t=_;int h=t->X.h,na=t->A.n,ha=t->A.h,kp=t->kp;V*a=al(64L*h),*W=al(512L*na),in[ha],ix=_mm512_mullo_epi32(_mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15),_mm512_set1_epi32(kp/2));u16*ev=al(2L*h*kp);double e=0,x=0,c=0;
 for(int b=0;b<UT;b++){double t0=now();for(int v=0;v<kp/32;v++){for(int i=0;i<t->E;i++){V z=_mm512_loadu_si512(t->Qc+((long)b*t->E+i)*kp+32*v);a[i]=_mm512_mask_add_epi16(z,_mm512_movepi16_mask(z),z,VP);}memset(a+t->E,0,64L*(h-t->E));fft(a,h,t->X.tw+j*h);for(int i=0;i<h;i++)_mm512_store_si512(ev+(long)i*kp+32*v,a[i]);}
  e+=now()-t0;for(int g=0;g<h/16;g++){double t1=now();for(int w=0;w<8;w++){for(int i=0;i<ha;i++)in[i]=i<t->k1?_mm512_i32gather_epi32(ix,ev+16L*g*kp+16*i+2*w,4):Z0;for(int s=0;s<t->A.m;s++){V*o=W+w*na+s*ha;memcpy(o,in,64*ha);fft(o,ha,t->A.tw+s*ha);}}
   double t2=now();vx*H=t->lev[0]+8L*(j*(h/16)+g)*na,m[8];for(int s=0;s<na;s++){for(int w=0;w<8;w++)m[w]=(vx)W[w*na+s];b3(H+8*s,IV,H+8*s,m,b,t->id,64,1);}x+=t2-t1;c+=now()-t2;}}
 LK;t->te+=e;t->tx+=x;t->tc+=c;UL;free(a);free(W);free(ev);}
static void up(const Tb*t,vx*o,const vx*x,long n,int lv){for(long i=0;2*i<n;i++)b3(o+8*i,IV,x+16*i,2*i+1<n?x+16*i+8:ZV,lv,t->id,64,4);}
static long lists(const Tb*t,u8*o){u8*p=o;for(int b=U0;b<UT;b++){memcpy(p,t->ln+b,2);memcpy(p+2,t->lst[b],11*t->ln[b]);p+=2+11*t->ln[b];}return p-o;}
static void root(const Tb*t,u32*o,const vx*a,const u8*l,long n){u32 x[16];hs(x,(u8*)a,512,1);hs(x+8,l,n,2);hs(o,(u8*)x,64,3);}
static Lin toep(i16*S,long s,int k,int T,long cols){int tl=(cols+31)/32;i64*ro=malloc(8L*k*T),*co=malloc(8L*tl);for(int i=0;i<k*T;i++)ro[i]=i/T*s+T-1-i%T;for(int i=0;i<tl;i++)co[i]=32L*i;return(Lin){S,ro,co,k*T,tl};}
static void store(Tb*t){t->S1=al(2*t->s1*t->k);t->S2=al(2*t->s2*t->k);memset(t->S1,0,2*t->s1*t->k);memset(t->S2,0,2*t->s2*t->k);t->L1=toep(t->S1,t->s1,t->k,t->T,UB*t->W1);t->L2=toep(t->S2,t->s2,t->k,3,UB*t->W2);
 int nv=t->kp/32;i64*ro=malloc(8L*t->E),*co=malloc(8L*UT*nv);for(int i=0;i<t->E;i++)ro[i]=(long)i*t->kp;for(int i=0;i<UT*nv;i++)co[i]=(long)(i/nv)*t->E*t->kp+i%nv*32;t->Lc=(Lin){t->Qc,ro,co,t->E,UT*nv};}
static Tb*table(int id,int n,int k,int nq,int slack,double z,int commit,int th){Tb*t=calloc(1,sizeof*t);t->id=id;t->n=n;t->k=k;t->kp=k+31&~31;t->nq=nq;t->T=3*nq+slack;double m=(double)n/k;t->cap=lrint(m+z*sqrt(m));t->E=3*t->cap;t->W1=t->E+t->T-1;t->W2=t->E+2;t->k1=k/16;
 t->s1=(t->T+UB*t->W1+95&~63)+32;t->s2=(UB*t->W2+98&~63)+32;int h=16;while(h<t->E)h*=2;t->X=dom(h,ceil(8*(4.2*m+t->T)/h-.1));h=2;while(h<t->k1)h*=2;t->A=dom(h,(8*(t->k1-1)+h-1)/h);u32 s[8]={79};xof(t->salt,32,s,id,0,0);
 t->Qc=al(2L*UT*t->E*t->kp+64);store(t);pfor(th,UT,ja,t);for(t->ls[0]=(long)t->X.n/16*t->A.n;t->ls[t->nl]>1;t->nl++)t->ls[t->nl+1]=(t->ls[t->nl]+1)/2;if(!commit)return t;
 for(int l=0;l<=t->nl;l++)t->lev[l]=al(512*t->ls[l]);memset(t->lev[0],0,512*t->ls[0]);pfor(th,t->X.m,jb,t);double t0=now();for(int l=0;l<t->nl;l++)up(t,t->lev[l+1],t->lev[l],t->ls[l],l);t->tt+=now()-t0;
 u8*l=malloc(UB*(11*KL+2));root(t,t->rt,t->lev[t->nl],l,lists(t,l));free(l);return t;}
