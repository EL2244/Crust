// check by the two-level code under any root: weights in K = F_p[Y]/(Y^DG - 17), level 1 = RS[4,096 NC, 4,096 KP], level 2 = RS[8 v, vm], as in Lemma 3'.  The challenges hash the client's seed with the transcript, and each sample draws its own level-2 point.
// usage: [NCK=1: no circular key] KP= NC= two_level a b vm Q J k c workers [neg]; clear masks from a hashed seed
#include "box.h"
#include "blake3.h"
#define DG 4
typedef __m512i Z;static u16 PW[61440],E1[61440],*E2,W1[15][4096][2],W2[8][256][2];static int a,b,m1_,v,vm,T0,u,tl,KP,NC,k1,NL,lt;static i16*D;static Z*U;static u32*TT;
IL u32 mm(u32 x,u32 y){return x*y%PP;}
static void exps(u16*ex,u16(*w)[2],int k,int n,int e,int o){if(n==1){ex[o]=e;return;}u32 x=((u32)PW[e/2]<<16)%PP;w[k][0]=x;w[k][1]=x*4097u;exps(ex,w,2*k,n/2,e/2,o);exps(ex,w,2*k+1,n/2,e/2+30720,o+n/2);} // 4097 = 1/p mod 2^16
IL Z sb(Z x,Z y){Z r=_mm512_sub_epi16(x,y);return _mm512_mask_add_epi16(r,_mm512_cmplt_epu16_mask(x,y),r,_mm512_set1_epi16(PP));}
#define BT(x,y,k) {Z t=sb(_mm512_mulhi_epu16(y,p##k),_mm512_mulhi_epu16(_mm512_mullo_epi16(y,q##k),P));y=sb(x,t);x=sb(x,_mm512_sub_epi16(P,t));}
#define TWD(i,k) Z p##i=_mm512_set1_epi16(w[k][0]),q##i=_mm512_set1_epi16(w[k][1]);
static void fft(Z*o,const Z*s,int n,int e,int k,u16(*w)[2]){Z P=_mm512_set1_epi16(PP);TWD(0,k)if(n==2){for(int j=0;j<e;j++){Z x=s[j],y=s[j+e];BT(x,y,0)o[j]=x;o[j+e]=y;}return;}
 TWD(1,2*k)TWD(2,2*k+1)int h=n/4*e;for(int j=0;j<h;j++){Z x0=s[j],x1=s[j+h],x2=s[j+2*h],x3=s[j+3*h];BT(x0,x2,0)BT(x1,x3,0)BT(x0,x1,1)BT(x2,x3,2)o[j]=x0;o[j+h]=x1;o[j+2*h]=x2;o[j+3*h]=x3;}if(n>4)for(int i=0;i<4;i++)fft(o+i*h,o+i*h,n/4,e,4*k+i,w);}
static const vx LN={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
#define CMP(t0,t1,fl) {vx v[16],z={0};for(int i=0;i<8;i++)v[i]=cv[i];for(int i=0;i<4;i++)v[8+i]=z+IVB[i];v[12]=t0;v[13]=z+(u32)(t1);v[14]=z+64;v[15]=z+(u32)(fl);B3 for(int i=0;i<8;i++)cv[i]=v[i]^v[i+8];}
typedef vx vxu __attribute__((aligned(4)));
static void up(u32*o,long so,const u32*x,long sx,int n,u32 id,u32 fl){for(int j=0;j<n/2;j+=16){vx m[16],cv[8],z={0};for(int i=0;i<8;i++)m[i]=*(vxu*)(x+i*sx+j),m[8+i]=*(vxu*)(x+i*sx+j+n/2),cv[i]=z+IVB[i];CMP(LN+(u32)(j+n/2),id,fl)for(int i=0;i<8;i++)*(vxu*)(o+i*so+j)=cv[i];}} // node j = H(j, j + n/2); words apart
#define SS 576
#define TS (2L*NL+64)
static int RM;static double SH;static u16 DV[61440],EV[2048]; // false roots: 1 other table on a share of cells, 2 random symbol on a share of cells, 3 a share of whole points
IL int hit(u32 x){x*=0x9E3779B1u;x^=x>>15;x*=0x85EBCA6Bu;x^=x>>13;x*=0xC2B2AE35u;x^=x>>16;return x<SH*4294967295.;}
static void coset(int x,int c,Z*y,u32*h){const Z*s=U+(long)x*vm*u;if(vm<v)memcpy(y,s,64L*vm*u),memset(y+vm*u,0,64L*(v-vm)*u),s=y;fft(y,s,v,u,1,W2[c]);
 if(RM)for(int j=0;j<v;j++){u32 i=(8*x+c)*v+j;u16*q=(u16*)(y+(long)j*u);if(hit(RM==3?x:i))*q=(*q+(RM==1?mm(DV[x],EV[c*v+j]):1+i*2654435761u%(PP-1)))%PP;}
 Z ix=(Z)(LN*(u32)(16*u));for(int j=0;j<v;j+=16){vx cv[8],m[16],z={0};for(int i=0;i<8;i++)cv[i]=z+IVB[i];for(int k=0;k<u;k++){for(int i=0;i<16;i++)m[i]=(vx)_mm512_i32gather_epi32(ix,(u32*)(y+(long)j*u+k)+i,4);CMP(LN+(u32)j,8*x+c,0x100+k)}for(int i=0;i<8;i++)*(vxu*)(h+i*SS+j)=cv[i];}
 for(int n=v,o=0;n>1;o+=n,n/=2)up(h+o+n,SS,h+o,SS,n,8*x+c,0x200);} // root at 2v - 2
static double C1,C2;
static void ja(void*_,int t){static __thread Z*x,*y;if(!x)x=al(16384*64),y=al(4096*64);Z P=_mm512_set1_epi16(PP);double t0=now();for(int i=0;i<m1_;i++){const Z*d=(Z*)D+(long)t*a+k1*i;for(int j=0;j<k1;j++)x[j]=k1*i+j>=a?(Z){0}:_mm512_mask_add_epi16(d[j],_mm512_movepi16_mask(d[j]),d[j],P);
  for(int c=0;c<NC;c++){const Z*s=x;if(KP>1){u32 g=((u32)PW[4096*c]<<16)%PP;Z p0=_mm512_set1_epi16(g),q0=_mm512_set1_epi16(g*4097u);for(int j=0;j<4096;j++){Z r=x[k1-4096+j];for(int l=KP-2;l>=0;l--){Z z=x[4096*l+j];BT(z,r,0)r=z;}y[j]=r;}s=y;}
   fft(y,s,4096,1,1,W1[c]);Z*o=U+4096L*c*vm*u+(t/T0*m1_+i)*T0+t%T0;for(int j=0;j<4096;j++)_mm512_stream_si512(o+(long)j*vm*u,y[j]);}}LK;C1+=now()-t0;UL;}
static void j2(void*_,int x){static __thread Z*y;static __thread u32*h;if(!y)y=al(64L*256*64),h=al(32*SS);double t0=now();for(int c=0;c<8;c++){coset(x,c,y,h);for(int i=0;i<8;i++)TT[i*TS+8*x+c]=h[i*SS+2*v-2];}LK;C2+=now()-t0;UL;}
static void fl(void*_,int t){u32 k[8]={9};u16*d=(u16*)D+32L*a*t;unip(d,32L*a,k,5,t);for(long j=0;j<32L*a;j++)d[j]=cen(d[j]);}
static void mix(const u16*eta,long es,u16*pi){Z*l=al(128L*DG*tl),*A=al(128*DG*256);for(int t=0;t<tl;t++)for(int s=0;s<DG;s++)for(int c=0;c<32;c++){int x=cen(eta[s*es+32*t+c]),y=(i8)x;((i16*)(l+2*DG*t+2*s))[c]=y;((i16*)(l+2*DG*t+2*s+1))[c]=x-y>>8;}
 for(int r=0;r<a;r+=256){i64 S[256][DG]={0};for(int t0=0;t0<tl;t0+=256){memset(A,0,128*DG*256);for(int t=t0;t<t0+256&&t<tl;t+=2){Z w[4*DG];for(int i=0;i<4*DG;i++)w[i]=l[2*DG*t+i];const Z*d=(Z*)D+(long)t*a+r;
     for(int i=0;i<256;i++){Z d0=d[i],d1=d[a+i];_mm_prefetch((char*)(d+2*a+i),_MM_HINT_T1);_mm_prefetch((char*)(d+3*a+i),_MM_HINT_T1);_Pragma("unroll") for(int z=0;z<2*DG;z++)A[2*DG*i+z]=_mm512_dpwssd_epi32(_mm512_dpwssd_epi32(A[2*DG*i+z],d0,w[z]),d1,w[2*DG+z]);}}
    for(int i=0;i<256;i++)for(int z=0;z<2*DG;z++){i64 x=0;for(int c=0;c<16;c++)x+=((i32*)(A+2*DG*i+z))[c];S[i][z/2]+=x<<8*(z&1);}}for(int i=0;i<256;i++)for(int s=0;s<DG;s++)pi[s*a+r+i]=mp(S[i][s]);}free(l);free(A);}
static u32 dot(const u16*x,const u16*y,long n){u64 s=0;for(long i=0;i<n;i++)s+=(u32)x[i]*y[i];return s%PP;}
static void pws(u16*o,int n,int e){for(int i=0,k=0;i<n;i++,k+=e,k-=k>=61440?61440:0)o[i]=PW[k];}
static Lin L;typedef struct{u32 x[DG];}Kx;
IL Kx km(Kx p,Kx q){u64 s[2*DG]={0};for(int i=0;i<DG;i++)for(int j=0;j<DG;j++)s[i+j]+=(u64)p.x[i]*q.x[j];for(int i=0;i<DG;i++)p.x[i]=(s[i]+17*s[DG+i])%PP;return p;}
IL Kx ka(Kx p,Kx q){for(int i=0;i<DG;i++)p.x[i]=(p.x[i]+q.x[i])%PP;return p;}IL Kx kl(const u16*x,long s){Kx p;for(int i=0;i<DG;i++)p.x[i]=x[i*s];return p;}IL void ks(u16*x,long s,Kx p){for(int i=0;i<DG;i++)x[i*s]=p.x[i];}
static Kx H2[256],H1[2048],TH[8];static u16*eta,WT[DG][2048];static int XI[128],AL[128],lv,LIE;static u32 ROOT[8];
static void coins(int w,const u32*k,int c){static u16 o[DG*4096];if(!w){int r=32*T0;unip(o,DG*(r+256),k,1,0);for(int i=0;i<vm;i++)H2[i]=kl(o+DG*(r+i),1);for(int i=0;i<r;i++)H1[i]=kl(o+DG*i,1);for(int i=0;i<b;i++)ks(eta+i,b,km(H2[i/r],H1[i%r]));return;}
 xof(o,4096,k,3,0,0);if(w==2){for(int i=0;i<c;i++)AL[i]=o[i]&8*v-1;return;}for(int i=0,j=0;i<c;j++)if((o[j]&NL/8-1)<4096*NC)XI[i++]=o[j]&NL/8-1;unip(o,8*DG,k,4,0);for(int i=0;i<8;i++)TH[i]=kl(o+DG*i,1);for(int j=0;j<32*u;j++)ks(WT[0]+j,2048,km(TH[j/(32*T0)],H1[j%(32*T0)]));}
static void s8(u16*o,int c){for(int i=0;i<c;i++,o+=DG*vm)for(int t=0;t<vm;t++)for(int s=0;s<DG;s++)o[s*vm+t]=dot((u16*)(U+((long)XI[i]*vm+t)*u),WT[s],32*u);}
static long cellb(){return 64*u+32*(lv+lt-5);}
static void s10(u8*o,int c){static Z*y;static u32*h;if(!y)y=al(64L*256*64),h=al(32*SS);u32*q=(u32*)o;for(int j=0;j<32;j++)for(int i=0;i<8;i++)*q++=TT[i*TS+2*NL-64+j];
 for(int i=0;i<c;i++){int j=AL[i]%v;coset(XI[i],AL[i]/v,y,h);memcpy(q,y+(long)j*u,64*u);q+=16*u;for(int n=v,f=0;n>1;f+=n,n/=2,j%=n)for(int w=0;w<8;w++)*q++=h[w*SS+f+(j^n/2)];j=8*XI[i]+AL[i]/v;for(int n=NL,f=0;n>32;f+=n,n/=2,j%=n)for(int w=0;w<8;w++)*q++=TT[w*TS+f+(j^n/2)];}}
static const u32*climb(u32*h,const u32*q,int j,int n,int e,u32 id,u32 fl){for(;n>e;n/=2,j%=n,q+=8){u32 x[16];int r=j>=n/2;memcpy(x+8*r,h,32);memcpy(x+8-8*r,q,32);c1(h,IVB,x,j%(n/2)+n/2,id,fl);}return q;}
static long SP,SN_;
static int proof(const u16*pi,const u16*p2,const u8*ce,int c){int ok=1;const u32*cap=(u32*)ce,*q=cap+256;u32 t[8*96];static u16 x[16384],Pf[DG*16384];for(int j=0;j<32;j++)for(int i=0;i<8;i++)t[i*96+j]=cap[8*j+i];for(int n=32,o=0;n>1;o+=n,n/=2)up(t+o+n,96,t+o,96,n,0,0x400);for(int i=0;i<8;i++)ok&=t[i*96+62]==ROOT[i];
 for(long i=0;i<(long)DG*a;i++)ok&=pi[i]<PP;for(long i=0;i<(long)DG*vm*c;i++)ok&=p2[i]<PP;int n=a<k1?a:k1;for(int z=0;z<n;z++){Kx f={0};for(int j=0;j*k1+z<a;j++)f=ka(f,km(TH[j],kl(pi+j*k1+z,a)));ks(Pf+z,16384,f);}
 for(int i=0;i<c;i++,p2+=DG*vm){int g=1;pws(x,n,E1[XI[i]]);u32 h[8],id=8*XI[i]+AL[i]/v;Kx f={0};for(int z=0;z<vm;z++)f=ka(f,km(H2[z],kl(p2+z,vm)));for(int s=0;s<DG;s++)g&=f.x[s]==dot(Pf+16384*s,x,n);pws(x,vm,E2[AL[i]]);
  for(int z=0;z<32*u;z++)g&=((u16*)q)[z]<PP;for(int s=0;s<DG;s++)g&=dot(p2+s*vm,x,vm)==dot((u16*)q,WT[s],32*u);memcpy(h,IVB,32);for(int k=0;k<u;k++,q+=16)c1(h,h,q,AL[i]%v,id,0x100+k);q=climb(h,q,AL[i]%v,v,1,id,0x200);q=climb(h,q,id,NL,32,0,0x400);g&=!memcmp(h,cap+8*(id&31),32);SP+=g;SN_++;ok&=g;}return ok;}
static void ab(u32*h,const void*x,long n){vx cv[8],m[16],z={0};for(int i=0;i<8;i++)cv[i]=z+h[i];for(long o=0;o<n;o+=1024){if(n-o<1024)memset(m,0,1024);memcpy(m,(u8*)x+o,n-o<1024?n-o:1024);CMP(LN,o>>10,0x4000)}for(int i=0;i<8;i++)c1(h,h,(u32*)(cv+i),n,i,0x8000);} // keyed transcript hash
static void sq(u32*o,const u32*h,int w){u32 x[16]={w};c1(o,h,x,0,0,0x10000);}
static void commit(int th){pfor(th,4096*NC,j2,0);for(int n=NL,o=0;n>1;o+=n,n/=2)up(TT+o+n,TS,TT+o,TS,n,0,0x400);for(int i=0;i<8;i++)ROOT[i]=TT[i*TS+2*NL-2];}
#define EN(x,d) (getenv(x)?atoi(getenv(x)):d)
#define AD(y,w) y=(y+(w))%PP
int main(int n,char**g){a=atoi(g[1]);b=atoi(g[2]);vm=atoi(g[3]);for(v=16;v<vm;)v*=2;int Qn=atoi(g[4]),J=atoi(g[5]),k=atoi(g[6]),c=atoi(g[7]),th=atoi(g[8]),neg=n>9?atoi(g[9]):0,m=Qn+J;NCK=EN("NCK",0);KP=EN("KP",1);NC=EN("NC",4);k1=4096*KP;m1_=(a+k1-1)/k1;tl=b/32;T0=tl/vm;u=m1_*T0;lv=__builtin_ctz(v);for(NL=1;NL<32768*NC;NL*=2)lt++;
 PW[0]=1;for(int i=1;i<61440;i++)PW[i]=mm(PW[i-1],17);E2=al(16*v);for(int i=0;i<NC;i++)exps(E1+4096*i,W1[i],1,4096,4096*i,0);for(int i=0;i<8;i++)exps(E2+v*i,W2[i],1,v,v*i,0);
 long R=(long)a*Qn,nq=(long)Qn*b,nc=nq+(long)J*b;u32 sd[8]={1};Par*p=par(sd);D=al(2L*a*b+(1<<23));pfor(th,tl,fl,0);L=dense(D,a,tl);
 U=al(8192L*NC*m1_*b);TT=al(32*TS);pfor(th,tl,ja,0);_mm_sfence();commit(th);double d1=1-((a<k1?a:k1)-1.)/(4096*NC),d2=1-(vm-1.)/(8*v),er=(32.*3*4096*NC+2*c*(8*v+1.)+3)/pow(PP,DG);
 printf("ANY a %d b %d (%.0f MB) Q %d J %d k %d c %d NCK %d DG %d nu any %.1f (%.1f, %.1f) true %.0f | commit core-s %.2f + %.2f, kept %.2f GB + %.0f MB",a,b,a*(double)b*log2(PP)/8e6,Qn,J,k,c,NCK,DG,-log2(pow(1-d2*(d1-1/32.)/2,c)+er),-c*log2(1-d2*(d1-1/32.)/2),-log2(er),-c*log2(1-d1*d2),C1,C2,8192e-9*NC*m1_*b,64e-6*NL);
 const Lin*Ls[64];for(int j=0;j<m;j++)Ls[j]=&L;View*V=view(p,Qn,Ls,k,1);prep(V,th);printf(" | prep core-s %.1f, %d blocks, %.2f GB\n",T_h+T_c+T_u,V->K,b_hint(V)/1e9);
 u8*q1=al(b_m1(V)+64),*q2=al(b_c(V)+64),*q10=al(1024+128*cellb());u16*r=al(2*R),*dl=al(2*R),*rr[64],*rp[64],*o[64],*tp=al(2*nc+64),*w=al(2*nc+64),*pi=al(2*DG*a),*p2=al(2*DG*v*128),mu[1024],xs[4096];for(int j=0;j<m;j++)rr[j]=r+(long)j*a,rp[j]=al(2*a),o[j]=al(2*b);eta=al(2L*DG*b);Sec*S=al(sizeof(Sec));
 printf("up m1 %ld (keys %ld) dl %ld coins 128; down c %ld tops %ld R' %ld pi %d pi2 %d cells %ld; total %ld\n",b_m1(V),b_key(k),2*R,b_c(V),2*nq,2L*J*b,2*DG*a,2*DG*vm*c,1024+c*cellb(),b_m1(V)+2*R+128+b_c(V)+2*nc+2L*DG*a+2L*DG*vm*c+1024+c*cellb());
 if(neg){for(int i=0;i<4096*NC;i++){u64 s=0;pws(xs,4096,E1[i]);for(int z=0;z<4096;z++)s+=xs[z];DV[i]=s%PP;}for(int i=0;i<8*v;i++){u64 s=0;pws(xs,vm,E2[i]);for(int z=0;z<vm;z++)s+=xs[z];EV[i]=s%PP;}} // M' = M + ones(rows < 4,096) x ones(first column of each t)
 const char*nm[]={"true","top + 1","mask bit","low bits","pi + 1","pi2 + 1","cell","path","root","R' + 1","top >= p","M', true pi","M', its pi","M' throughout","midway root, as M","midway root, as M'","root 1% M', as M","root 1% M', as M'","root 99% M', as M'","1% random cells","50% random cells","1% of points spoilt","45% of points spoilt","M' on r only, root 99% M'"};
 static const double sh[]={.5,.5,.01,.01,.99,.01,.5,.01,.45,.99};static const int rm[]={1,1,1,1,1,2,2,3,3,1};
 for(LIE=0;LIE<(neg?24:1);LIE++){int ps[2]={0},bad=0,it=neg?neg:4,as=LIE==13||LIE==15||LIE==17||LIE==18?3:LIE==12?2:LIE==11||LIE==23,st=LIE==18||LIE==23;double ts[12]={0};SP=SN_=0;if(LIE>13)RM=rm[LIE-14],SH=sh[LIE-14],commit(th);
  for(int e=0;e<it;e++){sd[1]=1000*LIE+e+5;u32 ck[5][8],cs[8]={7,LIE,e},h[8];xof(ck,160,cs,99,0,0);int id[64],ask=e&1;T_k=T_s=T_p=T_f=0;double x[16],tc=0,t0;
   for(int i=0;i<Qn;i++)id[i]=neg&&a>4096?(ask?0:4096)+rnd()%4096:rnd()%a;x[0]=now();
   gen(V,S,sd,q1,rr);x[1]=now();first(V,q1,q2,tp,1);if(LIE==2)q2[rnd()%7000]^=1<<rnd()%8;if(LIE==3)q2[b_c(V)-1-rnd()%500]^=2;x[2]=now();
   unip(mu,Qn*J+1,ck[0],0,0);for(int j=0;j<J;j++)unip(rp[j],a,ck[4],j,0);for(int i=0;i<Qn;i++)for(int z=0;z<a;z++){u64 s=r[i*a+z];for(int j=0;j<J;j++)s+=(u32)mu[j*Qn+i]*rp[j][z];dl[i*a+z]=(PP-s%PP)%PP;}
   for(int i=0;i<Qn;i++)AD(dl[i*a+id[i]],1);x[3]=now();
   {const u16*z[64];u16*s_[8];for(int j=0;j<Qn;j++)z[j]=dl+j*a;for(int j=0;j<J;j++)unip(s_[j]=al(2*a),a,ck[4],j,0),z[Qn+j]=s_[j];lin(&L,z,m,o,1);for(int j=0;j<Qn;j++)for(int y=0;y<b;y++)AD(tp[j*b+y],o[j][y]);for(int j=0;j<J;j++)memcpy(tp+nq+j*b,o[Qn+j],2*b),free(s_[j]);}
   if(LIE==1)AD(tp[77],1);if(LIE==9)AD(tp[nq+5],1);if(LIE==10)tp[3]=PP+tp[3]%4000;if(as)for(int j=0;j<(LIE==23?Qn:m);j++){u16*y=j<Qn?tp+j*b:tp+nq+(j-Qn)*b;u64 s=0;for(int z=0;z<4096;z++)s+=j<Qn?r[j*a+z]+dl[j*a+z]:rp[j-Qn][z];for(int z=0;z<vm;z++)AD(y[32*T0*z],s%PP);} // the liar is handed its form of r
   x[4]=now();memcpy(h,ck[1],32);ab(h,ROOT,32);ab(h,q1,b_m1(V));ab(h,q2,b_c(V));ab(h,dl,2*R);ab(h,ck[4],32);ab(h,tp,2*nc);sq(ck[1],h,1);t0=now();tc+=t0-x[4];
   coins(0,ck[1],c);mix(eta,b,pi);if(LIE==4)AD(pi[9],1);if(as>1){Kx f={0};for(int z=0;z<vm;z++)f=ka(f,kl(eta+32*T0*z,b));for(int z=0;z<4096;z++)ks(pi+z,a,ka(f,kl(pi+z,a)));}x[5]=now();ts[4]+=e?(x[5]-t0)*1e3/(it-1):0;
   ab(h,pi,2*DG*a);sq(ck[2],h,2);t0=now();tc+=t0-x[5];coins(1,ck[2],c);s8(p2,c);if(LIE==5)AD(p2[4],1);if(as>2)for(int i=0;i<c;i++)for(int s=0;s<DG;s++)for(int z=0;z<vm;z++)AD(p2[(DG*i+s)*vm+z],mm(WT[s][0],DV[XI[i]]));x[6]=now();ts[5]+=e?(x[6]-t0)*1e3/(it-1):0;
   ab(h,p2,2*DG*vm*c);sq(ck[3],h,3);t0=now();tc+=t0-x[6];coins(2,ck[3],c);s10(q10,c);if(LIE==6)q10[1024+rnd()%(64*u)]^=4;if(LIE==7)q10[1024+64*u+rnd()%(32*(lv+lt-5))]^=1;x[7]=now();ts[6]+=e?(x[7]-t0)*1e3/(it-1):0;
   ROOT[0]^=LIE==8;dec(V,S,q2,w);int ok=1;for(long z=0;z<nc;z++)ok&=tp[z]<PP,w[z]=((z<nq)*w[z]+tp[z])%PP;x[8]=now();
   coins(0,ck[1],c);coins(1,ck[2],c);coins(2,ck[3],c);for(long z=0;z<R;z++)AD(r[z],dl[z]);for(int j=0;j<Qn;j++)for(int s=0;s<DG;s++)ok&=dot(pi+s*a,r+j*a,a)==dot(eta+s*b,w+j*b,b);
   for(int s=0;s<DG;s++)for(int j=0;j<J;j++)ok&=dot(eta+s*b,w+nq+j*b,b)==dot(pi+s*a,rp[j],a);ok&=proof(pi,p2,q10,c);
   for(int i=0;i<Qn;i++)for(int z=0;z<b;z++){u64 s=w[i*b+z];for(int j=0;j<J;j++)s+=(u32)mu[j*Qn+i]*w[nq+j*b+z];o[i][z]=s%PP;}x[9]=now();ROOT[0]^=LIE==8;
   int wr=0;for(int i=0;i<Qn;i++)for(int y=0;y<b;y++)wr|=mp(D[32L*id[i]+32L*a*(y/32)+y%32]+(st&&id[i]<4096&&y%(32*T0)==0))!=o[i][y];ps[ask]+=ok;bad+=ok&wr;
   if(e){for(int i=0;i<9;i++)if(i<4||i>6)ts[i]+=(x[i+1]-x[i])*1e3/(it-1);ts[9]+=T_s*1e3/(it-1),ts[10]+=(T_p+T_f)*1e3/(it-1);ts[11]+=tc*1e3/(it-1);}}
  printf("%s: pass %d + %d of %d, off the root's table %d, a sample %.3f",nm[LIE],ps[1],ps[0],it,bad,(double)SP/SN_);if(!LIE)printf("; client ms gen %.1f dl %.1f hash %.1f dec %.1f test %.1f = %.1f; server ms first %.0f (scan %.0f pack %.0f) shift %.0f pi %.0f pi2 %.1f cells %.1f = %.0f; z %.1f max %.3f",ts[0],ts[2],ts[11],ts[7],ts[8],ts[0]+ts[2]+ts[11]+ts[7]+ts[8],ts[1],ts[9],ts[10],ts[3],ts[4],ts[5],ts[6],ts[1]+ts[3]+ts[4]+ts[5]+ts[6],zm(),ZM);puts("");fflush(stdout);}}
