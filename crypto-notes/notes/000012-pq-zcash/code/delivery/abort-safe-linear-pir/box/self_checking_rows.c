// rows that check themselves: clear tensor masks r'_j, R' proved by the two-level code of the transposed table, each row holds its path, check coins bound to the transcript.  usage: self_checking_rows rows cols vm Q J k c workers [neg]; NCK: no circular key; below a = cols, b = rows
#include "box.h"
#include "blake3.h"
typedef __m512i Z;static u16 PW[61440],E1[16384],*E2,W1[4][4096][2],W2[8][256][2];static int a,b,m1_,v,vm,T0,u,tl; // vm <= v: message length of level 2
static i16*D;static Z*U;static u32*TT;
#define NL 131072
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
static void coset(int x,int c,Z*y,u32*h){const Z*s=U+(long)x*vm*u;if(vm<v)memcpy(y,s,64L*vm*u),memset(y+vm*u,0,64L*(v-vm)*u),s=y;fft(y,s,v,u,1,W2[c]);Z ix=(Z)(LN*(u32)(16*u));for(int j=0;j<v;j+=16){vx cv[8],m[16],z={0};for(int i=0;i<8;i++)cv[i]=z+IVB[i];for(int k=0;k<u;k++){for(int i=0;i<16;i++)m[i]=(vx)_mm512_i32gather_epi32(ix,(u32*)(y+(long)j*u+k)+i,4);CMP(LN+(u32)j,8*x+c,0x100+k)}for(int i=0;i<8;i++)*(vxu*)(h+i*SS+j)=cv[i];}
 for(int n=v,o=0;n>1;o+=n,n/=2)up(h+o+n,SS,h+o,SS,n,8*x+c,0x200);} // root at 2v - 2
static double C1,C2;
static void ja(void*_,int t){static __thread Z*x,*y;if(!x)x=al(4096*64),y=al(4096*64);double t0=now();for(int i=0;i<m1_;i++){const Z*d=(Z*)D+(long)t*a+4096*i;for(int j=0;j<4096;j++)x[j]=4096*i+j>=a?(Z){0}:_mm512_mask_add_epi16(d[j],_mm512_movepi16_mask(d[j]),d[j],_mm512_set1_epi16(PP));
  for(int c=0;c<4;c++){fft(y,x,4096,1,1,W1[c]);Z*o=U+4096L*c*vm*u+(t/T0*m1_+i)*T0+t%T0;for(int j=0;j<4096;j++)_mm512_stream_si512(o+(long)j*vm*u,y[j]);}}LK;C1+=now()-t0;UL;}
static void j2(void*_,int x){static __thread Z*y;static __thread u32*h;if(!y)y=al(64L*256*64),h=al(32*SS);double t0=now();for(int c=0;c<8;c++){coset(x,c,y,h);for(int i=0;i<8;i++)TT[i*(2L*NL+64)+8*x+c]=h[i*SS+2*v-2];}LK;C2+=now()-t0;UL;}
#define TS (2L*NL+64)
static u32 dot(const u16*x,const u16*y,long n){u64 s=0;for(long i=0;i<n;i++)s+=(u32)x[i]*y[i];return s%PP;}
static void pws(u16*o,int n,int e){for(int i=0,k=0;i<n;i++,k+=e,k-=k>=61440?61440:0)o[i]=PW[k];}
static u16*et1,*et2,*eta,TH[64][8],WT[8][2048];static int NS;static int XI[64],AL[64];
static void coins(int w,const u32*k,int c){if(!w){unip(et1,32*NS*T0,k,1,0);unip(et2,NS*v,k,2,0);for(int s=0;s<NS;s++)for(int i=0;i<b;i++)eta[s*b+i]=mm(et2[s*v+i/(32*T0)],et1[s*32*T0+i%(32*T0)]);return;}u32 z[64];xof(z,256,k,3,0,0);for(int i=0;i<c;i++)if(w==1)XI[i]=z[i]&16383,unip(TH[i],8,k,4,i);else AL[i]=z[i]&8*v-1;}
static void wts(int i){for(int s=0;s<NS;s++)for(int j=0;j<32*u;j++)WT[s][j]=mm(TH[i][j/(32*T0)],et1[s*32*T0+j%(32*T0)]);}
static int lv,LIE;static u32 ROOT[8];
static void s8(u16*o,int c){for(int i=0;i<c;i++){wts(i);for(int s=0;s<NS;s++)for(int t=0;t<vm;t++)*o++=dot((u16*)(U+((long)XI[i]*vm+t)*u),WT[s],32*u);}}
static long cellb(){return 64*u+32*(lv+12);}
static void s10(u8*o,int c){static Z*y;static u32*h;if(!y)y=al(64L*256*64),h=al(32*SS);u32*q=(u32*)o;for(int j=0;j<32;j++)for(int i=0;i<8;i++)*q++=TT[i*TS+2*NL-64+j];
 for(int i=0;i<c;i++){int j=AL[i]%v;coset(XI[i],AL[i]/v,y,h);memcpy(q,y+(long)j*u,64*u);q+=16*u;for(int n=v,f=0;n>1;f+=n,n/=2,j%=n)for(int w=0;w<8;w++)*q++=h[w*SS+f+(j^n/2)];j=8*XI[i]+AL[i]/v;for(int n=NL,f=0;n>32;f+=n,n/=2,j%=n)for(int w=0;w<8;w++)*q++=TT[w*TS+f+(j^n/2)];}}
static const u32*climb(u32*h,const u32*q,int j,int n,int e,u32 id,u32 fl){for(;n>e;n/=2,j%=n,q+=8){u32 x[16];int r=j>=n/2;memcpy(x+8*r,h,32);memcpy(x+8-8*r,q,32);c1(h,IVB,x,j%(n/2)+n/2,id,fl);}return q;}
static int proof(const u16*pi,const u16*p2,const u8*ce,int c){int ok=1;const u32*cap=(u32*)ce,*q=cap+256;u32 t[8*96];u16 x[4096];for(int j=0;j<32;j++)for(int i=0;i<8;i++)t[i*96+j]=cap[8*j+i];for(int n=32,o=0;n>1;o+=n,n/=2)up(t+o+n,96,t+o,96,n,0,0x400);for(int i=0;i<8;i++)ok&=t[i*96+62]==ROOT[i];
 for(long i=0;i<(long)NS*a;i++)ok&=pi[i]<PP;for(long i=0;i<(long)NS*vm*c;i++)ok&=p2[i]<PP;
 for(int i=0;i<c;i++){wts(i);pws(x,4096,E1[XI[i]]);u32 y[8],h[8],id=8*XI[i]+AL[i]/v;for(int s=0;s<NS;s++){y[s]=0;for(int j=0;j<m1_;j++)y[s]+=mm(TH[i][j],dot(pi+s*a+4096*j,x,a-4096*j<4096?a-4096*j:4096));}pws(x,v,E2[AL[i]]);
  for(int s=0;s<NS;s++,p2+=vm)ok&=dot(p2,et2+s*v,vm)==y[s]%PP&dot(p2,x,vm)==dot((u16*)q,WT[s],32*u);memcpy(h,IVB,32);for(int k=0;k<u;k++,q+=16)c1(h,h,q,AL[i]%v,id,0x100+k);q=climb(h,q,AL[i]%v,v,1,id,0x200);q=climb(h,q,id,NL,32,0,0x400);ok&=!memcmp(h,cap+8*(id&31),32);}return ok;}
static void ab(u32*h,const void*x,long n){vx cv[8],m[16],z={0};for(int i=0;i<8;i++)cv[i]=z+h[i];for(long o=0;o<n;o+=1024){if(n-o<1024)memset(m,0,1024);memcpy(m,(u8*)x+o,n-o<1024?n-o:1024);CMP(LN,o>>10,0x4000)}for(int i=0;i<8;i++)c1(h,h,(u32*)(cv+i),n,i,0x8000);} // keyed transcript hash
static void sq(u32*o,const u32*h,int w){u32 x[16]={w};c1(o,h,x,0,0,0x10000);}
static i16*M;static u32*RT,ROOT2[8];static int dp,nl;
#define PT 7
#define RS (2L*nl+64)
static void fl(void*_,int t){u32 k[8]={9};u16*d=(u16*)M+32L*b*t;if(t<a/32-PT){unip(d,32L*b,k,5,t);for(long j=0;j<32L*b;j++)d[j]=cen(d[j]);}}
static void rh(void*_,int g){Z ix=(Z)(LN*16u);vx cv[8],m[16],z={0};Z y[16];for(int i=0;i<8;i++)cv[i]=z+IVB[i];for(int t=0;t<a/32-PT;t++){const Z*d=(Z*)M+(long)t*b+16*g;for(int i=0;i<16;i++)y[i]=_mm512_mask_add_epi16(d[i],_mm512_movepi16_mask(d[i]),d[i],_mm512_set1_epi16(PP));for(int i=0;i<16;i++)m[i]=(vx)_mm512_i32gather_epi32(ix,(u32*)y+i,4);CMP(LN+(u32)(16*g),t,0x800)}for(int i=0;i<8;i++)*(vxu*)(RT+i*RS+16*g)=cv[i];}
static void pj(void*_,int r){u32 q[8*12+2]={0};u64 s[32*PT]={0};int j=r,k=0;for(long n=nl,f=0;n>32;f+=n,n/=2,j%=n)for(int w=0;w<8;w++)q[k++]=RT[w*RS+f+(j^n/2)];get((u8*)q,s,(256*dp+14)/15,15);for(int i=0;i<32*PT;i++)M[32L*b*(a/32-PT+i/32)+32L*r+i%32]=cen(s[i]);}
static void xj(void*_,int g){for(int i=0;i<a/32;i++){const i16*d=M+32L*b*i+1024L*g;i16*x=D+32L*a*g+1024L*i;for(int r=0;r<32;r++)for(int c=0;c<32;c++)x[32*c+r]=d[32*r+c];}}
static int UNREAD;
static int ver(int r,const u16*y,const u32*cap){u32 h[8],q[128]={0};u64 s[32*PT];int ok=1;memcpy(h,IVB,32);for(int t=0;t<a/32-PT;t++)c1(h,h,(u32*)(y+32*t),r,t,0x800);for(int i=0;i<32*PT;i++)s[i]=y[a-32*PT+i]&32767,ok&=y[a-32*PT+i]<32768;put((u8*)q,s,32*PT,15);for(int i=8*dp;i<128;i++)ok&=!q[i]|UNREAD;climb(h,q,r,nl,32,1,0x1000);return ok&!memcmp(h,cap+8*(r&31),32);}
int main(int n,char**g){if(n<9)return fputs("usage: self_checking_rows rows cols vm Q J k c workers [neg]\n",stderr),2;b=atoi(g[1]);a=atoi(g[2]);vm=atoi(g[3]);for(v=1;v<vm;)v*=2;int Qn=atoi(g[4]),J=NS=atoi(g[5]),k=atoi(g[6]),c=atoi(g[7]),th=atoi(g[8]),neg=n>9?atoi(g[9]):0,m=Qn+J;if(vm<1||vm>256||Qn<1||Qn>64||J<0||J>8||m>64||k<1||k>KM||c<0||c>64)return fputs("vm, Q, J, k or c out of range\n",stderr),2;NCK=!!getenv("NCK");m1_=(a+4095)/4096;tl=b/32;T0=tl/vm;u=m1_*T0;if(T0<1||tl%vm||m1_>8||u>64)return fputs("vm does not divide rows/32, or the table is too large for it\n",stderr),2;lv=__builtin_ctz(v);for(nl=32;nl<b;nl*=2)dp++;
 PW[0]=1;for(int i=1;i<61440;i++)PW[i]=mm(PW[i-1],17);E2=al(16*v);for(int i=0;i<4;i++)exps(E1+4096*i,W1[i],1,4096,4096*i,0);for(int i=0;i<8;i++)exps(E2+v*i,W2[i],1,v,v*i,0);
 u32 sd[8]={1};Par*p=par(sd);M=al(2L*a*b+(1<<22));D=al(2L*a*b+(1<<22));RT=al(32*RS);U=al(32768L*m1_*b);TT=al(32*TS);pfor(th,a/32,fl,0);Lin L=dense(M,b,a/32);
 pfor(th,b/16,rh,0);for(long n=nl,o=0;n>1;o+=n,n/=2)up(RT+o+n,RS,RT+o,RS,n,1,0x1000);for(int i=0;i<8;i++)ROOT2[i]=RT[i*RS+2*nl-2];pfor(th,b,pj,0);pfor(th,tl,xj,0);
 pfor(th,tl,ja,0);_mm_sfence();pfor(th,16384,j2,0);for(int n=NL,o=0;n>1;o+=n,n/=2)up(TT+o+n,TS,TT+o,TS,n,0,0x400);for(int i=0;i<8;i++)ROOT[i]=TT[i*TS+2*NL-2];
 printf("SELF rows %d cols %d (payload %.0f MB) Q %d J %d k %d c %d NCK %d | commit core-s %.2f + %.2f, kept %.2f GB + 8 MB",b,a,b*(double)(a-32*PT)*log2(PP)/8e6,Qn,J,k,c,NCK,C1,C2,32768e-9*m1_*b);free(D);trim();
 const Lin*Ls[64];for(int j=0;j<m;j++)Ls[j]=&L;View*V=view(p,Qn,Ls,k,1);long nc=(long)m*a;prep(V,th);printf(" | prep core-s %.1f, %d blocks, %.2f GB\n",T_h+T_c+T_u,V->K,b_hint(V)/1e9);
 u8*q1=al(b_m1(V)+64),*q2=al(b_c(V)+64),*q10=al(1024+64*cellb());u16*r[64],*dl[64],*o[64],*tp=al(2*nc+64),*w=al(2*nc+64),*p2=al(16*v*64),mu[1024];u32 cap[256];for(int j=0;j<m;j++)r[j]=al(2*b),dl[j]=al(2*b),o[j]=al(2*a);et1=al(512*T0);et2=al(16*v);eta=al(16*b);Sec*S=al(sizeof(Sec));
 long up_=b_m1(V)+2L*Qn*b+96,dn=b_c(V)+2*nc+1024+2L*J*vm*c+1024+c*cellb();printf("up m1 %ld (keys %ld) dl %ld coins 96; down c %ld tops %ld R' %ld cap 1024 pi2 %d cells %ld; total %ld\n",b_m1(V),b_key(k),2L*Qn*b,b_c(V),2L*Qn*a,2L*J*a,2*J*vm*c,1024+c*cellb(),up_+dn);
 const char*nm[]={"true","top + 1","mask bit","low bits","top + 1 in the zero fill","pi2 + 1","cell","path","root","R' + 1","other table on r and r', asked row kept","same, R' true","row cap","top >= p","control: zero fill unread","control: other table, R' unproved"};
 for(LIE=0;LIE<(neg?16:1);LIE++){int pass=0,bad=0,it=neg?neg:4;double ts[12]={0};UNREAD=LIE==14;for(int e=0;e<it;e++){sd[1]=1000*LIE+e+5;u32 ck[5][8],cs[8]={7,LIE,e};xof(ck,160,cs,99,0,0);int id[64];T_k=T_s=T_p=T_f=0;double x[13];x[0]=now();
   gen(V,S,sd,q1,r);x[1]=now();first(V,q1,q2,tp,1);if(LIE==2)q2[rnd()%7000]^=1<<rnd()%8;if(LIE==3)q2[b_c(V)-1-rnd()%999]^=2;x[2]=now();
   unip(mu,Qn*J+1,ck[0],0,0);coins(0,ck[1],c);for(int i=0;i<Qn;i++){id[i]=1+rnd()%(b-1);for(int z=0;z<b;z++){u64 s=r[i][z];for(int j=0;j<J;j++)s+=(u32)mu[i*J+j]*eta[j*b+z];dl[i][z]=mp((z==id[i])-(i64)s);}}x[3]=now();
   coins(0,ck[1],c);const u16*zz[64];for(int j=0;j<m;j++)zz[j]=j<Qn?dl[j]:eta+(j-Qn)*b;lin(&L,zz,m,o,1);for(int i=0;i<m;i++)for(int z=0;z<a;z++)tp[i*a+z]=((i<Qn)*tp[i*a+z]+o[i][z])%PP;for(int j=0;j<32;j++)for(int i=0;i<8;i++)cap[8*j+i]=RT[i*RS+2*nl-64+j];
   if(LIE==1)tp[77]=(tp[77]+1)%PP;if(LIE==4||LIE==14)tp[a-1]=(tp[a-1]+1)%PP;if(LIE==9)tp[Qn*a+5]=(tp[Qn*a+5]+1)%PP;if(LIE==13)tp[3]=PP+tp[3]%4000;if(LIE==12)cap[rnd()%256]^=1;
   if(LIE==10||LIE==11||LIE==15)for(int j=0;j<(LIE==11?Qn:m);j++)for(int z=0;z<a&&z<4096;z++)tp[j*a+z]=(tp[j*a+z]+zz[j][0]+(j<Qn?r[j][0]:0))%PP; // row 0 + ones (the liar is handed r at row 0)
   x[4]=now();u32*h=ck[4];ab(h,ROOT,32);ab(h,ROOT2,32);ab(h,q1,b_m1(V));ab(h,q2,b_c(V));for(int i=0;i<Qn;i++)ab(h,dl[i],2*b);ab(h,ck[1],32);ab(h,tp,2*nc);ab(h,cap,1024);sq(ck[2],h,2);x[5]=now();coins(1,ck[2],c);s8(p2,c);if(LIE==5)p2[4]=(p2[4]+1)%PP;x[6]=now();ab(h,p2,2*J*vm*c);sq(ck[3],h,3);coins(2,ck[3],c);s10(q10,c);if(LIE==6)q10[1024+rnd()%(64*u)]^=4;if(LIE==7)q10[1024+64*u+rnd()%(32*lv+384)]^=1;x[7]=now();
   ROOT[0]^=LIE==8;dec(V,S,q2,w);int ok=1;for(long z=0;z<nc;z++)ok&=tp[z]<PP,w[z]=((z<V->cols)*w[z]+tp[z])%PP;x[8]=now();
   coins(1,ck[2],c);coins(2,ck[3],c);ok&=proof(w+Qn*a,p2,q10,c)|LIE==15;{u32 t[8*96];for(int j=0;j<32;j++)for(int i=0;i<8;i++)t[i*96+j]=cap[8*j+i];for(int n=32,o=0;n>1;o+=n,n/=2)up(t+o+n,96,t+o,96,n,1,0x1000);for(int i=0;i<8;i++)ok&=t[i*96+62]==ROOT2[i];}
   for(int i=0;i<Qn;i++){for(int z=0;z<a;z++){u64 s=w[i*a+z];for(int j=0;j<J;j++)s+=(u32)mu[i*J+j]*w[(Qn+j)*a+z];o[i][z]=s%PP;}ok&=ver(id[i],o[i],cap);}x[9]=now();ROOT[0]^=LIE==8;
   int wr=0;for(int i=0;i<Qn;i++)for(int z=0;z<a;z++)wr|=o[i][z]!=mp(M[L.ro[id[i]]+L.co[z/32]+z%32]);pass+=ok;bad+=ok&wr;if(e)for(int i=0;i<9;i++)ts[i]+=(x[i+1]-x[i])*1e3/(it-1);if(e)ts[9]+=T_s*1e3/(it-1),ts[10]+=(T_p+T_f)*1e3/(it-1);}
  printf("%s: pass %d / %d, false %d",nm[LIE],pass,it,bad);if(!LIE)printf("; client ms gen %.1f dl %.1f dec %.1f test %.1f = %.1f; server ms first %.0f (scan %.0f pack %.0f) shift %.0f pi2 %.1f cells %.1f = %.0f; z %.1f max %.3f",ts[0],ts[2],ts[7],ts[8],ts[0]+ts[2]+ts[4]+ts[7]+ts[8],ts[1],ts[9],ts[10],ts[3],ts[5],ts[6],ts[1]+ts[3]+ts[5]+ts[6],zm(),ZM);puts("");}}
