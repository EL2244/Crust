// Approval prover, Cortex-M4 (test code; two lanes; every chunk is hashed from the port against lane A before its strobe). k = 32.
typedef unsigned char u8;typedef unsigned short u16;typedef unsigned u32;typedef unsigned long long u64;typedef struct{u64 a,b;}L;typedef volatile u32 vu;
#include "tables.h"
#define KR 12
#include "keccak_lanes.h"
#ifndef LN_ /* 1: lean map, less RAM for more cycles */
#define LN_ 0
#endif
enum{EH=LN_?(ETA+1)/2:ETA,YS=2-LN_,HW=8,CK=576,PW=CK/4,CR=32+LO,CS=96*CR,N=S<<LV,D1=32+LO,NA=D1+32,NPT=NA,NQ=NZ+NK,R0=192*NQ,W0=NG+1&~1,KQ=2,NCL=NK,C0=NZ,Q3=34,NW=W0+32*KQ,NP=8*NS,PC=NW/2+31&~31,N1=32*NB,RU=(PC+34*NP+31)/32,RQ=RU+NB,ROWS=RQ+8,NC=ROWS+8,NR=NC+ETA,CW=(NR+7)/8*4,UW=(RU+7)/8*4,NI_=NW-R0,PT=16*NK,HO=NZ==3?571:-1,MR=2*ETA*D1+15&~15,M2=MR+16*(Q3*NS+4*NS-1),LB=32+2*NR,LC=(LB+7)/136+1,OW=(LB+7)/8*2,XW=N1/4+16,W1=(3*NQ+7)/8*4,W2=(RU-3*NQ+9)/8*4,oM=CS-2048,oG=oM-4*NI_-4,GC=CS>6600,oK=oG-960-128*GC,oC=oK-4*NQ,oA=oC-768,oB=oG-768-128*GC,o2=4*XW,oO=o2+16+(M2+7)/8*2,NH=(M2+CK-1)/CK+(16*NA+CK-1)/CK+1,LS=LV,DW=60};
#define F(i,n) for(int i=0;i<(int)(n);i++)
#define NI __attribute__((noinline))
#define A8 __attribute__((aligned(8)))
#ifdef SHELL
#include "glue.h"
#else
#define RQ_ ((const u32*)0x50030000) /* seed, k, m, bid, rq, name, g; known answer */
#define SRC(l) {RQ_,RQ_+8,RQ_+16,bid,RQ_+32,RQ_+40,RQ_+48}
#define KATP (RQ_+120)
extern const u32 etx[];
#define IMG0 ((const u32*)0x08000000)
#define LIVE() 0
#define TEST() same(IN+24,RQ_+8,41),same(IN+40,KAT?kt:bid,8) /* another bid in the request is refused */
#define PORT ((vu*)port_)
#define MK(x) (kat?0:(*(vu*)0x40000000=(x)))
#define STROBE(e) (*(vu*)0x40000008=(e))
#define _slo ((u32*)0x2003f800)
u32 port_[144]__attribute__((section(".tx"),used));
#endif
#ifndef KAT
#define KAT 0
#endif
#define IN (*c)
#define FK(i,n) for(int i=0;i<(int)(n);i+=1+kat) /* the known-answer pass takes every (KAT + 1)-th turn of the tree loop */
void cmp(const void*cv,const void*m,void*o,u32 p),bfm(u32*,u32*,u32*,u32*),bfe(u32*,u32*,u32*,u32*),bfx(u32*,u32*,u32*,u32*),bfy(u32*,u32*,u32*,u32*),tab(int,u32*,int,u32*),look(u32*,int,u32*,u32*),b1(u32*,u32*,u32*,u32*),b1e(u32*,u32*,u32*,u32*),mkT(u32*,u32),n64(u64*,const u64*,const u64*),pd2(L*,const L*,const L*),pd4(L*,const L*,const L*),trp(u32*,u32*),trq(u32*,u32*),xr(void*,const void*,int),cp8(void*,const void*,int),mat(u32*,u32,const u32*),mul(L*,const L*,const L*),kma(u64*,const u64*,const u64*),pm2(L*,const L*,const L*),g64(u64*,const u64*),b2r(u64*,const u64*),zap(void*,int);typedef void kn(void*,const void*,int,const void*);kn sv42,sv12;extern kn*const KN[32];L*PE;
#ifndef PB
#define PB 2
#endif
static NI void cpb(void*d,const void*s,u32 n){F(i,n)((volatile u8*)d)[i]=((u8*)s)[i];} static NI void cpw(void*d,const void*s,u32 n){F(i,n)((vu*)d)[i]=((u32*)s)[i];}
static inline void ad(L*r,const L*a){r->a^=a->a;r->b^=a->b;} static NI void mad(L*r,const L*a,const L*b){L t;mul(&t,a,b);ad(r,&t);} static NI void s2l(L*a){g64(&a->a,S2K);g64(&a->b,S2K+64);kma(&a->a,&a->b,X0+2);} static NI void l2s(L*a){kma(&a->a,&a->b,X0+2);g64(&a->a,S2K+128);g64(&a->b,S2K+192);}
static NI void p2l(L*a){L r={0,0};n64(&r.a,&a->a,NT);n64(&r.b,&a->b,NT+256);n64(&r.a,&r.b,NT+1024);*a=r;} static NI void l2p(L*a){L r={0,0};n64(&a->a,&a->b,NT+1024);n64(&r.a,&a->a,NT+512);n64(&r.b,&a->b,NT+768);*a=r;} // public values
static NI u64 emb(u32 t){u64 r=0;F(b,4)r^=NT[16*b+(t>>4*b&15)];return r;} static inline u32 om(u32 x){return OE[x&255]^BE[x>>8];} // public arguments
static inline u32 xt4(u32 a){return (a&0x7f7f7f7f)<<1^(a>>7&0x01010101)*27;} static inline u32 b7(u32 a){return a^xt4(xt4(xt4(xt4(xt4(a)))));} static inline u32 tw(u32 t){return t>>8|((t^b7(t>>8))&255)<<8;} // 21 a; y t
static NI u32 fs(u32 t,int j){u32 r=0;
#pragma unroll
 F(b,16)r^=(t>>b&1)*FS[16*j+b];return r;}
static NI void bf(void*x,const void*y,int n,u32 t,int v){u32 T[8];if(t>255)mkT(T,t),KN[16+(n&3)*4+v](x,y,n,T);else if(t>1||n&3)KN[(n&3)*4+v](x,y,n,TE+8*t);else if(t)xr(x,y,n);else if(v<2)xr(y,x,n);} // t public; t = 1 only with v = 2
#define ax(x,y,n,t) bf(x,y,n,t,2)
static void as(void*x,const void*y,int n,u32 t){u32 T[8];mkT(T,t);sv42(x,y,n,T);} static u32 ss(u32 a,u32 b){u32 T[8],z=0;mkT(T,a);sv12(&z,&b,1,T);return z;} // secret
static inline u32 e1(u32 a,u32 b){return a&&b?EX[LG[a]+LG[b]]:0;} static NI u32 sp(u32 a,u32 b){u32 l=e1(a&255,b&255),h=e1(a>>8,b>>8);return (l^h)|(l^TE[8*h+5]^e1((a^a>>8)&255,(b^b>>8)&255))<<8;} static u32 si(u32 t){u32 b=t>>8,a=(t^b^TE[8*b+5])&255,n=EX[255-LG[e1(a,t&255)^e1(b,b)]];return e1(a,n)|e1(b,n)<<8;} // public
static NI void ft(void*p,int lg,int base,int w,int v){u32*a=p;F(z,lg){int i=v?z:lg-1-z,h=w<<i;for(int j=0;j<1<<lg;j+=2<<i){u32*x=a+j*w,*y=x+h,t=om(base+j>>i);if(v>1)bf(y,x,h,t,1);else bf(x,y,h,t,v);}}} // 0 forward, 1 inverse, 2 transposed
static NI int fold(u32*t,u32*a,int lg,int n,int base,int w){int m=0;while(1<<m<n)m++;F(q,1<<lg-m){u32 x=1;F(i,lg-m)if(q>>i&1)x=sp(x,om(base>>m+i));ax(t,a+(q*w<<m),w<<m,x);}ft(t,m,base,w,0);return m;} // t += a mod the coset, then its values
static NI void tft(u32*a,int n,int lg,int base,int w,u32*t,int v){while(n<=1<<lg>>1)lg--;if(n==1<<lg)return ft(a,lg,base,w,v);int h=1<<--lg,r=(n-h)*w,m=0;u32*b=a+h*w,x=om(base>>lg);while(1<<m<n-h)m++;zap(t,4*w<<m);
 if(v){ft(a,lg,base,w,1);fold(t,a,lg,n-h,base+h,w);xr(b,t,r);tft(b,n-h,m,base+h,w,t,1);ax(a,b,r,x);}else{ax(a,b,r,x);xr(t,b,r);fold(t,a,lg,n-h,base+h,w);cpw(b,t,r);ft(a,lg,base,w,0);}}
static NI u32 m4(u32 a,u32 b){u32 r=0;_Pragma("unroll")F(i,8){r^=a&(b>>i&0x01010101)*255;a=xt4(a);}return r;} static NI u32 fr4(u32 a,int j){u32 r=0;_Pragma("unroll")F(i,8)r^=(a>>i&0x01010101)*FS[16*j+i];return r;} static inline u32 rl4(u32 a,int s){u32 m=(255>>s)*0x01010101u;return (a&m)<<s|(a&~m)>>(8-s);}
static NI u32 sb4(u32 x){u32 a=fr4(x,1),b=m4(a,x),c=fr4(b,2),d=m4(c,b);x=m4(m4(fr4(d,4),c),a);return x^rl4(x,1)^rl4(x,2)^rl4(x,3)^rl4(x,4);}
#define R32(x,n) ((x)>>(n)|(x)<<(32-(n)))
#define SR(i) (((i)+4*((i)%4))%16)
typedef struct{u32 d[3][16],n[3],nt,g,rt[16],x[8],key[8],y[8];u8 J[S+3&~3];}Rec;static Rec Q[2],*q_;static u32 bid[16],kat,c[CR][96]A8,kt[16*S]A8,ck[1][HW],hd[NH][HW],(*hp)[HW],m1[PT/4]A8,lane;u32 out;vu bad[2];static vu arm;
static struct{u32 zk[16],cv[8],lk[8];u16 fx[NP],pr[NR+7&~3];L sd,sl;u32 sn[4];vu sig;L w[NS][9],co[NS+36];}S_ A8;
static union{struct{u32 w[16>>LN_][96],T[256],st[16*LV+50],y[112],op[66];}t;struct{u8 v[4*XW];u16 q[N1*!LN_],pd[4*NP];}k;struct{u32 y[96],T[256],ac[EH][48],g[EH][16];}r;struct{u32 y[96],T[256],ac[8*YS][48];L h[NB][YS];}y;
 struct{L b[128],G[LN_?NB+48:GC?12:32];u16 h[N1*!LN_],mv[32],mc[32];u32 m[4*NA];}w;}U A8;_Static_assert(NPT*W1<=oA&&NPT*W2<=oB&&128*W2<=oG-128&&oO+8*NQ+544<=oM&&16*D1+784<=2048&&32*D1<=o2+16&&sizeof U.y<=sizeof U.w-16*NA,"room");
#define C (*c)
#define QQ (LN_?(u16*)(C+CS-XW-4*NQ)-N1:U.k.q)
#define DONE(n) S_.sig+=1<<n /* each stage signs off; emit tests the sum */
#define GG (GC?(L*)(C+oG-128):U.w.G)
#define m2 (C+o2)
#define m3 (U.w.m-16)
#define CE(q) ((u16*)c[(q)&31])[(q)>>5]
#define CH(i,r) ((u16*)c[i])[r]
static NI void same(const void*a,const void*b,int n){F(i,n)if(((vu*)a)[i]!=((vu*)b)[i])bad[0]=1;while(n--)if(((vu*)b)[n]^((vu*)a)[n])bad[1]=1;}
static NI u32 box(u8*x,u8*v,u32 s,int u,const u16*b,int m){u32 y=0;if(!m)y=sb4(s);if(!b){*(u32*)(x+u)=s;if(m)return*(u32*)(v+u);return*(u32*)(v+u)=y;}F(j,4){u=R0+(b[j]&511);if(u==NW)u=HO;x[u]=s>>8*j;if(m)y|=v[u]<<8*j;else v[u]=y>>8*j;}return y;}
static NI void aes(u8*x,u8*v,u32*o,int m,int n){u32 w[60],k=m&1?0:0x63636363;F(q,n){if(q==0||q==NZ){u32 rc=~m&1;cpb(w,v+W0+(q?32:0),32);for(int i=8;i<60;i++){u32 t=w[i-1];if(i%4==0){if(i%8==0)t=R32(t,8);t=box(x,v,t,R0+(q?44:-8)+i,0,m)^k;if(i%8==0)t^=rc,rc*=2;}w[i]=t^w[i-8];}}
  u32*s=o+4*q,y[4];F(i,4)s[i]=w[i]^((q<NZ?q:q-NZ)>>i&~m&1);for(int r=1;r<15;r++){F(i,4)y[i]=box(x,v,s[i],192*q+16*r-48+4*i,r<3?BX+32*q+16*r-16+4*i:0,m);
  F(i,4){u32 a=y[i]&255|y[(i+1)&3]&0xff00|y[(i+2)&3]&0xff0000|y[(i+3)&3]&0xff000000,b=R32(a,8);s[i]=w[4*r+i]^k^(r<14?xt4(a^b)^b^R32(a,16)^R32(a,24):a);}}if(q==2&&HO>0)s[3]&=0xffffff;}zap(w,240);}
static NI void b2c(const u64*w,u64*o){static const u64 I[8]={0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179};u64 v[16];cp8(v,I,16);cp8(v+8,I,16);*v^=0x01010040;v[12]^=128;v[14]=~v[14];b2r(v,w);xr(v,I,16);xr(v,v+8,16);*v^=0x01010040;cp8(o,v,16);}
static NI void gin(u32*m,int role,const void*d,int n){const u8*p=d;int k=(n-1)/80,r=n-80*k;u32 a=role?1:4,t=256|a|r<<16,y[16]A8;zap(m,128);cpw(m+2,RO+40*role,10);cpb(m+12,p,r);p+=r;F(i,k)*m=t,m[1]=i,b2c((u64*)m,(u64*)y),cpw(m+2,y,10),cpb(m+12,p,80),p+=80,t=a;*m=t|512;m[1]=0;} // G: m = the last call
static NI void gk(u32*o,int role,const void*d,int n){u32 m[32]A8;gin(m,role,d,n);b2c((u64*)m,(u64*)m);cpw(o,m,8);zap(m,128);}
static NI void gen(u32*o,int role,const u32*sd,const void*nm){u32 b[24]A8;cpw(b,sd,8);cpw(b+8,PID,8);cpw(b+16,nm,8);gk(o,role,b,96);zap(b,96);}
static NI void link(L*o){F(q,NQ)s2l(o+q);F(i,NK)F(j,NZ)mad(o+NZ+i,o+j,(L*)MU+i+j);}
static int PJ(int q){return q<2?8*q:(q-2)%16;}
static NI void tp(u32*s,u32 n){zap(s,200);s[32]=n;s[33]=0x9ff80800;is(s+32,s+32,1);cp8(s,S_.cv,8);kfa(s);} static NI void tape(u32*o,u32 n,int k){u32 s[50]A8;for(tp(s,n);ul(o,s,k<17?k:17),k>17;k-=17)o+=34,kfa(s);zap(s,200);} // h[tp + n](tk), k lanes
static NI void fill(int i,u32*o){tape(o,i,(NR+3)/4);for(int r=NR;r<192;r++)((u16*)o)[r]=0;}
static NI void table(void){F(i,32)fill(i,c[i]);F(i,NW/2)CE(i)=((u16*)U.k.v)[i];F(a,NP)CE(PC+18*NP+a)^=S_.fx[a];F(i,N1)CE(32*RU+i)=QQ[i];for(int i=32;i<D1;i++)fill(i,c[i]);F(r,8){u32 z=0;F(j,32)z^=CH(j,ROWS+r);CH(31,ROWS+r)^=z;}ft(c,5,0,96,1);DONE(1);}
static NI void pads(u16*o,int a){u32 b[50]A8;int z=-1;F(q,34){int p=PC+q*NP+a;if(p%32!=z)tp(b,z=p%32),ul(b,b,17);o[q]=fs(((u16*)b)[p/32],PJ(q));}zap(b,200);}
static NI void keys(void){struct{u8 x[N1];L o[NQ];}*w=(void*)(C+CS-XW-4*NQ);u8*v=U.k.v;cpw(q_->x,IN+32,8);q_->g=IN[64];cpw(IN+8,TY,8);gk(S_.cv,1,IN,288);is(S_.cv,S_.cv,4);cpw(S_.zk,IN+16,16);cpb(v+W0,IN+16,64);aes(w->x,v,(u32*)w->o,0,NQ);
cpw(q_->y,w->o,8);link(w->o);F(i,NK)l2s(w->o+NZ+i);cpw(m1,w->o+NZ,4*NK);DONE(0);}
static NI void cells(void){keys();struct{u8 x[N1];}*w=(void*)(C+CS-XW-4*NQ);u8*v=U.k.v;u32*X=*c,b[20];u16*pd=U.k.pd;F(a,NP){u32 g[3]={0};pads((u16*)b,a);F(q,34)g[(q+14)/16]^=((u16*)b)[q];pd[4*a]=g[0];pd[4*a+1]=g[1];S_.fx[a]=(pd[4*a+2]=ss(g[0],g[1]))^g[2];}
 F(p,N1/4){u32 x=((u32*)w->x)[p],y=((u32*)v)[p];y=rl4(y,1)^rl4(y,3)^rl4(y,6);u32 e=fr4(y,7),f=fr4(y,1),g=fr4(x,7);F(j,4){int u=4*p+j,m=-(u<NG);X[2*u]=(x&255|(e&255)<<16|f<<24)&m;X[2*u+1]=(g&255|(y&255)<<8)&m;x>>=8;y>>=8;e>>=8;f>>=8;g>>=8;}}
 F(a,NP)X[2*(N1-NP+a)]=((u32*)pd)[2*a],X[2*(N1-NP+a)+1]=pd[4*a+2];F(a,NB)ft(X+64*a,5,32*a,2,1);tft(X,NB,7,0,64,X+2*N1,1);tft(X,NB,7,BO,64,X+2*N1,0);
 F(a,NB){u32*e=X+64*a,*y=X+2*N1;u16*o=QQ+32*a;F(j,32)y[j]=e[2*j];ft(y,5,32*(a+BO),1,0);F(j,32)y[j]=ss(y[j]&65535,y[j]>>16);ft(y,5,32*(a+BO),1,1);F(j,32)((u16*)b)[j]=y[j]^e[2*j+1];zap(o,64);ax(o,b,16,IZ[a]);}table();}
static NI void fin_(u32*s,int n,u32 lo,u32 hi,u32*o){u32 w[2]={lo,hi|0x9f<<24};if(n>32)kfa(s);il(s+32,w,1);kfa(s);ul(o,s,8);} static NI int ab(u32*s,int n,const u32*y,int k){F(i,k){il(s+n,y+2*i,1);if((n+=2)>33)kfa(s),n=0;}return n;} // h: data, zero fill, number and tag in lane 16
static inline void leaf(u32*s,u32*y){y[34*LC-2]=TG[0];y[34*LC-1]=TG[1];cp8(s,y,32);s[32]=y[32];s[33]=y[33];zap(s+34,64);for(int i=1;kfo(s,s,i<LC?25:8),i<LC;i++)y+=34,xr(s,y,32),s[32]^=y[32],s[33]^=y[33];}
static inline void node(u32*s,int v){s[32]=TG[2*v+2];s[33]=TG[2*v+3];zap(s+34,64);kfo(s,s,8);}
extern void(*const SH[14])(u32*,u32*,int);static NI void step(int m){for(int i=4;i<7;i++)if(m+5>i)for(int b=0;b+(1<<i)<D1;b+=2<<i){int n=D1-b-(1<<i);SH[2*m-(i<5?1:2*i-8)](c[b],c[b+(1<<i)],16*(n<1<<i?n:1<<i)-1);}} // W_i += W_i(om(32 (2^m - 1))), i = 4..6
static const u32 IV[8];static NI void image(u32*w,const u32*p,const u32*e){u32 s[9][8],k=0;for(u32 n=0;p<e;n++){cp8(s[k],IV,8);for(u32 f=1;~f&2;p+=16)f=f&1|(p+16==e?n?2:10:f>239?2:0)|f+16&496,cmp(s[k],p,s[k],n<<16|(f&11)<<8|64),f&=~1;for(u32 t=n+1;p<e?~t&1:k;t>>=1)k--,cmp(IV,s[k],s[k],(p<e||k?4:12)<<8|64);k++;}cpw(w,s,8);} // BLAKE3-256, whole call; 64 | length <= 256 KiB
static void dig(u32*h){image(h,(u32*)PORT,(u32*)PORT+PW);} static NI void go(void){if(bad[0]|LIVE()|~arm)return;if(!bad[1])STROBE(bad[0]|bad[1]|~arm),out+=CK;}
static NI void emit(const u32*p,int n,int st,u32*r,int v){for(u32 h[8];n>0;n-=st,p+=st,r+=HW){zap((void*)PORT,CK);cpw((u32*)PORT,p,n<st?n:st);dig(h);if(v)same(h,r,HW),go();else cpw(r,h,HW);}zap((void*)PORT,CK);} // v = 0 records, 1 compares and strobes
enum{H=16+ROWS+1&~1};static NI void open(int cs,u32*r){u32 j=Q[1].J[cs],*top=kt+16*cs;if(j>15)bad[0]=1;u32*y=U.t.y,*st=U.t.st,*o=*U.t.w,*p=(u32*)PORT;cpw(o,p,H/2);cpw(o+H/2,U.t.op,OW-H/2);zap(y,448);is(y,o,OW/2);leaf(st,y); // the port holds salt, column, nodes; op the derived entries
 F(v,LV){if(j>>v&1)cp8(st+16,st,16);is(st+16*(~j>>v&1),v<LS?p+H/2+16*v:top,8);node(st,v);}ul(st,st,8);same(st,top,16);for(int i=H/2+16*LS;i<PW;i++)if(PORT[i])bad[0]=bad[1]=1;if(Q->J[cs]>>4)bad[1]=1;Q->J[cs]=Q[1].J[cs]=255;go();}
static NI void tree(int md,int kat){vu nt=0;u32(*w)[96]=U.t.w,*y=U.t.y,*T=U.t.T,*st=U.t.st,*rs=U.t.op,t[16],sl[50]A8,*o,*r=*ck,n;zap(&U,sizeof U);F(i,D1)is(y,c[i],48),trq(c[i],y),trq(c[i]+48,y+48);if(md<2)tape(q_->key,1<<13,4),n=ab(rs,0,m1,PT/8);MK(22); // 0, 1: lanes A, B; 2: the opened halves
 FK(cs,N/16){int b=16*cs+32,J=md>1?Q->J[cs]:255,lo=0,hi=16;u32*a=kt+16*cs;o=md>1?(u32*)PORT+H/2-OW:rs+50-OW;if(~cs&1)step(1+__builtin_ctz(cs/2+1));nt++;if(md>1&&J>254)continue;if(!LN_)cp8(w,c,16*96);if(cs&1)xr(LN_?c:w,c[16],16*96);
  for(int e=lo;e<hi;e++){if(e==lo||LN_&&e==8){int z=LN_*e;if(LN_){cp8(w,c,8*96);mat(t,om(b+e>>3),TW4);F(f,16)bfx(*w+48*f,c[8]+48*f,t,T);}for(int i=3-LN_;i>=0;i--)for(int j=i>2?0:e;j<(LN_?e+8:hi);j+=2<<i){u32 x=om(b+j>>i);mat(t,x,TW4);F(f,2<<i)(x>>8?bfy:bfe)(w[j-z]+48*f,w[j-z+(1<<i)]+48*f,t,T);}}
  int p=e,j=J,v=0;if(e%4==0)tp(sl,4096+4*cs+e/4);cp8(y,sl+e%4*8,8);trp(y+8,w[e&15>>LN_]);trp(y+56,w[e&15>>LN_]+48);if(16*cs+e==35)ul((u32*)S_.pr,y+8,(NR+3)/4);if(md<2||p!=j)leaf(st,y);else ul(y,y,OW/2),cpw((u32*)PORT,y,H/2),cpw(rs,y+H/2,OW-H/2);
   for(;v<LV;p>>=1,j>>=1,v++){if(p==(j^1)&&(md>1||v>2))ul(o+OW+16*(v%LS),st,8);if(~p&1)break;st-=16;if(md<2||p>>1!=j>>1)node(st,v);}if(v<LV)st+=16;}if(LN_&cs)xr(c,c[16],16*96);
  if(md>1)open(cs,r),r+=HW;else{ul(a,st,8);n=ab(rs,n,a,8);if(J<255)cpw(r,st,HW),r+=HW,cpw(a,o+OW,16);}}
 q_->nt=nt;DONE(2);if(md<2){fin_(rs,n,0,248<<16|5<<8,q_->rt);F(m,7)if((N/32^N/64)>>m&1)step(m+1);F(i,D1)trp(y,c[i]),trp(y+48,c[i]+48),ul(c[i],y,48);}}
static NI void tops(void){u32*rs=U.t.op,*h=C+oM+256;emit(kt,16*S,144,h,0);zap(rs,200);fin_(rs,ab(rs,ab(rs,0,m1,PT/8),kt,8*S),0,248<<16|5<<8,C);if(lane)same(C,Q->rt,16);emit(kt,16*S,144,h,lane);}_Static_assert(LV==4&&RU<69&&H/2+16*LS<=PW,"LV");
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static inline __attribute__((always_inline)) void rnd_(Rec*r,int i,u32*co,int nc){u32 s[50]A8,*t=co,b[34]A8,o[16]A8,*d=r->d[i];zap(s,200);if(i)fin_(s,ab(s,ab(s,0,r->x,4),(i>1?m3:m2)+16,i>1?2*NA:M2/8),i+1,248<<16|6<<8,o),is(s,d-16,8),is(s+16,o,8),zap(s+32,72);else is(s,r->key,4),is(s+8,r->x,4),is(s+16,r->rt,8),zap(S_.lk,32);
 zap(t,320);cpw(t,TY,8);cpw(t+8,r->x,8);cpw(t+16,S_.lk,8);t[24]=i+1;t[25]=r->g;F(j,i)cpw(t+32+16*j,r->d[j],15);gin(b,0,t,188+64*i);
 o[0]=0;o[1]=0x9ff00001+i+(i?0:r->g<<4);is(s+32,o,1);kfo(t,s,8);ul(d,t,8);cp8(b+17,d,16);b2c((u64*)b,(u64*)o);
 r->n[i]=0;cpw(S_.lk,o+8,8);F(j,nc)b[1]=j+1,b2c((u64*)b,(u64*)co+8*j);}
static inline __attribute__((always_inline)) void pos_(Rec*r,u32*co){u8 a[S];F(i,S)a[i]=i,r->J[i]=255;F(i,LO){u16*p=(u16*)co+3*i;u32 x=i+((u64)(p[0]|(u32)p[1]<<16)*(S-i)>>32),y=a[x];a[x]=a[i];r->J[y]=p[2]&(1<<LV)-1;}}
static NI void rnA(Rec*r,int i,u32*co,int n){rnd_(r,i,co,n);if(i>1)pos_(r,co);} static NI void rnB(Rec*r,int i,u32*co,int n){rnd_(r,i,co,n);if(i>1)pos_(r,co);} // two texts
#define rnd (lane?rnB:rnA)
static NI void row(u32*o,int r){u32*y=U.r.y;zap(y,192);F(i,D1)((u16*)y)[i]=CH(i,r);is(y+48,y,24);trq(o,y+48);} static NI void col(u16*o,int st,u32*a){u32*y=U.r.y;trp(y,a);ul(y,y,24);F(i,D1)o[i*st]=((u16*)y)[i];}
static NI void lag(L*o,int st,L*w,const L*th){mul(o,w+6,th);for(int i=4;i>=0;i--)for(int j=0;j<32;j+=2<<i){L x=w[i],*a=o+j*st,*b=a+(st<<i);x.a^=emb(OE[j>>i]);mul(b,a,&x);ad(a,b);}} // th Z(r) / (r + om(j))
static NI void sq(L*a,int n){while(n--)mul(a,a,a);} static const L ONE={1,0},Z={0,0};
static const u32 ZW[16];static NI void probe(u32*o,const void*p,int st,int n,int w){u32 b[16];F(i,n){cpb(b,(u8*)p+st*i,st);ax(o,b,w,N67[i]);}} // o += value at om(67), second text
static NI void tail(L*ef){F(z,2*NS-1){L x=Z,y=Z;F(i,NS){u32 g=1;F(j,NS)if(j!=i)g=sp(g,sp(OE[z^j],si(OE[i^j])));ax(&x,ef+i,4,g);ax(&y,ef+NS+i,4,g);}s2l(&x);s2l(&y);mul(&x,&x,&y);l2s(&x);ef[2*NS+z]=x;}}
static NI void hb(u16*e,int a){if(a>=0)cp8(e,U.w.mc,16);F(z,5){int i=a<0?z:4-z;for(int j=0;j<32;j+=2<<i){u32 x=om((a<0?j:32*a+j)>>i);F(q,1<<i){u16*u=e+j+q,*v=u+(1<<i);if(a<0)*v^=*u;*u^=sp(*v,x);if(a>=0)*v^=*u;}}}if(a>=0)F(j,32)e[j]=sp(ID[a],si(e[j]^OE[a]));} // 1 / (m Z') on block a
#define HB(a) (LN_?hb(hh,a),hh-32*(a):U.w.h)
static NI void parts(void){struct{u8 x[4*XW],va[4*XW],xa[4*XW],v[4*XW];u32 m[oO-o2];L o[NQ],oa[NQ];u32 b[34][16];}*w=(void*)c;u8*v=w->v;u16*h=U.w.h,*mv=U.w.mv,*mc=U.w.mc,hh[32]A8;u32(*b)[16]=w->b,(*ac)[48]=(void*)(C+oM+16*D1),*T=ac[11],t[16],(*zq)[16]=(void*)U.w.b,(*uu)[20]=(void*)c,(*pp)[16]=(void*)(C+640);F(a,32)mv[a]=1;
 F(s,NS){L*p=S_.w[s],*f=(L*)T,x;zap(f,144);*f=ONE;x=*p;F(j,8){for(int i=j+1;i>0;i--)mad(f+i,f+i-1,&x);L y=x;l2p(&y);x=Z;F(i,8)ax(&x,P16+2*i,4,((u16*)&y)[i]);p2l(&x);}F(i,9)l2p(f+i);F(a,32){u32 z=1;F(i,8)z=sp(z,OE[a])^(u16)f[i+1].a;mv[a]=sp(mv[a],z);}lag((L*)b+s,4,p,&ONE);}
 zap(zq,2048);F(a,32){L*p=(L*)b+4*a;F(s,NS)l2p(p+s);ax(zq[a],p,4*NS,mv[a]);mc[a]=mv[a];}ft(zq,5,0,16,1);
 hb(mc,-1);if(!LN_)F(a,NB)hb(h+32*a,a);MK(30);
 v[W0-1]=0;cpb(v+W0,S_.zk,64);aes(w->x,v,(u32*)w->o,0,NQ);F(i,NW/2){u32 x=((u16*)v)[i];((u16*)w->va)[i]=x<<8^x>>8^b7(x&255);}aes(w->xa,w->va,(u32*)w->oa,1,NQ);
 zap(ac,2112);zap(T,1024);MK(31);
 F(a,(NG+31)/32){h=HB(a);F(j,32){int u=32*a+j;u32 x=w->va[u]|v[u]<<8|w->xa[u]<<16|w->x[u]<<24,y=u<NG?h[u]:0;
#pragma unroll
   F(i,16)b[j][i]=x&-(y>>i&1);}
  F(i,5)for(int j=0;j<32;j+=2<<i){mat(t,om(32*a+j>>i),TW4);xr(b[j],b[j+(1<<i)],16<<i);F(e,1<<i)(32*a+j>>i+8?b1:b1e)(b[j+e+(1<<i)],b[j+e],t,T);}xr(ac,b,512);}MK(32);h=HB(NB-1);zap(uu,2560);F(a,NP){pads((u16*)b,a);ax(uu[32-NP+a],b,20,h[N1-NP+a]);}ft(uu,5,N1-32,20,2);
 u16(*sb)[32]=(void*)pp;F(g,11){F(i,48)T[i]=ac[g][i%3*16+i/3];trp(T+48,T);ul(T,T+48,24);F(i,96)if(3*g+i/32<32)sb[i%4*8+i/4%8][3*g+i/32]=((u16*)T)[i];}
 zap(b,34*64);F(j,16){zap(t,64);F(i,16){ax(t,sb[i],16,FS[16*j+i]);if(j%8%7==0)ax(b[j&1?18+j:j/8],sb[16+i],16,sp(FS[16*j+i],j&1?C7:CI));}ax(b[2+j],t,16,SD[j%8]);ax(b[18+j],t,16,SD[8+j%8]);}
 zap(pp,34*64);F(q,34)if(q!=18)F(a,32)as(pp[q],zq[a],4*NS,((u16*)b[q])[a]^((u16*)uu[a])[q]);MK(33);
 F(i,8*NQ){u32 x=((u16*)w->o)[i],y=((u16*)w->oa)[i]^b7(x);((u16*)w->oa)[i]=(y&255|(x&255)<<8)^tw(y>>8|x&0xff00);}link(w->oa);cpw(w->o+NZ,m1,4*NK);F(i,NCL)s2l(w->o+C0+i);L*ef=(L*)b;
 F(s,NS){L*p=(L*)pp+s,x,y[3]={0},u=Z,v=Z;mul(&x,S_.w[s]+7,S_.w[s]+7);F(i,NCL)mad(&u,&x,w->oa+C0+i),mad(&v,&x,w->o+C0+i),mul(&x,&x,S_.w[s]);l2s(&u);ax(p+104,&u,4,CI);F(q,34)ad(y+(q+14)/16,p+4*q);ef[s]=*y;ef[NS+s]=y[1];s2l(y);s2l(y+1);mad(&v,y,y+1);l2s(&v);ad(&v,y+2);p[72]=v;
  F(q,Q3){int j=PJ(q);x=p[4*q];if(j){x=Z;F(i,8)as(&x,PK+16*j+2*i,4,fs(((u16*)(p+4*q))[i],16-j));}cpb((u8*)(m2+16)+MR+16*(Q3*s+q),&x,16);}}
 tail(ef);cpb((u8*)(m2+16)+MR+16*Q3*NS,ef,64*NS-16);}
static NI void t12(void){L*p=(L*)(m2+16+MR/4),*t=p+Q3*NS,*e=(L*)c,x,y;F(s,NS)F(z,2){x=Z;for(int j=z?17:1;j>=2*z;j--)sq(&x,z?1:8),y=p[Q3*s+j],s2l(&y),ad(&x,&y);l2s(&x);same(&x,t+NS*z+s,4);e[2*s+z]=e[8+2*s+z]=x;}ft(e+8,2,0,8,1);ft(e+8,2,4,8,0);F(z,7)s2l(e+2*z),s2l(e+2*z+1),mul(&x,e+2*z,e+2*z+1),l2s(&x),same(&x,t+8+z,4);DONE(4);} // the tail, from the staged parts, second text
static u32 ev(u32 x){x&=0x55555555;x=(x|x>>1)&0x33333333;x=(x|x>>2)&0x0f0f0f0f;x=(x|x>>4)&0x00ff00ff;return (x|x>>8)&0xffff;} static NI u32 e2(u64 x){return ev(x)|ev(x>>32)<<16;}
static NI void rt(L*r,L*a){L e={e2(a->a),e2(a->b)},o={e2(a->a>>1),e2(a->b>>1)};kma(&e.a,&o.a,SQ);kma(&e.b,&o.b,SQ);r->a=e.a;r->b=0;kma(&r->a,SQ+1,&e.b);kma(&r->b,SQ+2,&e.b);}
static NI void tabs(L*M,const L*a,int j){L x[8];F(i,8)x[i]=((L*)PK)[8*j+i],p2l(x+i),mul(x+i,x+i,a),l2p(x+i);F(i,16)ax(M+8*i,x,32,FS[16*(16-j)+i]);}
static NI void t3(L*T,L*M){F(i,128){int b=1<<i%PB;L*t=T+(i/PB*2<<PB);if(b<2)*t=Z;F(v,b)t[2*(v+b)]=t[2*v],ad(t+2*(v+b),M+i%16*8+i/16);}zap(M,2048);}
#define pm(o,x) (PB>2?pd4:pd2)(o,M,x)
static NI void lam(L*o,int a){u16 hh[32]A8,*h=HB(a);cp8(o,GG,128);ft(o,5,32*a,4,0);F(j,32)ax(o+j,o+j,4,h[32*a+j]^1);if(~S_.sn[a/32]>>a%32&1)F(j,32)ad(&S_.sl,o+j);S_.sn[a/32]|=1<<a%32;}
static NI void mct(const L*g_,L*o,const u16*b){const u32*g=(u32*)g_;F(q,4)F(k,4){const u32*a=g+16*q+k;u32 s=a[0]^a[4]^a[8]^a[12];F(j,4){int i=SR(4*q+j);((u32*)(o+(b?b[i]&511:i)))[k]^=s^a[4*j]^xt4(a[4*j]^a[4*(j+3&3)]);}}}
static NI void ext(void*o,void*a,int q,int w){if(NPT-32*q>31)return cp8(o,a,32*w),ft(o,5,32*q,w,0);zap(o,128*w);fold(o,a,5,NPT-32*q<32?NPT-32*q:32,32*q,w);}
static NI void wrow(L*a,int r,int w){L*e=a;F(z,NPT){if(z==32)ft(a,5,0,12,1);if(z&&z%32==0)ext(e=a+96,a,z/32,12);F(i,3)as(m3+16+4*z,e+z%32*3+i,4,((u16*)c)[2*w*z+r+i]);}}
static NI void rows(int r0,int n,int w,const u16*v){u32 b[50]A8;zap(c,512*w);F(i,D1){if(i>31||r0)tp(b,i),ul(b,b,17);F(r,n){int q=32*(r0+r)+i,p=q-PC-18*NP;u32 x=((u16*)b)[r0+r];if(i<32)x=q<NW/2?v[q]:p>=0&&p<NP?x^S_.fx[p]:x;((u16*)c)[2*w*i+r]=x;}}zap(b,200);ft(c,5,0,w,1);ft(c,7,0,w,0);F(r,n)((u16*)b)[r]=((u16*)c)[134*w+r]^S_.pr[r0+r];F(i,2)same(b+16*i,ZW,16);} // values of rows r0.. on the points 0..127, rebuilt
static NI void pair(L*o,int st,L*g,int n){u32 T[8];mkT(T,0x121);F(i,n){sv42(g+2*i+1,g+2*i,4,T);o[i*st]=g[2*i+1];}}
static NI void last(void){L*th=S_.co,*ep=th+NS,*V=(L*)(m3+16),*M=(L*)(C+oM),*K=(L*)c,*b=U.w.b,x,y,*k=(L*)(C+oK),*g=(L*)(C+oG),*A=(L*)(C+oA),*cw=(L*)(C+oC),d[2];u32*Y=(u32*)M;PE=M+512;
 cpw(g,C+3*XW,XW);zap(Y+16*D1,64*(128-D1));ft(Y,7,0,16,0);L tp=V[NA-1];tft((u32*)V,NPT,7,0,4,C,0);cpb(d,S_.pr+RQ,32);ax(d+1,d,4,OE[2]);same(d+1,V+67,4);F(s,NS)same(S_.w[s]+8,M+268+s,4);
 F(s,NS){mul(b+s,th+s,ep+18);F(i,5)F(j,1<<i)mul(b+4*(j+(1<<i))+s,b+4*j+s,S_.w[s]+i);}F(i,128)l2p(b+i);
 F(z,NPT){if(z==32)ft(b,5,0,16,1);if(z&&z%32==0)ext(K,b,z/32,16);y=Z;F(s,NS){x=(z<32?b:K)[z%32*4+s];p2l(&x);s2l(M+4*z+s);mad(&y,&x,M+4*z+s);}l2s(&y);ad(V+z,&y);}
MK(41);
 zap(K,512);F(s,NS)lag(b,1,S_.w[s],th+s),xr(K,b,128);zap(GG,512);F(a,32)l2p(K+a),ax(GG+a,K+a,4,U.w.mv[a]);ft(GG,5,0,4,1);
 rows(0,3*NQ,W1,(u16*)g);zap(b,2048);F(j,16){x=Z;F(z,2){u64 e=emb(fs(SD[8*z+j%8],16-j));kma(&x.a,&ep[2+16*z+j].a,&e);kma(&x.b,&ep[2+16*z+j].b,&e);}tabs(b,&x,j);}t3(M,b);tabs(b,ep,0);tabs(b,ep+1,8);tabs(b,ep+25,7);tabs(b,ep+33,15);ax(b,b,512,CI^1);t3(M+1,b);
 zap(cw,16*NQ);F(s,NS){mul(&x,S_.w[s]+7,S_.w[s]+7);mul(&x,&x,th+s);F(i,NCL)ad(cw+C0+i,&x),mul(&x,&x,S_.w[s]);mul(S_.w[s]+7,&x,ep+18);}F(i,NK)F(j,NZ)mad(cw+j,cw+NZ+i,(L*)MU+i+j);MK(42);
 cpw(b+64,(u8*)g+R0,NI_/4+1);zap(g,16*NI_+16);L cs=Z,c1=Z;F(q_,NQ){int q=(q_+NZ)%NQ;const u16*B=BX+32*q;L*u=A+96,*t=b+96;int z=q>=NZ;
  if(q==0||q==NZ){int n=*B&255,la=-1;zap(k,3840);F(i,NG-R0)if((i<52*KQ?i/52:i>=(BX[32*NZ]&255))==z){if(i/32!=la)lam(b,6*NQ+(la=i/32));pm(d,b+i%32);ad(g+i,d);*(i<52*KQ?k+28+i%52/4*16+(i+1-(i%52>>2&1))%4:A+i-n)=d[1];if(i<52*KQ)ad(&cs,d+1);}if(z&&HO>0)lam(b,HO/32),pm(d,b+HO%32),g[NI_]=*d,A[NI_-n]=d[1];
   for(const u16*p=B;p<BX+32*(z?NQ:NZ);p+=32){F(i,32)t[i]=p[i]>>15?A[(p[i]&511)-n]:Z;xr(k,t,128);mct(t+16,g,p);if(p>B)F(i,3)ad(&c1,t+4*i);}}
  mul(&x,cw+q,ep+18);y=cw[q];F(i,8)rt(&y,&y);mul(&y,&y,ep+26);F(i,16){L*a=t+i;*a=((L*)PK)[i/2+i%2*64];p2l(a);mul(a,a,i&1?&y:&x);l2p(a);if(i&1)ad(a-1,a),ax(a,a,4,32),ax(a,a-1,4,256);}ax(t,t,64,CI^1);int ho=q==2&&HO>0;if(ho)t[15]=Z;xr(k+224,t,64);
  for(int r=11;r>=0;r--){L*o=b+r%4*16;if(r&1)lam(u,6*q+r/2);zap(o,256);if(r>10)F(i,16)o[SR(i)]=t[i];else mct(t,o,0);F(i,16)pm(d,u+r%2*16+i),ad(o+i,d),t[i]=d[1];if(ho&&r>10)o[11]=g[NI_],t[11]=Z;xr(k+16*r+32,t,64);if(r%4==0)pair(A+r/4,3,b,32);}mct(t,g,B+16);wrow(A,3*q,W1);
  if(q==NZ-1||q==NQ-1){F(i,224)ad(&cs,k+16+i);for(int i=59;i>7;i--){xr(k+4*i-32,k+4*i,16),xr(i%4?k+4*i-4:g+52*z+i-8,k+4*i,16);if(i%4==0)F(j,4)ad(&cs,k+4*i+j);if(i%8==0)ax(&c1,k+4*i,4,1<<i/8-1);}xr(g+W0-R0+32*z,k,128);}}pair(g,1,g,NI_/2);MK(43);rows(3*NQ,RU-3*NQ,W2,(u16*)(b+64)-R0/2);A=(L*)(C+oB);
 lam(M,NB-1);F(a,32)p2l(M+a);F(i,480)rt(M+32+i,M+i);F(i,(RU+2)/3*96-R0/2){int p=i+R0/2-PC,q=p/NP,n=i-NI_/2;L*o=A+i%32*3+i/32%3;if(n<0)*o=g[i];else if(p<0||q>33)*o=Z;else mul(o,ep+q,M+32*PJ(q)+32-NP+p%NP),l2p(o);if(i%96==95)wrow(A,i/96*3,W2);}
 x=Z;F(s,NS)ad(&x,th+s);l2s(&x);same(&x,&S_.sl,4);x=V[67];tft((u32*)V,NPT,7,0,4,(u32*)M,1);probe((u32*)&x,V,16,NA,4);same(&x,ZW,4);same(&tp,V+NA-1,4);ax(&c1,&cs,4,0x63);ax(&S_.sd,&c1,4,256);same(&S_.sd,V+31,4);DONE(6);}
static NI void blk(L*o,int st,L*w,const L*z,int bo){for(int m=6,b=0;m>=0;m--)if(NB>>m&1){L*h=o+b*st,x;*h=*z;F(n,7)if(NB>>n&1&&n!=m)x=w[n],x.a^=emb(OE[(bo+NB>>n)-1]),mul(h,h,&x);for(int i=m-1;i>=0;i--)for(int j=0;j<1<<m;j+=2<<i){L*a=h+j*st;x=w[i];x.a^=emb(OE[bo+b+j>>i]);mul(&x,a,&x);ad(a,&x);if(!st)break;a[st<<i]=x;}if(!st)break;b+=1<<m;}} // o_a = z prod_(c != a)(w_0 + om(bo + c)); st = 0: a = 0 alone
static NI void coin(int v){if(v)F(i,NS+34)p2l(S_.co+i);else F(s,NS){L*p=S_.w[s];u32 t=0;cpb(p,(u16*)S_.co+NR-1+8*s,16);F(i,8)t^=sp(((u16*)p)[i],TR[i]);ax(p,X0+3,4,(t^s+1)&(1<<TB)-1);p2l(p);}}
static NI void rd0(void){rnd(q_,0,(u32*)S_.co,(2*NR+16*NS+61)/64);coin(0);DONE(3);} static NI void rd1(void){rnd(q_,1,(u32*)S_.co,(NS+37)/4);coin(1);DONE(5);} static NI void r2A(Rec*r){rnA(r,2,C,(6*LO+63)/64);S_.sig|=128;} static NI void r2B(Rec*r){rnB(r,2,C,(6*LO+63)/64);S_.sig|=128;} // the known answer runs these very calls
static NI void sg(u32 x){same(&x,(u32*)&S_.sig,1);} static NI void em2(void){sg(31);emit(m2+16,M2/4,PW,*hp,lane);} static NI void em3(void){sg(127);emit(m3+16,4*NA,PW,hp[(M2+CK-1)/CK],lane);}
static NI void fin(Rec*r,int v){(v?r2B:r2A)(r);cpw(C,r->key,8);cpw(C+8,r,51);cpw(C+59,m1,PT/4);sg(255);emit(C,59+PT/4,PW,hp[NH-1],v);}
static NI void middle(void){u32*T=U.r.T,*co=(u32*)S_.co,y[48];L x,f;rd0();MK(4);zap(T,1024);for(int o=0;o<ETA;o+=EH){u16*G=(u16*)co+o;F(e,EH)row(U.r.ac[e],NC+o+e),mat(U.r.g[e],G[e],TW4);
 F(r,NC){row(y,r);tab(0,y,0,T);F(e,EH)look(U.r.ac[e],0,U.r.g[(e+r)%EH],T);mat(U.r.g[r%EH],G[EH+r],TW4);}F(e,EH)col(&CH(0,NC+o+e),192,U.r.ac[e]);}
 zap(m3+16,16*NA);F(i,D1){L*m=(L*)(m3+16)+i;cpb(&x,&CH(i,ROWS),16);cpb(&f,&CH(i,RQ),16);ad(m,&x);ad(m+32,&f);if(i&32)ad(m,&f);}MK(6);
 F(s,NS){L*p=S_.w[s];F(i,5)mul(p+i+1,p+i,p+i),ad(p+i+1,p+i);L w[7];*w=p[5];F(i,6)mul(w+i+1,w+i,w+i),ad(w+i+1,w+i);blk(p+6,0,w,&ONE,0);mul(p+7,p+6,w);blk(U.y.h[0]+s%YS,YS,w,p+7,BO);w[1]=Z;F(a,NB)l2p(U.y.h[a]+s%YS),as(p+8,U.y.h[a]+s%YS,4,ss(ID[a],S_.pr[RU+a])),as(w+1,U.y.h[a]+s%YS,4,ID[a]);s2l(w+1);same(w+1,p+7,4);x=ONE;F(a,NB)f=*w,f.a^=emb(OE[a]),mul(&x,&x,&f);same(&x,p+7,4);
  if(s%YS==YS-1){zap(U.y.ac,1536*YS);F(a,NB){row(y,RU+a);tab(0,y,0,T);F(e,8*YS)mat(y,sp(((u16*)U.y.h[a])[e],ID[a]),TW4),look(U.y.ac[e],0,y,T);}F(e,8*YS)col(&CH(0,s/YS*YS*8+e),192,U.y.ac[e]);}} // Y replaces rows 0..31
 F(i,D1)cpw(C+32*i,c[i],16),cpb(C+32*i+16,&CH(i,NC),2*ETA);zap(m2,4*(oO-o2));F(i,D1)cpw(C+oM+16*i,C+32*i,16),cpb((u16*)(m2+16)+ETA*i,C+32*i+16,2*ETA);MK(5);
 parts();t12();zap(y,128);cpb(y,S_.pr+NC,2*ETA);probe(y,m2+16,2*ETA,D1,16);F(r,NC)cpb(y+16,(u16*)co+r,2*ETA),as(y,y+16,16,S_.pr[r]);((u16*)y)[ETA]=0;same(y,ZW,ETA/2+ETA%2);for(int i=ETA*D1;i<MR/2;i++)if(((volatile u16*)(m2+16))[i])bad[0]=bad[1]=1;em2();MK(7);if(bad[0])return;rd1();MK(40);F(s,NS){L*e=(L*)C;*e=S_.co[s];F(j,15)rt(e+j+1,e+j);F(q,34)cpb(&x,(u8*)(m2+16)+MR+16*(Q3*s+q),16),s2l(&x),mul(&x,&x,S_.co+NS+q),mad(&S_.sd,&x,e+PJ(q));}l2s(&S_.sd);last();em3();MK(8);if(bad[0])return;fin(q_,lane);}_Static_assert(NS==4,"NS");
static NI void mar(void*p,int n){for(u32 w=-1;;w=0){F(i,n/4)((vu*)p)[i]=w;F(i,n/4)if(((vu*)p)[i]!=w)bad[0]=bad[1]=1;if(!w)break;}} // clears and tests
static NI void wipe(int all){void(*g)(void*,int)=all>1?mar:zap;g(c,sizeof c);g(&S_,sizeof S_);g(&U,sizeof U);vu z;
 if(all>1)for(vu*p=_slo;p<&z-4;p++)if(*p=-1,~*p)bad[0]=bad[1]=1;for(vu*p=_slo;p<&z-4;p++)if(*p=0,*p)bad[0]=bad[1]=1;
}
static const u32*const SC[3][7]={SRC(0),SRC(1),{TW4+32,TW4+80,TW4+144,TW4+208,TW4+272,TW4+336,BE+2}};static NI void side(int i){lane=i&1;q_=Q+!!i;hp=i>1?(void*)(C+oM):hd;wipe(1);gen(IN,3,*SC[i],SC[i][5]);gen(IN+16,2,*SC[i],SC[i][5]);F(j,5)cpw(IN+24+8*j,SC[i][j+1],8);IN[64]=*SC[i][6]&4095;} // seed, k, m, bid, rq, name, g
static const u32 BIDV[8]__attribute__((section(".bidv"),used))={1}; // the stored library digest (stamp.py)
static NI void again(void){image(kt,IMG0,etx);same(kt,BIDV,8);} // second text; TEST compares the loaded bid with this copy
void sign(const u32*_,u8*__){out=arm=bad[0]=bad[1]=kat=0;MK(1);
#if KAT
 mar(Q,sizeof Q);mar(kt,sizeof kt);mar(m1,sizeof m1);mar(ck,sizeof ck);mar(hd,sizeof hd);wipe(2);
#endif
 image(bid,IMG0,etx);same(bid,BIDV,8);
 MK(17);side(0);cells();MK(2);tree(0,0);MK(3);middle();
#if KAT
 MK(16);side(2);kat=KAT;cpw(kt,TW4,1024);keys();table();tree(0,KAT);kat=0;F(m,7)step(m+1);F(i,D1-1)xr(c[i+1],c[i],96);rd0();xr(m2+400,S_.co,112);cpw(m2+16,S_.w,144);cpw(m2+160,c[D1-1],96);tail((L*)m2+40);DONE(4);em2();rd1();cpw(m3+16,m2,4*NA);xr(m3+16,S_.co,160);DONE(6);em3();fin(q_,0);tops();cpw(C+oM-32,C,16);cpw(C+oM-16,q_->J,16);image(bid+8,C+oM-32,C+oM+320);
#ifndef SHELL
 cpw((u32*)0x50011000,bid+8,4);cpw((u32*)0x50011010,Q[1].n,3);
#endif
 same(bid+8,KATP,4);wipe(2);again();
#endif
 MK(11);side(1);TEST();cells();MK(12);tree(1,0);if(Q->nt!=N/16)bad[0]=1;if(Q[1].nt^N/16)bad[1]=1;same(&Q->g,&Q[1].g,41);MK(13);if(!bad[0]&&!bad[1]){arm=-1;middle();if(!bad[0]){zap(S_.zk,96);tops();}same(Q,Q+1,sizeof*Q/4);MK(9);if(!bad[0]&&!bad[1]){side(1);cells();MK(10);tree(2,0);}}
 MK(14);arm=0;wipe(1);zap(kt,sizeof kt);zap(m1,sizeof m1);zap(Q,sizeof Q);MK(15);}
void __aeabi_memmove8(void*d,const void*s,u32 n){cpw(d,s,n/4);}void __aeabi_memcpy8(void*d,const void*s,u32 n){cpw(d,s,n/4);}void __aeabi_memclr8(void*d,u32 n){zap(d,n);}void __aeabi_memclr4(void*d,u32 n){F(i,n/4)((vu*)d)[i]=0;}
#ifndef SHELL
void _start(void){sign(0,0);*(vu*)0x40000004=out;cpw((u32*)0x50011020,bid,8);MK(99);}
#endif
