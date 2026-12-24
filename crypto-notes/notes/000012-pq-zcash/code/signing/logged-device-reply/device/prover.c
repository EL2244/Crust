// Approval prover, Cortex-M4 (test code; two lanes; every chunk is hashed from the port against lane A before its strobe). k = 16.
typedef unsigned char u8;typedef unsigned short u16;typedef unsigned u32;typedef unsigned long long u64;typedef struct{u64 a,b;}L;typedef volatile u32 vu;
#include "tables.h"
#define KR 12
#include "keccak_lanes.h"
#ifndef PB /* bits a table step: 2 (12 kB), 1 (6 kB) */
#define PB 2
#endif
#ifndef HS /* 1: the gate factors are kept (4 kB) */
#define HS 1
#endif
enum{HW=8,CK=580,PW=144,N=1024,D1=45,NA=61,NQ=NZ+NK,R0=192*NQ,W0=NG,NW=W0+64,XP=1088,XQ=1640,RQ=137,ROWS=145,NC=153,NR=176,NI_=NW-R0,PT=16*NK,HO=571,MR=2080,MS=MR+1152,M2=MS+3072,LC=3,XW=544,H=81,NH=9,oM=1024,o2=2720,oU=96*D1,oK=1536*PB,oR=oK+960,oG=oR+384,oH=oG+1032,oA=oH+192,oB=oA+384,oC=oB+384,PS=1396+1056*HS,A1=oC+40+PS,A2=oU+2004,CS=A1>A2?A1:A2};
#define F(i,n) for(int i=0;i<(int)(n);i++)
#define NI __attribute__((noinline))
#define A8 __attribute__((aligned(8)))
#ifdef SHELL /* under Approve (chain/device/approve.c), which parses in C and keeps its screens in kt */
#define PORTW 146
#define WORK C
#define SCREEN ((u8*)kt)
#define SCRATCH C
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
u32 port_[146]__attribute__((section(".tx"),used));
#endif
#ifndef FIXC /* trace test: coins read no message */
#define FIXC 0
#endif
#ifndef KAT
#define KAT 0
#endif
#define IN (*c)
#define FK(i,n) for(int i=0;i<(int)(n);i+=1+kat) /* the known-answer pass takes every (KAT + 1)-th turn of the tree loop */
void cmp(const void*cv,const void*m,void*o,u32 p),bfm(u32*,u32*,u32*,u32*),bfe(u32*,u32*,u32*,u32*),bfx(u32*,u32*,u32*,u32*),bfy(u32*,u32*,u32*,u32*),tab(int,u32*,int,u32*),look(u32*,int,u32*,u32*),b1(u32*,u32*,u32*,u32*),b1e(u32*,u32*,u32*,u32*),mkT(u32*,u32),n64(u64*,const u64*,const u64*),pd2(L*,const L*,const L*),pd4(L*,const L*,const L*),trp(u32*,u32*),trq(u32*,u32*),xr(void*,const void*,int),cp8(void*,const void*,int),mat(u32*,u32,const u32*),mul(L*,const L*,const L*),kma(u64*,const u64*,const u64*),pm2(L*,const L*,const L*),g64(u64*,const u64*),b2r(u64*,const u64*),zap(void*,int);typedef void kn(void*,const void*,int,const void*);kn sv42,sv12;extern kn*const KN[32];L*PE;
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
static NI u32 m4(u32 a,u32 b){u32 r=0;_Pragma("unroll")F(i,8){r^=a&(b>>i&0x01010101)*255;a=xt4(a);}return r;} static NI u32 fr4(u32 a,int j){u32 r=0;_Pragma("unroll")F(i,8)r^=(a>>i&0x01010101)*FS[16*j+i];return r;} static inline u32 rl4(u32 a,int s){u32 m=(255>>s)*0x01010101u;return (a&m)<<s|(a&~m)>>(8-s);}
static NI u32 sb4(u32 x){u32 a=fr4(x,1),b=m4(a,x),c=fr4(b,2),d=m4(c,b);x=m4(m4(fr4(d,4),c),a);return x^rl4(x,1)^rl4(x,2)^rl4(x,3)^rl4(x,4);}
#define R32(x,n) ((x)>>(n)|(x)<<(32-(n)))
#define SR(i) (((i)+4*((i)%4))%16)
typedef struct{u32 d[3][16],n[3],nt,g,rt[16],x[8],key[8],y[8];u16 J[64];}Rec;static Rec Q[2],*q_;static u32 bid[16],kat,kt[1024]A8,hd[NH][HW],(*hp)[HW],m1[PT/4]A8,lane;u32 out;vu bad[2];static vu arm;
typedef struct{u32 zk[16],cv[8],lk[8];u16 pr[NR];L sd,sl[5];u32 sn[5];vu sig;L w[3][6],co[28],G[12],Z[12];}St;static u32 C[CS+sizeof(St)/4]A8; // one work area: table, stage buffers, kept part PP, then S_
#define S_ (*(St*)(C+CS))
typedef union{struct{u32 w[16][96],T[256],st[50],y[112],op[50];}t;struct{u32 y[96],T[256],ac[12][48],g[12][16];}r;}Un;typedef struct{u8 v[4*XW];L zq[72];u16 mc[32];L V[64];u16 q[584],h[NG*HS];}Pe;_Static_assert(sizeof(Un)==4*2004&&sizeof(Pe)==4*PS&&CS-PS+848>=oU+1120&&CS-PS>=oU+384&&o2+16+M2/4<=oU&&S==32&&LV==5&&LO==29&&ETA==23&&NG==2112,"room");
static u32(*const c)[96]=(void*)C;
#define U (*(Un*)(C+oU))
#define PP (*(Pe*)(C+CS-PS))
#define DONE(n) S_.sig+=1<<n /* each stage signs off; emit tests the sum */
#define GG ((L*)(C+oH))
#define m2 (C+o2)
#define m3 ((u32*)PP.V-16)
#define CE(q) ((u16*)c[(q)&15])[(q)>>4]
#define CH(i,r) ((u16*)c[i])[r]
static NI void same(const void*a,const void*b,int n){F(i,n)if(((vu*)a)[i]!=((vu*)b)[i])bad[0]=1;while(n--)if(((vu*)b)[n]^((vu*)a)[n])bad[1]=1;}
static NI u32 box(u8*x,u8*v,u32 s,int u,const u16*b,int m){u32 y=0;if(!m)y=sb4(s);if(!b){*(u32*)(x+u)=s;if(m)return*(u32*)(v+u);return*(u32*)(v+u)=y;}F(j,4){u=R0+(b[j]&511);if(u==NW)u=HO;x[u]=s>>8*j;if(m)y|=v[u]<<8*j;else v[u]=y>>8*j;}return y;}
static NI void aes(u8*x,u8*v,u32*o,int m,int n){u32 w[60],k=m&1?0:0x63636363;F(q,n){if(q==0||q==NZ){u32 rc=~m&1;cpb(w,v+W0+(q?32:0),32);for(int i=8;i<60;i++){u32 t=w[i-1];if(i%4==0){if(i%8==0)t=R32(t,8);t=box(x,v,t,R0+(q?44:-8)+i,0,m)^k;if(i%8==0)t^=rc,rc*=2;}w[i]=t^w[i-8];}}
  u32*s=o+4*q,y[4];F(i,4)s[i]=w[i]^((q<NZ?q:q-NZ)>>i&~m&1);for(int r=1;r<15;r++){F(i,4)y[i]=box(x,v,s[i],192*q+16*r-48+4*i,r<3?BX+32*q+16*r-16+4*i:0,m);
  F(i,4){u32 a=y[i]&255|y[(i+1)&3]&0xff00|y[(i+2)&3]&0xff0000|y[(i+3)&3]&0xff000000,b=R32(a,8);s[i]=w[4*r+i]^k^(r<14?xt4(a^b)^b^R32(a,16)^R32(a,24):a);}}if(q==2)s[3]&=0xffffff;}zap(w,240);}
static NI void b2c(const u64*w,u64*o){static const u64 I[8]={0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179};u64 v[16];cp8(v,I,16);cp8(v+8,I,16);*v^=0x01010040;v[12]^=128;v[14]=~v[14];b2r(v,w);xr(v,I,16);xr(v,v+8,16);*v^=0x01010040;cp8(o,v,16);}
static NI void gin(u32*m,int role,const void*d,int n){const u8*p=d;int k=(n-1)/80,r=n-80*k;u32 a=role?1:4,t=256|a|r<<16,y[16]A8;zap(m,128);cpw(m+2,RO+40*role,10);cpb(m+12,p,r);p+=r;F(i,k)*m=t,m[1]=i,b2c((u64*)m,(u64*)y),cpw(m+2,y,10),cpb(m+12,p,80),p+=80,t=a;*m=t|512;m[1]=0;} // G: m = the last call
static NI void gk(u32*o,int role,const void*d,int n){u32 m[32]A8;gin(m,role,d,n);b2c((u64*)m,(u64*)m);cpw(o,m,8);zap(m,128);}
static NI void gen(u32*o,int role,const u32*sd,const void*nm){u32 b[24]A8;cpw(b,sd,8);cpw(b+8,PID,8);cpw(b+16,nm,8);gk(o,role,b,96);zap(b,96);}
static NI void link(L*o){F(q,NQ)s2l(o+q);F(i,NK)F(j,NZ)mad(o+NZ+i,o+j,(L*)MU+i+j);}
static int TJ(int t){return t<8?t%2*8:t-8;} static u32 pad(int q){return fs(CE(XP+q),TJ(q/24+(q>191)));}
static NI void tp(u32*s,u32 n){zap(s,200);s[32]=n;s[33]=0x9ff80800;is(s+32,s+32,1);cp8(s,S_.cv,8);kfa(s);} static NI void tape(u32*o,u32 n,int k){u32 s[50]A8;for(tp(s,n);ul(o,s,k<17?k:17),k>17;k-=17)o+=34,kfa(s);zap(s,200);} // h[tp + n](tk), k lanes
static NI void fill(int i,u32*o){tape(o,i,(NR+3)/4);for(int r=NR;r<192;r++)((u16*)o)[r]=0;}
static NI void tab0(void){F(i,16)fill(i,c[i]);F(i,XP)CE(i)=((u16*)PP.v)[i];} static NI void tab1(void){for(int i=16;i<D1;i++)fill(i,c[i]);F(r,8){u32 z=0;F(j,16)z^=CH(j,ROWS+r);CH(15,ROWS+r)^=z;}ft(c,4,0,96,1);DONE(1);}
static NI void keys(void){struct{u8 x[NG];L o[NQ];}*w=(void*)(C+oU-568);u8*v=PP.v;cpw(q_->x,IN+32,8);q_->g=IN[64];cpw(IN+8,TY,8);gk(S_.cv,1,IN,288);is(S_.cv,S_.cv,4);cpw(S_.zk,IN+16,16);cpb(v+W0,IN+16,64);aes(w->x,v,(u32*)w->o,0,NQ);
cpw(q_->y,w->o,8);link(w->o);F(i,NK)l2s(w->o+NZ+i);cpw(m1,w->o+NZ,4*NK);DONE(0);}
static NI void cells(void){keys();tab0();u32*w=C+oU-568,*X=c[16],*t=X+1152,*cc=t+128,*qq=cc+288,*hh=qq+288,y[16],b[8];zap(cc,4*736);F(q,552)hh[32*(q<192?q/48:4)+q%24]^=pad(q);
 F(p,4){zap(X,384);for(int a=33*p;a<33*p+33;a++){u32*e=X+32*(a-32*p);F(i,4){u32 x=w[4*a+i],y=((u32*)PP.v)[4*a+i];y=rl4(y,1)^rl4(y,3)^rl4(y,6);u32 z=fr4(y,7),f=fr4(y,1),g=fr4(x,7);F(j,4){e[8*i+2*j]=x&255|(z&255)<<16|f<<24;e[8*i+2*j+1]=g&255|(y&255)<<8;x>>=8;y>>=8;z>>=8;f>>=8;g>>=8;}}ft(e,4,16*a,2,1);if(a/32==p)ax(e,e,32,sp(ID[a],si(OE[8^p]))^1);}
  ft(X,5,32*p,32,1);zap(t,512);fold(t,X,5,3,288,32);ax(t,t,96,sp(OE[8^p],si(OE[9^p]))^1);ft(X,5,256,32,0); // 32 aligned blocks by transforms, the p + 1 left over one by one
  F(a,35){u32*e=a<32?X+32*a:t+32*(a-32);F(i,p+1)ax(e,X+1024+32*i,32,sp(ID[32*p+32+i],si(om(256+a^32*p+32+i))));F(j,16)y[j]=e[2*j]^hh[32*p+j],((u16*)cc)[16*a+j]^=e[2*j+1];ax(y,hh+32*p+16,8,om(256+a));ft(y,4,4096+16*a,1,0);F(j,16)((u16*)b)[j]=ss(y[j]&65535,y[j]>>16);ax(qq+8*a,b,8,ZQ[4*a+p]);}}
 F(a,35){F(j,16)y[j]=((u16*)cc)[16*a+j]^hh[128+j];ax(y,hh+144,8,om(256+a));ft(y,4,4096+16*a,1,0);F(j,a<34?16:7)CE(XQ+16*a+j)=y[j]^((u16*)qq)[16*a+j];}tab1();}
static NI void fin_(u32*s,int n,u32 lo,u32 hi,u32*o){u32 w[2]={lo,hi|0x9f<<24};if(n>32)kfa(s);il(s+32,w,1);kfa(s);ul(o,s,8);} static NI int ab(u32*s,int n,const u32*y,int k){F(i,k){il(s+n,y+2*i,1);if((n+=2)>33)kfa(s),n=0;}return n;} // h: data, zero fill, number and tag in lane 16
static inline void leaf(u32*s,u32*y){y[34*LC-2]=TG[0];y[34*LC-1]=TG[1];cp8(s,y,32);s[32]=y[32];s[33]=y[33];zap(s+34,64);for(int i=1;kfo(s,s,i<LC?25:8),i<LC;i++)y+=34,xr(s,y,32),s[32]^=y[32],s[33]^=y[33];}
static inline void node(u32*s,int v){s[32]=TG[2*v+2];s[33]=TG[2*v+3];zap(s+34,64);kfo(s,s,8);}
extern void(*const SH[14])(u32*,u32*,int);static NI void step(int m){for(int i=4;i<7;i++)if(m+5>i)for(int b=0;b+(1<<i)<D1;b+=2<<i){int n=D1-b-(1<<i);SH[2*m-(i<5?1:2*i-8)](c[b],c[b+(1<<i)],16*(n<1<<i?n:1<<i)-1);}} // W_i += W_i(om(32 (2^m - 1))), i = 4..6
static const u32 IV[8];static NI void image(u32*w,const u32*p,const u32*e){u32 s[9][8],k=0;for(u32 n=0;p<e;n++){cp8(s[k],IV,8);for(u32 f=1;~f&2;p+=16)f=f&1|(p+16==e?n?2:10:f>239?2:0)|f+16&496,cmp(s[k],p,s[k],n<<16|(f&11)<<8|64),f&=~1;for(u32 t=n+1;p<e?~t&1:k;t>>=1)k--,cmp(IV,s[k],s[k],(p<e||k?4:12)<<8|64);k++;}cpw(w,s,8);} // BLAKE3-256, whole call; 64 | length <= 256 KiB
static void dig(u32*h){image(h,(u32*)PORT,(u32*)PORT+PW);} static NI void go(void){if(bad[0]|LIVE()|~arm)return;if(!bad[1])STROBE(bad[0]|bad[1]|~arm),out+=CK;}
static NI void emit(const u32*p,int n,u32*r,int v){for(u32 h[8];n>0;n-=PW,p+=PW,r+=HW){zap((void*)PORT,584);cpw((u32*)PORT,p,n<PW?n:PW);dig(h);if(PORT[PW])bad[0]=bad[1]=1;if(v)same(h,r,HW),go();else cpw(r,h,HW);}zap((void*)PORT,584);} // v = 0 records, 1 compares and strobes
static const u32 ZW[16];static NI void lh(u32*o,int e,u32 J){u32*y=U.t.y;if(J>>e&1)zap(y,448),is(y,U.t.w[e],48),leaf(U.t.st,y),cp8(o,U.t.st,16);else cp8(o,U.t.w[e],16);} // w[e]: the leaf string if opened, else its hash; inner nodes lie on T
static NI void open(int cs,int e,u32 J){u32*y=U.t.y,*st=U.t.st,*o=U.t.w[e],*p=(u32*)PORT;cpw(p,o,H);lh(st,e^1,J);F(v,4)ul(p+H+16*v,v?U.t.T+16*(16+e>>v^1):st,8);if(~Q[1].J[cs]>>e&1)bad[0]=1;cpw(o,p,H);lh(st,e,-1); // the port holds salt, column, four nodes
 F(v,4){if(e>>v&1)cp8(st+16,st,16);is(st+16*(~e>>v&1),p+H+16*v,8);node(st,v);}ul(st,st,8);same(st,kt+16*cs,16);if(~Q->J[cs]>>e&1)bad[1]=1;Q->J[cs]&=~(1<<e);Q[1].J[cs]&=~(1<<e);go();}
static NI void top(u32*o,const u32*a,const u32*b){u32*st=U.t.st;is(st,a,8);is(st+16,b,8);node(st,4);ul(o,st,8);}
static NI void root(u32*o,const u32*sl){u32*rs=U.t.op,n;zap(rs,200);n=ab(rs,0,m1,PT/8);F(y,S){u32 a=!sl||Q[1].J[2*y],b=!sl||Q[1].J[2*y+1];const u32*s=sl+16*y,*k=kt+32*y;if(sl&&a&b)same(s,ZW,16);if(a|b)top(o,a?k:s,b?k+16:s),s=o;n=ab(rs,n,s,8);}fin_(rs,n,0,248<<16|5<<8,o);} // kt: the 64 nodes of height 4
static NI void tree(int md,int kat){vu nt=0;u32(*w)[96]=U.t.w,(*nd)[16]=(void*)U.t.T,*y=U.t.y,*T=U.t.T,*st=U.t.st,t[16],*sl=U.t.op;zap(&U,sizeof U);F(i,D1)is(y,c[i],48),trq(c[i],y),trq(c[i]+48,y+48);if(md<2)tape(q_->key,1<<13,4);MK(22); // 0, 1: lanes A, B; 2: the opened cosets
 FK(cs,N/16){int b=16*cs+32;u32 J=md>1?Q->J[cs]:0,op=0,ne=-(md<2);if(~cs&1)step(1+__builtin_ctz(cs/2+1));nt++;if(md>1&&!J)continue;F(i,80)op|=(J>>i/5&1)<<(16+i/5>>i%5);F(i,14)ne|=((op>>(i+2^1)|ne>>i/2+1)&1)<<i+2;F(i,4)zap(nd[4*i],16);cp8(w,c,16*96);if(cs&1)xr(w,c[16],16*96);
  for(int i=3;i>=0;i--)for(int j=0;j<16;j+=2<<i){u32 x=om(b+j>>i);mat(t,x,TW4);F(f,2<<i)(x>>8?bfy:bfe)(w[j]+48*f,w[j+(1<<i)]+48*f,t,T);}
  F(e,16){if(e%4==0)tp(sl,4096+4*cs+e/4);cp8(y,sl+e%4*8,8);trp(y+8,w[e]);trp(y+56,w[e]+48);if(16*cs+e==3)ul((u32*)S_.pr,y+8,NR/4);if(J>>e&1)ul(w[e],y,48);else leaf(st,y),cp8(w[e],st,16);}
  for(int i=15;i;i--)if(ne>>i&1)i>7?(lh(t,2*i-15,J),lh(st,2*i-16,J),cp8(st+16,t,16)):cp8(st,nd[2*i],32),node(st,__builtin_clz(i)-28),cp8(nd[i],st,16);if(md<2)ul(kt+16*cs,st,8);F(e,16)if(J>>e&1)open(cs,e,J);}
 q_->nt=nt;DONE(2);if(md<2){root(q_->rt,0);F(m,7)if((N/32^N/64)>>m&1)step(m+1);F(i,D1)trp(y,c[i]),trp(y+48,c[i]+48),ul(c[i],y,48);}}
static NI void tops(void){u32*h=C+oM+256,*sl=C+128;u16*J=Q[!lane].J;zap(sl,2048);F(y,S){u32*k=kt+32*y;if(!J[2*y]&&!J[2*y+1])top(sl+16*y,k,k+16);else if(!J[2*y]||!J[2*y+1])cpw(sl+16*y,k+16*!!J[2*y],16);}emit(sl,512,h,0);root(C,sl);if(lane)same(C,Q->rt,16);emit(sl,512,h,lane);} // a slot a top: itself if closed, else its closed child
static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
static inline __attribute__((always_inline)) void rnd_(Rec*r,int i,u32*co,int nc){u32 s[50]A8,*t=co,b[34]A8,o[16]A8,*d=r->d[i];zap(s,200);if(i)fin_(s,ab(s,ab(s,0,r->x,4),(i>1?m3:m2)+16,i>1?2*NA:M2/8),i+1,248<<16|6<<8,o),is(s,d-16,8),is(s+16,o,8),zap(s+32,72);else is(s,r->key,4),is(s+8,r->x,4),is(s+16,r->rt,8),zap(S_.lk,32);
 zap(t,320);cpw(t,TY,8);cpw(t+8,r->x,8);cpw(t+16,S_.lk,8);t[24]=i+1;t[25]=r->g;F(j,i)cpw(t+32+16*j,r->d[j],15);gin(b,0,t,188+64*i);
 o[0]=0;o[1]=0x9ff00001+i+(i?0:r->g<<4);is(s+32,o,1);kfo(t,s,8);ul(d,t,8);cp8(b+17,d,16);if(FIXC)zap(b,136),b[2]=FIXC*i;b2c((u64*)b,(u64*)o);r->n[i]=0;cpw(S_.lk,o+8,8);F(j,nc)b[1]=j+1,b2c((u64*)b,(u64*)co+8*j);
 if(i>1)for(u32 k=1,*J=(u32*)r->J;;k++){zap(J,128);r->n[2]=k;if(k>BND){*J=(1<<LO)-1;break;}b[1]=8+k;b2c((u64*)b,(u64*)co);int n=0,z=S-LO;F(j,51){u8*a=(u8*)co+10*j/8;u32 p=(*a|a[1]<<8)>>10*j%8&1023;if(n<LO&&~J[p/32]>>p%32&1)J[p/32]|=1<<p%32,n++;}
  F(y,S){u32 x=J[y];for(int h=1;h<32;h*=2){x=(x|x>>h)&-1u/((2u<<2*h-1)-1);for(u32 v=x;v;v&=v-1)z++;}}if(n==LO&&z<=CAP)break;}} // the draw of J
static NI void rnA(Rec*r,int i,u32*co,int n){rnd_(r,i,co,n);} static NI void rnB(Rec*r,int i,u32*co,int n){rnd_(r,i,co,n);} // two texts
#define rnd (lane?rnB:rnA)
static NI void row(u32*o,int r,int q){u32*y=U.r.y;zap(y,192);F(i,D1)((u16*)y)[i]=CH(i,r),((u16*)y)[48+i]=CH(i,q);is(y+48,y,24);trq(o,y+48);} // two rows a unit
static NI void sq(L*a,int n){while(n--)mul(a,a,a);} static const L ONE={1,0},Z={0,0};
static NI void probe(u32*o,const void*p,int st,int n,int w){u32 b[12];F(i,n){cpb(b,(u8*)p+st*i,st);ax(o,b,w,N35[i]);}} // o += value at om(35), second text
static u32 ev(u32 x){x&=0x55555555;x=(x|x>>1)&0x33333333;x=(x|x>>2)&0x0f0f0f0f;x=(x|x>>4)&0x00ff00ff;return (x|x>>8)&0xffff;} static NI u32 e2(u64 x){return ev(x)|ev(x>>32)<<16;}
static NI void rt(L*r,L*a){L e={e2(a->a),e2(a->b)},o={e2(a->a>>1),e2(a->b>>1)};kma(&e.a,&o.a,SQ);kma(&e.b,&o.b,SQ);r->a=e.a;r->b=0;kma(&r->a,SQ+1,&e.b);kma(&r->b,SQ+2,&e.b);}
static NI void tail(void){L*o=(L*)(m2+16+MS/4);F(i,12){L x=S_.G[i];F(j,16)*o=x,l2s(o++),rt(&x,&x);}}
static NI void hf(u16*e,int lg,int b,int v){F(z,lg){int i=v?z:lg-1-z;for(int j=0;j<1<<lg;j+=2<<i){u32 x=om(b+j>>i);F(q,1<<i){u16*u=e+j+q,*w=u+(1<<i);if(v)*w^=*u;*u^=sp(*w,x);if(!v)*w^=*u;}}}}
static NI u16*hb(u16*e,int a){F(j,16)e[j]=PP.mc[j]^(j<9?sp(PP.mc[16+j],om(a)):0);hf(e,4,16*a,0);F(j,16)e[j]=sp(a<256?ID[a]:IT[16*(a-256)+j],si(e[j]));return e;} // 1 / (m Z_p') or 1 / (m T') on block a
#define HB(a) (HS&&(a)<256?PP.h+16*(a):hb(hh,a))
static NI void nov(L*o,int st,const L*th,int s){*o=*th;F(i,5)F(j,i<4?1<<i:8)mul(o+st*(j+(1<<i)),o+st*j,S_.w[s]+i);} // th N_a(r_s), a < 24
static NI void mom(void*o,u32(*sb)[12],int j,u32 k){u32 t[12]A8;zap(t,48);F(i,16)ax(t,sb[i],12,sp(FS[16*j+i],k));F(a,24)as(o,PP.zq+3*a,12,((u16*)t)[a]);} // o_s += k sum K_u(r_s) phi^j(.)
static NI void parts(void){struct{u8 x[4*XW],va[4*XW],xa[4*XW];L o[NQ],oa[NQ];u32 b[24][16];L pp[24][3];}*w=(void*)c;u8*v=PP.v;u16 hh[16],*pd=(u16*)(m2+16+MS/4),(*fv)[32]=(void*)c;u32(*b)[16]=w->b,(*ac)[48]=(void*)pd,*T=ac[8],t[16],(*sb)[12]=(void*)b,(*xs)[12]=(void*)&U;L(*pp)[3]=w->pp,(*yy)[3]=(void*)xs[16],*f=(L*)T,*e=(L*)c[1],x,y;
 F(s,3){zap(f,144);*f=ONE;x=*S_.w[s];F(j,8){y=x;l2p(&y);x=Z;F(i,8)ax(&x,P16+2*i,4,((u16*)&y)[i]);p2l(&x);for(int i=j+1;i>0;i--)mad(f+i,f+i-1,&x);if(j==6){cp8(f+9,f,32);F(i,8)l2p(f+9+i);F(a,32){y=ONE;F(i,7)ax(&y,&y,4,OE[a]^1),ad(&y,f+10+i);e[3*a+s]=y;}}}F(i,9)l2p(f+i);F(a,32){u32 z=1;F(i,8)z=sp(z,OE[a])^(u16)f[i+1].a;fv[s][a]=z;}}
 F(a,32){F(s,3)ax(e+3*a+s,e+3*a+s,4,sp(fv[(s+1)%3][a],fv[(s+2)%3][a])^1);PP.mc[a]=sp(sp(fv[0][a],fv[1][a]),fv[2][a]);}ft(e,5,0,12,1);cp8(PP.zq,e,288);hf(PP.mc,5,0,1);if(HS)F(a,132)hb(PP.h+16*a,a); // zq = m / (Y + r_s), m = the product of the minimal polynomials
 F(s,3)nov(e+s,3,&ONE,s);F(i,72)l2p(e+i);zap(pp,1152);F(q,552)as(pp[q/24+(q>191)],e+q%24*3,12,pd[q]);MK(30);
 cpb(v+W0,S_.zk,64);aes(w->x,v,(u32*)w->o,0,NQ);F(i,NW/2){u32 x=((u16*)v)[i];((u16*)w->va)[i]=x<<8^x>>8^b7(x&255);}aes(w->xa,w->va,(u32*)w->oa,1,NQ);zap(xs,1536);MK(31);
 F(p,4){zap(ac,2560);for(int a=33*p;a<33*p+33;a++){u16*h=HB(a);F(j,16){int u=16*a+j;u32 x=w->va[u]|v[u]<<8|w->xa[u]<<16|w->x[u]<<24,y=h[j];
#pragma unroll
   F(i,16)b[j][i]=x&-(y>>i&1);}
  F(i,4)for(int j=0;j<16;j+=2<<i){mat(t,om(16*a+j>>i),TW4);xr(b[j],b[j+(1<<i)],16<<i);F(e,1<<i)(16*a+j>>i+8?b1:b1e)(b[j+e+(1<<i)],b[j+e],t,T);}xr(ac,b,256);mat(t,OE[a],TW4);F(e,8)b1e(*ac+256+16*e,b[e],t,T);}
  F(g,8){F(i,48)T[i]=ac[g][i%3*16+i/3];trp(T+48,T);ul(T,T+48,24);F(i,96)((u16*)sb[i%4*8+i/4%8])[3*g+i/32]=((u16*)T)[i];}xr(xs,sb[16],192);F(j,2)mom(pp[2*p+j],sb+16,8*j,CI);
  F(s,3){L*g=S_.G+3*p+s;*g=pp[2*p][s];ad(g,pp[2*p+1]+s);s2l(g);mul(f+s,g,S_.Z+3*p+s);}for(int j=1;j<16;j++){zap(f+3,48);mom(f+3,sb,j,1);ax(pp[8+j],f+3,12,SD[8+j%8]);F(s,3)s2l(f+3+s),mad(yy[j]+s,f+3+s,f+s);}}MK(32);
 for(int j=1;j<16;j++){F(s,3)l2s(yy[j]+s);ax(pp[8+j],yy[j],12,SD[j%8]);if(j%8>6)mom(pp[8+j],xs,j,C7);}
 F(i,8*NQ){u32 x=((u16*)w->o)[i],y=((u16*)w->oa)[i]^b7(x);((u16*)w->oa)[i]=(y&255|(x&255)<<8)^tw(y>>8|x&0xff00);}link(w->oa);cpw(w->o+NZ,m1,4*NK);F(i,NK)s2l(w->o+NZ+i);
 F(s,3){L u=Z,v=Z;x=S_.w[s][5];F(i,NK)mad(&u,&x,w->oa+NZ+i),mad(&v,&x,w->o+NZ+i),mul(&x,&x,S_.w[s]);l2s(&u);ax(pp[16]+s,&u,4,CI);l2s(&v);F(j,15)ad(&v,pp[9+j]+s);pp[8][s]=v;
  F(q,24){int j=TJ(q);x=pp[q][s];if(j){x=Z;F(i,8)as(&x,PK+16*j+2*i,4,fs(((u16*)(pp[q]+s))[i],16-j));}cpw(m2+16+MR/4+4*(24*s+q),&x,4);}}tail();MK(33);}
static NI void t12(void){L*p=(L*)(m2+16+MR/4),*t=p+72,x,y,z;F(i,12){x=p[i%3*24+i/3*2+1];s2l(&x);sq(&x,8);y=p[i%3*24+i/3*2];s2l(&y);ad(&x,&y);same(&x,S_.G+i,4);F(j,16)z=*t++,s2l(&z),y=z,sq(&y,!!j),same(&x,&y,4),x=z;}DONE(4);} // the tail, from the staged parts, second text
static NI void tabs(int m,const L*a,u32 k,int j){L x[8],*M=(L*)C;F(i,8)x[i]=((L*)PK)[8*j+i],p2l(x+i),mul(x+i,x+i,a),l2p(x+i);F(i,16){u32 t=sp(FS[16*(16-j)+i],k);if(PB<2)ax(M+128*m+8*i,x,32,t);else F(h,2){L y[4];zap(y,64);ax(y,x+4*h,16,t);int st=2-m/2;F(q,4){L*o=M+(m>1?512:m)+(32*h+8*q+i/2)*4*st;ad(o+st*(1+i%2),y+q);ad(o+3*st,y+q);}}}} // map m += k a phi^-j
__attribute__((naked,noinline,unused)) static void pm1(L*o,const L*M,const L*x){__asm__("push {r0,r4-r11,lr}\nmov r4,#0\nmov r5,#0\nmov r6,#0\nmov r7,#0\nmov r8,#0\nmov r9,#0\nmov r10,#0\nmov r11,#0\nadd r1,#2048\nadd r3,r2,#16\npush {r1,r2,r3}\n1:ldm sp,{r1,r2}\nldrh r3,[r2],#2\nadd r0,r1,#16\nstm sp,{r0,r2}\nlsls r3,#16\nbeq 3f\n2:clz r0,r3\nadd r0,r0,#1\nsub r1,r1,r0,lsl #7\nlsls r3,r0\nldm r1,{r0,r2,r12,lr}\neor r4,r4,r0\neor r5,r5,r2\neor r6,r6,r12\neor r7,r7,lr\nldr r0,[r1,#2048]\nldr r2,[r1,#2052]\nldr r12,[r1,#2056]\nldr lr,[r1,#2060]\neor r8,r8,r0\neor r9,r9,r2\neor r10,r10,r12\neor r11,r11,lr\nbne 2b\n3:ldm sp,{r1,r2,r3}\ncmp r2,r3\nbne 1b\nadd r1,#3968\nadd r3,#16\nstm sp,{r1,r2,r3}\n1:ldm sp,{r1,r2}\nldrh r3,[r2],#2\nadd r0,r1,#16\nstm sp,{r0,r2}\nlsls r3,#16\nbeq 3f\n2:clz r0,r3\nadd r0,r0,#1\nsub r1,r1,r0,lsl #7\nlsls r3,r0\nldm r1,{r0,r2,r12,lr}\neor r4,r4,r0\neor r5,r5,r2\neor r6,r6,r12\neor r7,r7,lr\nbne 2b\n3:ldm sp,{r1,r2,r3}\ncmp r2,r3\nbne 1b\nadd sp,#12\npop {r0}\nstm r0,{r4-r11}\npop {r4-r11,pc}");} // by set bits; x public
static NI void pm(L*o,const L*x){if(PB<2)return pm1(o,(L*)C,x);L y;pd2(o,(L*)C,x);pm2(&y,PE,x+1);ad(o,&y);} // o_0 = map 0 (x_0) + map 2 (x_1), o_1 = map 1 (x_0)
static NI void gg(L*o,int st,const L*a){F(i,24){L*x=o+st*i;*x=Z;F(s,3)mad(x,a+s,PP.zq+3*i+s);l2p(x);}} static int gp;
static NI void lam(L*o,int a,int w){u16 hh[16],*h=HB(a);int p=a/33;if(p!=gp&&p<4){L x[3],*ep=S_.co+3;F(j,2){*x=ep[2*p+j];if(gp<4)ad(x,ep+2*gp+j);tabs(1,x,CI,8*j);}F(s,3)mul(x+s,S_.co+s,S_.G+3*p+s),mul(x+s,x+s,S_.Z+3*p+s);gg(GG+1,2,x);gp=p;}
 cp8(o,GG,64*w);ax(o,GG+16*w,32*w,om(a));ft(o,4,16*a,4*w,0);F(j,16)ax(o+w*j,o+w*j,4*w,h[j]^1);if(p>3||~S_.sn[a/32]>>a%32&1)F(j,16*w)ad(S_.sl+(p>3||j&1?4:p),o+j);if(p<4)S_.sn[a/32]|=1<<a%32;}
static NI void mct(const L*g_,L*o,const u16*b){const u32*g=(u32*)g_;F(q,4)F(k,4){const u32*a=g+16*q+k;u32 s=a[0]^a[4]^a[8]^a[12];F(j,4){int i=SR(4*q+j);((u32*)(o+(b?b[i]&511:i)))[k]^=s^a[4*j]^xt4(a[4*j]^a[4*(j+3&3)]);}}}
static NI void wrow(L*a,u16*v,int w){L*e=a;F(z,64){if(z==16)ft(a,4,0,12,1);if(z&&z%16==0)cp8(e=a+48,a,192),ft(e,4,z,12,0);F(i,3)as(PP.V+z,e+z%16*3+i,4,v[2*w*z+i]);}}
static NI void rows(int r0,int n,int w,u16*o){u32*s=C+oA;u16*b=(u16*)(s+50);zap(o,256*w);F(i,D1){if(i>15||n>12)tp(s,i),ul(s+50,s,17);if(n>12)kfa(s),ul(s+84,s,17),b[136]=PP.q[536+i];F(r,n){int q=16*(r0+r)+i;o[2*w*i+r]=i>15||q>=XP&&q<XQ?b[r0+r]:q<XP?((u16*)PP.v)[q]:PP.q[q-XQ];}}zap(s,480);ft(o,4,0,w,1);ft(o,6,0,w,0);F(r,n)b[r]=o[70*w+r]^S_.pr[r0+r];F(i,3)same(b+32*i,ZW,16);} // values of rows r0.. on the points 0..63, rebuilt
static NI void pair(L*o,int st,L*g,int n){u32 T[8];mkT(T,0x121);F(i,n){sv42(g+2*i+1,g+2*i,4,T);o[i*st]=g[2*i+1];}}
static L cs,c1;static NI void extra(int z){L*k=(L*)(C+oK),*g=(L*)(C+oG),*A=(L*)(C+oA),*u=(L*)(C+oB),*t=u+64,d[2];const u16*B=BX+96*z;int n=*B&255,la=-1;if(z)lam(u,HO/16,2),pm(d,u+HO%16*2),ad(g+NI_,d),A[192-n]=d[1]; // key boxes and rounds 1, 2 of key z
 F(i,192)if((i<104?i/52:i>=(BX[96]&255))==z){if(i/16!=la)lam(u,120+(la=i/16),2);pm(d,u+i%16*2);ad(g+i,d);if(i<104)ad(k+28+i%52/4*16+(i+1-(i%52>>2&1))%4,d+1),ad(&cs,d+1);else A[i-n]=d[1];}
 for(const u16*p=B;p<BX+32*(z?NQ:NZ);p+=32){F(i,32)t[i]=p[i]>>15?A[(p[i]&256?192:p[i]&255)-n]:Z;xr(k,t,128);mct(t+16,g,p);if(p>B)F(i,3)ad(&c1,t+4*i);}}
static NI void last(void){L*th=S_.co,*ep=th+3,*V=PP.V,x,y,*k=(L*)(C+oK),*g=(L*)(C+oG),*A=(L*)(C+oA),*u=(L*)(C+oB),*b=u+32,*t=b+32,*cw=(L*)(C+oC),d[3],tp=V[NA-1];u16*R=(u16*)(C+oR);PE=(L*)C+512;gp=4;cs=c1=Z;if(FIXC)cpw(S_.G,S_.Z,48);
 ft(V,6,0,4,0);cpb(d,S_.pr+RQ,32);ax(d+1,d,4,OE[2]);same(d+1,V+35,4);zap(C,4*oC+160);F(i,72)p2l(PP.zq+i);gg(GG,2,th);F(j,16)tabs(0,ep+8+j,fs(SD[8+j%8],16-j),j),tabs(2,ep+8+j,fs(SD[j%8],16-j),j);tabs(1,ep+15,CI,7);tabs(1,ep+23,CI,15);
 F(s,3){mul(&x,S_.w[s]+5,th+s);F(i,NK)ad(cw+NZ+i,&x),mul(&x,&x,S_.w[s]);}F(i,NK)F(j,NZ)mad(cw+j,cw+NZ+i,(L*)MU+i+j);MK(42);
 for(int q=NQ;q--;){int z=q>=NZ,ho=q==2;if(q&1)rows(6*q-6,12,6,R);if(ho)zap(k,3840),extra(0);
  mul(&x,cw+q,ep+8);y=cw[q];F(i,8)rt(&y,&y);mul(&y,&y,ep+16);F(i,16){L*a=t+i;*a=((L*)PK)[i/2+i%2*64];p2l(a);mul(a,a,i&1?&y:&x);l2p(a);if(i&1)ad(a-1,a),ax(a,a,4,32),ax(a,a-1,4,256);}ax(t,t,64,CI^1);if(ho)t[15]=Z;xr(k+224,t,64);
  for(int r=11;r>=0;r--){L*o=b+r%2*16;lam(u,12*q+r,2);zap(o,256);if(r>10)F(i,16)o[SR(i)]=t[i];else mct(t,o,0);F(i,16)pm(d,u+2*i),ad(o+i,d),t[i]=d[1];if(ho&&r>10)o[11]=g[NI_],t[11]=Z;xr(k+16*r+32,t,64);if(r%2==0)pair(A+r/2%3,3,b,16);if(r%6==0)wrow(A,R+q%2*6+r/2,6);}mct(t,g,BX+32*q+16);
  if(q==NZ)extra(1);if(q==NZ||!q){F(i,224)ad(&cs,k+16+i);for(int i=59;i>7;i--){xr(k+4*i-32,k+4*i,16),xr(i%4?k+4*i-4:g+52*z+i-8,k+4*i,16);if(i%4==0)F(j,4)ad(&cs,k+4*i+j);if(i%8==0)ax(&c1,k+4*i,4,1<<i/8-1);}xr(g+W0-R0+32*z,k,128);}}pair(g,1,g,NI_/2);MK(43);
 rows(60,77,40,R=(u16*)C);F(s,3)mul(d+s,th+s,ep+8),mul(d+s,d+s,S_.w[s]+5);gg(GG,1,d);zap(b,384);F(s,3)nov(u,1,th+s,s),xr(b,u,96);cp8(t,b,96);F(i,192)rt(t+i%24,t+i%24);
 F(i,78*16){int p=i-128,q=p/24,m=p-552;L*o=A+i%16*3+i/16%3;if(p<0)*o=g[i];else if(m<0){if(q>7)rt(b+p%24,b+p%24);mul(o,ep+q+(q>7),(q<8&q?t:b)+p%24);l2p(o);}else if(m>559)*o=Z;else{if(m%16==0)lam(u,256+m/16,1);*o=u[m%16];}if(i%48==47)wrow(A,R+i/48*3,40);}
 x=Z;F(i,15)mad(&x,th+i%3,i<12?S_.G+i:ep+8);l2s(&x);same(&x,S_.sl+4,4);F(p,4){L*z=S_.Z+3*p;x=S_.sl[p];s2l(&x);y=ONE;F(s,3)mul(&x,&x,z+s),mad(&x,th+s,&y),mul(&y,&y,z+s);same(&x,ZW,4);} // sums of the public weights
 x=V[35];ft(V,6,0,4,1);probe((u32*)&x,V,16,NA,4);same(&x,ZW,4);same(&tp,V+NA-1,4);same(V+NA,ZW,12);ax(&c1,&cs,4,0x63);ax(&S_.sd,&c1,4,256);if(!FIXC)same(&S_.sd,V+15,4);DONE(6);}
static NI void van(L*o,L*w,int a,int e){for(*o=ONE;a<e;){int m=9;while(a&(1<<m)-1||a+(1<<m)>e)m--;L x=w[m];x.a^=emb(om(a>>m));mul(o,o,&x);a+=1<<m;}} // prod (r + om u), a <= u < e
static NI void coin(int v){if(v)F(i,27)p2l(S_.co+i);else F(s,3){L*p=S_.w[s];u32 t=0;cpb(p,(u16*)S_.co+NR-1+8*s,16);F(i,8)t^=sp(((u16*)p)[i],TR[i]);ax(p,X0+3,4,(t^s+1)&3);p2l(p);}}
static NI void rd0(void){rnd(q_,0,(u32*)S_.co,7);coin(0);DONE(3);} static NI void rd1(void){rnd(q_,1,(u32*)S_.co,7);coin(1);DONE(5);} // the known answer runs these very calls
static NI void sg(u32 x){same(&x,(u32*)&S_.sig,1);} static NI void em2(void){sg(31);emit(m2+16,MS/4,*hp,lane);} static NI void em3(void){sg(127);emit(m3+16,4*NA,hp[6],lane);}
static NI void fin(void){rnd(q_,2,C,0);S_.sig|=128;cpw(C,q_->key,8);cpw(C+8,q_,51);cpw(C+59,m1,PT/4);sg(255);emit(C,59+PT/4,hp[8],lane);}
static NI void middle(void){u32*T=U.r.T,y[48]A8;u16*G=(u16*)S_.co,*R=(u16*)(m2+16);L x,f;rd0();MK(4);zap(T,1024);F(e,12)row(U.r.ac[e],NC+e,NC+12+e),mat(U.r.g[e],G[e],TW4);
 F(r,NC+12){row(y,r<NC?r:191,r>11?r-12:191);tab(0,y,0,T);F(e,12)look(U.r.ac[e],0,U.r.g[(e+r)%12],T);mat(U.r.g[r%12],G[12+r],TW4);}
 zap(PP.V,1024);F(i,D1){L*m=PP.V+i;cpb(&x,&CH(i,ROWS),16);cpb(&f,&CH(i,RQ),16);ad(m,&x);ad(m+16,&f);if(i&16)ad(m,&f);PP.q[536+i]=CH(i,136);}MK(6);
 ft(c,4,0,96,0);F(i,552)PP.q[i]=CE(XQ+i),R[MS/2+i]=pad(i);zap(R,MS);F(e,12){trp(y,U.r.ac[e]);ul(y,y,24);F(h,1+(e<11))F(i,D1)R[ETA*i+12*h+e]=((u16*)y)[48*h+i];}
 F(s,3){L*w=(L*)y;*w=*S_.w[s];F(i,9)mul(w+i+1,w+i,w+i),ad(w+i+1,w+i);cpw(S_.w[s],w,20);van(S_.w[s]+5,w,4096,4647);F(p,4)van(S_.Z+3*p+s,w,528*p,528*p+528);}MK(5);
 parts();t12();zap(y,128);cpb(y,S_.pr+NC,2*ETA);probe(y,R,2*ETA,D1,12);F(r,NC)cpb(y+16,G+r,2*ETA),as(y,y+16,12,S_.pr[r]);((u16*)y)[ETA]=0;same(y,ZW,12);for(int i=ETA*D1;i<MR/2;i++)if(((volatile u16*)R)[i])bad[0]=bad[1]=1;em2();MK(7);if(bad[0])return;rd1();MK(40);F(s,3){L*e=(L*)C;*e=S_.co[s];F(j,15)rt(e+j+1,e+j);F(q,24)cpw(&x,R+MR/2+8*(24*s+q),4),s2l(&x),mul(&x,&x,S_.co+3+q),mad(&S_.sd,&x,e+TJ(q));}l2s(&S_.sd);last();em3();MK(8);if(bad[0])return;fin();}
static NI void mar(void*p,int n){for(u32 w=-1;;w=0){F(i,n/4)((vu*)p)[i]=w;F(i,n/4)if(((vu*)p)[i]!=w)bad[0]=bad[1]=1;if(!w)break;}} // clears and tests
static NI void wipe(int all){void(*g)(void*,int)=all>1?mar:zap;g(C,sizeof C);g(&cs,16);g(&c1,16);vu z;
#ifndef NOSW /* NOSW: the stack is not swept, to read its use */
 if(all>1)for(vu*p=_slo;p<&z-4;p++)if(*p=-1,~*p)bad[0]=bad[1]=1;for(vu*p=_slo;p<&z-4;p++)if(*p=0,*p)bad[0]=bad[1]=1;
#endif
}
static const u32*const SC[3][7]={SRC(0),SRC(1),{TW4+32,TW4+80,TW4+144,TW4+208,TW4+272,TW4+336,BE+2}};static NI void side(int i){lane=i&1;q_=Q+!!i;hp=i>1?(void*)(C+oM):hd;wipe(1);gen(IN,3,*SC[i],SC[i][5]);gen(IN+16,2,*SC[i],SC[i][5]);F(j,5)cpw(IN+24+8*j,SC[i][j+1],8);IN[64]=*SC[i][6]&4095;} // seed, k, m, bid, rq, name, g
static const u32 BIDV[8]__attribute__((section(".bidv"),used))={1}; // the stored library digest (stamp.py)
static NI void again(void){image(kt,IMG0,etx);same(kt,BIDV,8);} // second text; TEST compares the loaded bid with this copy
void sign(const u32*_,u8*__){out=arm=bad[0]=bad[1]=kat=0;MK(1);
#if KAT
 mar(Q,sizeof Q);mar(kt,sizeof kt);mar(m1,sizeof m1);mar(hd,sizeof hd);wipe(2);
#endif
 image(bid,IMG0,etx);same(bid,BIDV,8);
 MK(17);side(0);cells();MK(2);tree(0,0);MK(3);middle();
#if KAT
 MK(16);side(2);kat=KAT;cpw(kt,TW4,1024);keys();tab0();tab1();tree(0,KAT);kat=0;F(m,7)step(m+1);F(i,D1-1)xr(c[i+1],c[i],96);rd0();xr(m2+400,S_.co,112);cpw(m2+16,S_.w,72);cpw(m2+160,c[D1-1],96);cpw(S_.G,m2+160,48);tail();DONE(4);em2();rd1();cpw(m3+16,m2,4*NA);xr(m3+16,S_.co,112);DONE(6);em3();fin();tops();cpw(C+oM-48,C,16);cpw(C+oM-32,q_->J,32);image(bid+8,C+oM-48,C+oM+320);
#ifndef SHELL
 cpw((u32*)0x50011000,bid+8,4);cpw((u32*)0x50011010,Q[1].n,3);
#endif
 same(bid+8,KATP,4);wipe(2);again();
#endif
 MK(11);side(1);TEST();cells();MK(12);tree(1,0);if(Q->nt!=N/16)bad[0]=1;if(Q[1].nt^N/16)bad[1]=1;same(&Q->g,&Q[1].g,41);MK(13);if(!bad[0]&&!bad[1]){arm=-1;middle();same(Q,Q+1,sizeof*Q/4);if(!bad[0])zap(S_.zk,96),tops();MK(9);if(!bad[0]&&!bad[1]){side(1);cells();MK(10);tree(2,0);}}
 MK(14);arm=0;wipe(1);zap(kt,sizeof kt);zap(m1,sizeof m1);zap(Q,sizeof Q);MK(15);}
void __aeabi_memmove8(void*d,const void*s,u32 n){cpw(d,s,n/4);}void __aeabi_memcpy8(void*d,const void*s,u32 n){cpw(d,s,n/4);}void __aeabi_memclr8(void*d,u32 n){zap(d,n);}void __aeabi_memclr4(void*d,u32 n){F(i,n/4)((vu*)d)[i]=0;}
#ifndef SHELL
void _start(void){sign(0,0);*(vu*)0x40000004=out;cpw((u32*)0x50011020,bid,8);MK(99);}
#endif
