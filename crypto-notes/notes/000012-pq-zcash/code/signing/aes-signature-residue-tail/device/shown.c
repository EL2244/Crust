// Signer for the AES-256 proof signature, relation S, 16-bit symbols with residue tail (k 16, j 4, r > 0 with kernels_k16.s; k 8, j 8, r 0 with kernels_k8.s; -DTB=1 one-bit tables), suite P (whole calls of plain BLAKE3), Cortex-M4 (test code).  Staged: lane A, lane B, compare, wipe, gate, send.
typedef unsigned char u8;typedef unsigned short u16;typedef unsigned u32;typedef unsigned long long u64;typedef struct{u64 a,b;}L;typedef volatile u32 vu;
#include "tables16.h"
#define ST_(x) #x
#define ST(x) ST_(x)
#include ST(PAR)
#ifndef LITE /* 1: the known answer stops after the degree message; ev(W) = y guards the rest */
#define LITE 0
#endif
#ifndef TB
#define TB 2
#endif
enum{K8=KK==8,D0=KK+1+LO,WL=D0+3*!K8,D1=WL+RM,SA=SL?8:0,ETA=K8?20:8,JW=4+4*K8,ROWS=K8?55:28,NR=ROWS+JW+ETA,CW=32+16*K8,WW=JW*WL/2,ML=32+SA+2*ETA*D1+400+4*WW-16+12+(G1?3:0),LEN=ML+2*ROWS*LO+8*CAP,CUT=FMT==85?14600:FMT==86?31500:FMT==93?9300:FMT==92|K8?7100:4000,T_GID=0,T_LEAF,T_NODE,T_ROOT,T_ROUND,T_SID,T_ABS,T_TAPE,T_CMP,T_KEY};
#define F(i,n) for(int i=0;i<(int)(n);i++)
#define NI __attribute__((noinline))
#define HI 0x80000000u
#ifdef FRAME
#include "frame.h"
#else
#define IN ((const u32*)0x50030000) /* seed, net, index, bid, m, req, noise, key, kat */
#define SEEDP(l) IN
#define NETP (IN+8)
#define IDX IN[16]
#define MSGP(l) (IN+32)
#define REQP(l) (IN+40)
#define NOISEP (IN+48)
#define KEYP(l) (IN+56)
#define KATP (IN+64)
extern const u32 etx[];
#define IMG0 ((const u32*)0x08000000)
#define IMG1 etx
#define MK(x) (*(vu*)0x40000000=(x))
#define PORT ((vu*)port_)
#define STROBE(e) (*(vu*)0x40000008=(e))
#define LIVE() 0
#define XB
#define XU
#define SEEDWIPE()
#define _slo ((u32*)0x2003f800)
u32 port_[128]__attribute__((section(".tx"),used));
#endif
static const u32 ZW[16];
static void cpb(void*d,const void*s,u32 n){F(i,n)((volatile u8*)d)[i]=((u8*)s)[i];} static NI void cpw(void*d,const void*s,u32 n){F(i,n)((vu*)d)[i]=((u32*)s)[i];} static NI void clr(void*p,int n){F(i,n/4)((vu*)p)[i]=0;}
void hc(void*o,const void*cv,const void*m,u32 lo,u32 hi),fft0(u32*),fft1(u32*),bt(u32*,const u32*),ba(u32*,u32,const u32*,const void*),g32(L*,const L*,u32,int),bfm(u32*x,u32*y,const u32*t,u32*T),mul(L*r,const L*a,const L*b),kma(u64*r,const u64*a,const u64*b),pm2(L*r,const L*t,const L*x),x16(void*a,const void*b),macc(L*a,const L*w,u32 b,int n),gath(L*r,const L*t,u32 b,int n),cpy(void*d,const void*s,int n),g64(u64*,const u64*),zap(void*,int);extern void(*const SH[18])(u32*,int);
#define TG(r) "LS-AES P " FS " " r
static const char CX[10][32]__attribute__((aligned(4)))={TG("gid"),TG("leaf"),TG("node"),TG("root"),TG("round"),TG("sid"),TG("abs"),TG("tape"),TG("cmp"),"LS-AES P 0 key"};static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
// one-chunk hasher s: chaining value, block, length | flags << 8
static NI void hi(u32*s,int r,const u32*k){cpw(s+8,CX[r],8);cpw(s+16,k,8);hc(s,IV,s+8,0,64|1<<8);clr(s+8,64);s[24]=0;} static NI void hu(u32*s,const void*p,int n){F(i,n){if(s[24]&64)hc(s,s,s+8,0,s[24]),clr(s+8,64),s[24]=0;s[8+(s[24]>>2&15)]=((u32*)p)[i];s[24]+=4;}}
#define hw(s,r) hi(s,r,ZW)
#define ho(o,s,a,x) hc(o,s,(s)+8,a,(s)[24]|10<<8|(x))
static void wd(u32*o,int r,const u32*k,const void*p,int n){u32 s[25];hi(s,r,k);hu(s,p,n);ho(o,s,0,0);}
static inline void ad(L*r,const L*a){r->a^=a->a;r->b^=a->b;} static inline L sm(const L*a,const L*b){L r={a->a^b->a,a->b^b->b};return r;}
static void mad(L*r,const L*a,const L*b){L t;mul(&t,a,b);ad(r,&t);} static const L Z={0,0},ONE={1,0},LZ_={0,1};
static NI void mk(L*r,const L*a,const u64*k){kma(&r->a,&a->a,k);kma(&r->b,&a->b,k);} static NI void lk(L*r,const L*a,const u64*k){L t=Z;mk(&t,a,k);*r=t;} static u64 em(u32 s){L r=Z;gath(&r,TO,s,16);return r.a;}
static u32 ev(u32 x){x&=0x55555555;x=(x|x>>1)&0x33333333;x=(x|x>>2)&0x0f0f0f0f;x=(x|x>>4)&0x00ff00ff;return (x|x>>8)&0xffff;} static NI u32 e2(u64 x){return ev(x)|ev(x>>32)<<16;}
static NI void rt(L*a,int n){while(n--){L e={e2(a->a),e2(a->b)},o={e2(a->a>>1),e2(a->b>>1)};mk(&e,&o,&SQX);a->a=e.a;a->b=0;mk(a,&SQZ,&e.b);}}
static NI L fin(L*a,int n){L r=a[0];for(int i=1;i<n;i++)mk(&r,a+i,&TO[i].a);return r;}
#if TB>1
#define TI(i) (2*(i)+1-((i)&1))
#else
#define TI(i) (i)
static NI void pm1(L*r,const L*t,const L*x){L y=Z;F(i,4)g32(&y,t+32*i,((u32*)x)[i],32);*r=y;}
#define pm2 pm1
#endif
static inline u64 x32(u64 x){u64 h=x>>32;return x<<32^h^h<<1^h<<3^h<<4;} static inline u64 xs_(u64 x,int s){u32 l=x,g=x>>32,h=g>>(32-s);return (u64)(g<<s|l>>(32-s))<<32|(l<<s^h^h<<1^h<<3^h<<4);}
static NI void tabs(L*T,const L*q,int j){F(z,2){L p=*q;if(z)mul(&p,q,ZF+j);if(j<5)F(i,64)ad(T+TI(i),&p),p.a=xs_(p.a,1<<j),p.b=xs_(p.b,1<<j);else F(i,64){ad(T+TI(i),&p);F(k,1<<(j-5))p.a=x32(p.a),p.b=x32(p.b);}T+=64*TB;}} // T += (x -> q x^(2^j))
static NI void t3(L*T){if(TB>1)F(i,64)T[4*i+3]=sm(T+4*i+1,T+4*i+2);}
static inline u32 xt4(u32 a){return (a&0x7f7f7f7f)<<1^(a>>7&0x01010101)*27;} static NI u32 m4(u32 a,u32 b){u32 r=0;F(i,8){r^=a&(b>>i&0x01010101)*255;a=xt4(a);}return r;}
static NI u32 fr4(u32 a,int j){u32 r=0;F(i,8)r^=(a>>i&0x01010101)*FR[j][i];return r;} static inline u32 rl4(u32 a,int s){u32 m=(255>>s)*0x01010101u;return (a&m)<<s|(a&~m)>>(8-s);}
static u32 ainv(u32 x){return rl4(x,1)^rl4(x,3)^rl4(x,6);} static NI u32 sb4(u32 x){u32 a=fr4(x,1),b=m4(a,x),c=fr4(b,2),d=m4(c,b);x=m4(m4(fr4(d,4),c),a);return x^rl4(x,1)^rl4(x,2)^rl4(x,3)^rl4(x,4);}
static NI u64 pack(const u8*b){u64 r=0;for(int j=7;j>=0;j--){L t=Z;gath(&t,TO,b[j],8);r=xs_(r,1)^t.a;}return r;}
#define R32(x,n) ((x)>>(n)|(x)<<(32-(n)))
// w: 60 words, the key first; o: the key word.  x, v: box inputs and wires (may be 0)
static NI void aes(u32*w,u64*o,u32*x,u32*v){u32 rc=1;for(int i=8;i<60;i++){u32 t=w[i-1];if(i%4==0){if(i%8==0)t=R32(t,8);if(x)x[102+i/4]=t;t=sb4(t);if(x)v[102+i/4]=t;t^=0x63636363;if(i%8==0)t^=rc,rc*=2;}w[i]=t^w[i-8];}
 F(q,2){u32 s[4]={w[0]^q,w[1],w[2],w[3]},y[4];for(int r=1;r<15;r++){F(i,4){y[i]=sb4(s[i]);int u=q?r>2?44+4*r+i:i?-1:119-r:4*r-4+i;u32 m=q&&r<2?255:-1;if(x&&u>=0)x[u]=s[i]&m,v[u]=y[i]&m;}
  F(i,4){u32 a=y[i]&255|y[(i+1)&3]&0xff00|y[(i+2)&3]&0xff0000|y[(i+3)&3]&0xff000000,b=R32(a,8);s[i]=w[4*r+i]^0x63636363^(r<14?xt4(a^b)^b^R32(a,16)^R32(a,24):a);}}F(i,2)o[2*q+i]=pack((u8*)(s+2*i));}}
static void kd(u32*o,const u32*seed){u32 s[25];hi(s,T_KEY,seed);cpw(s+8,NETP,8);s[16]=7;s[18]=IDX;ho(o,s,0,48|HI);clr(s,32);}
void lskey(u32*pk,const u32*seed,u32*w){kd(w,seed);aes(w,(u64*)(w+60),0,0);cpw(pk,w+60,8);clr(w,272);}
typedef struct{u64 m0[18];u32 bid[8],root[8],pre[25],n;u16 J[LO+1];}Rec; // public once released: (gid, key, m, sid), root, last call's key and block, nonce, positions
#ifndef KM
#define KM 4
#endif
#ifndef KAT
#define KAT 0
#endif
static Rec Q[2+!!KAT]XB,*q_;static struct{u32 kc[26],h[16];L Y;}S_ XB;
#define Y (&S_.Y) /* the verifier's running claim */
static u8 sm_[ML+19&~3]XB __attribute__((aligned(4)));static u32 op,rd,lane,nN,kat;u32 out;vu bad[2]; // sm_: messages, then the two derived words of W
#define h S_.h
#define pi V.pi_
#define xs V.xs_
#define W V.W_
#define f V.f_
#define c U.t.c_
#define lb(v) ((v)<SL?6:8)
#define sid ((u32*)(q_->m0+14))
static union{struct{u32 nd[2*CAP],w[16][CW],st[HT+2][8],ms[16],rs[26],c_[D1][CW];}t;struct{L l[581+128*TB];}m;}U XU;static union{struct{u16 col[LO][ROWS],ex[LO][NR-ROWS];};struct{u32 lo[128];L W_[33],f_[9];u32 pi_[124],xs_[120];};}V XB;
#define CE(s) ((u64*)pi)[s]
#define pad(q) W[q]
static NI void same(const void*a,const void*b,int n){
#ifdef NOCMP /* control */
 return;
#endif
 F(i,n)if(((vu*)a)[i]!=((vu*)b)[i])bad[0]=1;while(n--)if(((vu*)b)[n]^((vu*)a)[n])bad[1]=1;}
static void emit(const void*p,int n){if(lane)cpb(sm_+op,p,n);op+=n;}
static NI void absorb(const u32*m,int n,u32*b){if(n>232)hw(b,T_ABS),hu(b,h,8),hu(b,m,232),ho(h,b,rd,0),m+=232,n-=232;hw(b,T_ROUND);hu(b,h,8);hu(b,m,n);} // n in 32-bit words
#ifndef FIXC
#define FIXC 0 /* trace test: coins do not read the messages */
#endif
static NI void rnd(const void*m,int n,int g,void*coin,int nc){u32 b[26],x=0,*p=b+25;if(rd)emit(m,4*n);absorb(m,n,b);if(FIXC)clr(b,96);
 if(g){u32 k=0,T=g>3?0:g>1?208:40;for(*p=0;*p<T||!k&&*p<(g>3?28<<G1:g>1?999:256);++*p){ho(h,b,rd<<26|4**p,0);u32 y=h[6]<<(32-g);y=~k&~-((y|-y)>>31);x|=*p&y;k|=y;}int nb=g>3?3:g>1?2:1;if(!k)bad[0]=bad[1]=1;emit(&x,nb);} // least nonce; small grinds run a fixed count
 x=rd<<26|4*x;ho(h,b,x,HI);cpw(coin,h,4);if(nc>4){cpw((u32*)coin+4,h+8,8);for(int i=12,j=1;i<nc;i+=16)ho((u32*)coin+i,b,x+j++,HI);}rd++;} // coin: room for whole blocks
static NI u32 get(const u32*p,int r){u32 x=0;F(b,16)x|=(p[b]>>r&1)<<b;return x;} static NI void put(u32*p,int r,L x){g64(&x.a,INV);g64(&x.b,INV);F(i,8){u32 y=((u16*)&x)[i];F(b,16)*p++^=(y>>b&1)<<r;}} // planes ^= coordinates
static NI L unco(const u32*p,int s,int r,int t){L x;F(i,8)((u16*)&x)[i]=get(p+s*i,r+t*i);g64(&x.a,FW);g64(&x.b,FW);return x;}
static NI void mat(u32*o,int so,const u16(*M)[16],const u32*y,int sy,int n){u32 T[64];F(i,n){bt(T,y+sy*i);F(j,16)if(M[i][j])ba(o+so*j,M[i][j],T,TE);}} // o += M y, fixed M
#define EACH(i,m) F(z_,2)for(u32 i,m_=(m)>>32*z_;m_&&(i=32*z_+__builtin_ctz(m_),1);m_&=m_-1)
static NI void fill(void){F(i,D1){F(z,CW/16)ho(c[i]+16*z,S_.kc,4*i+z,HI);F(b,16)c[i][b]&=i<D0?-1:i<WL?15<<28:0,c[i][CW-16+b]&=!i&&SL?4095:(1<<NR%32)-1;}}
#define LV(s,m,G) for(int i=0;i<64;i+=8*s)F(j,4){u32 x=u[i+4*s+j],a=x>>s&m,y=0;G;u[i+j]^=y^((x^a)&m)<<s;}
static NI void fs(u32*u){LV(1,0x55555555,y=a)LV(2,0x33333333,y=a>>1&0x11111111|((a^a>>1)&0x11111111)<<1)LV(4,0x0f0f0f0f,F(k,4)y^=(a>>k&0x01010101)*G3[k])LV(8,0xff00ff,F(k,8)y^=(a>>k&0x10001)*G7[k])} // u[0] = sum of u[b] times basis element b, eight symbols at once
static u32 mid[8];static NI void image(u32*w,const u32*e){MK(20);
#ifdef VEC
 cpw(w,IN+24,8);
#elif !defined(NOIMG)
 u32 n=0,(*s)[8]=(void*)U.m.l;for(const u32*p=IMG0;p<e;){cpw(s,IV,8);for(int i=0;i<16&&p<e;i++,p+=16)hc(s,s,p,n,64|(!i|(i>14|p+16==e)*2)<<8);for(u32 t=++n;p<e?~t&1:s>(u32(*)[8])U.m.l;t>>=1)s--,hc(s,IV,s,0,64|(p<e||s>(u32(*)[8])U.m.l?4:12)<<8);s++;}cpw(w,U.m.l,8); // plain BLAKE3 of the range (more than one chunk)
#endif
 MK(21);}
static const u32*const IT[2+!!KAT][6]={{SEEDP(0),KEYP(0),MSGP(0),Q[0].bid,REQP(0),NOISEP},{SEEDP(1),KEYP(1),MSGP(1),Q[1].bid,REQP(1),NOISEP},
#if KAT
 {TW[3],(u32*)(Q[2].m0+4),TW[KM%12]+KM/12,TW[10]+1,TW[11]+2,TW[9]+3}
#endif
}; // inputs of lane A, lane B and the known answer
static NI void cells(const u32*const*I){u32*w=(u32*)U.m.l,*z=w+48,*m=(u32*)q_->m0;kd(z,*I);hi(S_.kc,T_TAPE,z+8);aes(z,q_->m0+4,xs,pi);cpw(pi+120,z+4,4);same(m+8,I[1],8);cpw(m+16,I[2],8);
 static const u64 P[6]={7,1,N|KK<<16|(u64)LO<<32|(u64)ETA<<48,G1|GR<<16|(u64)CAP<<32|5ull<<48,HT,JW|1<<16|(u64)RM<<32|(u64)SL<<48};cpw(w,NETP,8);cpw(w+8,P,12);wd(m,T_GID,ZW,w,20);wd(sid,T_SID,m,m+8,16);cpw(w,I[3],8);
 cpw(w+8,m,24);cpw(w+32,I[4],8);cpw(w+40,I[5],8);hu(S_.kc,w,56);fill();if(SL)F(i,4)((u16*)(m+24))[i]=get(c[0]+16,8+i);
 w=*U.t.w;zap(w,1024);F(z,1+K8)mat(w+128*z,16,AE,*c+16*z,CW,WL);F(u,33-K8)W[u+(K8&&u>23)]=K8?unco(w+128*!!u,16,u+31&31,0):unco(w+128*(~u&1),16,(31+u)/2,0);F(u,31)put(w+128*(u&!K8),u>>!K8,(L){pack((u8*)pi+16*u),pack((u8*)pi+16*u+8)});F(i,256)w[i]&=K8?~HI:0xffff>>i/128;mat(*c,CW,I1,w,16,KK);F(i,16*KK)if(K8)V.lo[i]=c[i/16][i%16];else((u16*)V.lo)[i]=c[i/16][i%16];} // values at the two points; wires forced
static void pre_(void){F(i,2)hi(U.t.rs,T_LEAF+i,sid),cpw(U.t.ms+8*i,U.t.rs,8);hi(U.t.rs,T_ROOT,sid);} // states after (tag, sid)
static void leaf(u32*o,const u32*y,int p){hc(o,U.t.ms,y,0,64);if(K8)hc(o,o,y+16,0,64);hc(o,o,y+CW-16,p,64|10<<8);}
static void node(u32*o,u32*b,int v,int p){if(v<=SL){F(i,6)b[6+i]=b[8+i];*(u64*)(b+12)=q_->m0[12];b[14]=b[15]=0;}hc(o,U.t.ms+8,b,v<<24|p,(v<=SL?56:64)|10<<8);}
static int hit(const u16*J,int v,int p){F(i,LO)if(J[i]>>v==p)return i+1;return 0;}
static void shift(int q){u32 t[16];F(i,4)zap(*U.t.w+64*i,16);if(q)F(i,6){int g=q>7||q&q+1;if(g){clr(t,64);for(u32 x=32*q>>i;x;x&=x-1)x16(t,TW[__builtin_ctz(x)]);}for(int b=0;b+(1<<i)<D1;b+=2<<i){int n=D1-b-(1<<i);if(n>1<<i)n=1<<i; // c(X) -> c(X + x_(32 q))
 if(!g)SH[6*(31-__builtin_clz(q))+i]((u32*)c[b],CW/4*n-1);else F(e,n)bfm((u32*)c[b+e],(u32*)c[b+e+(1<<i)],t,*U.t.w);}}}
static NI void tree(void){u32(*w)[CW]=U.t.w,(*st)[8]=U.t.st;u16 o[HT+1];const u16*J=q_->J;int n=0;if(lane){zap(&U,8*CAP);zap(&V,sizeof V);F(v,HT+1){o[v]=n;F(i,LO)if(hit(J,v,J[i]>>v)==i+1&&!hit(J,v,J[i]>>v^1))n+=lb(v);}}
 int sp=0,pv=0;pre_();MK(22);F(cs,nN/16){if(cs&1){cpy(w,c,16);F(e,K8?3*D1-48:32)x16(*w+16*e,c[16]+16*e);fft1(*w);}else shift(cs/2^pv),pv=cs/2,cpy(w,c,16),fft0(*w);int any=lane&&hit(J,4,cs);
  F(e,16){int p=16*cs+e,v=0,j;if(any&&(j=hit(J,0,p)))F(r,NR)*(r<ROWS?V.col[j-1]+r:V.ex[j-1]+r-ROWS)=get(w[e]+r/32*16,r%32);leaf(st[sp],w[e],p);sp++;
   for(;p&1;p>>=1,v++){sp--;if(lane&&(any||v>3)){int a=!hit(J,v,p-1),b=!hit(J,v,p);if(a&&(!b||v==HT))cpw(U.t.nd+o[v],st[sp-1],lb(v)),o[v]+=lb(v);if(b&&(!a||v==HT))cpw(U.t.nd+o[v],st[sp],lb(v)),o[v]+=lb(v);}
    if(v==HT){hu(U.t.rs,st,16);sp=0;break;}node(st[sp-1],st[sp-1],v+1,p>>1);}}}ho(q_->root,U.t.rs,0,0);
 if(!lane)shift(pv);}
static NI void lam(L*la,int k,const L*g,const L*s){F(i,4)mul(la+i,g+i,s);la[16]=ONE;F(i,5){int n=i<k?4<<i:1<<i-k;L*a=la+(i<k?0:16);F(j,n)mul(a+j+n,a+j,g+4+i),ad(a+j,a+j+n);}} // k = 5: all 128; 2: factors 16 x 8
static NI void lv(L*o,const L*T,int u){L*t=(L*)xs;mul(o,t+(u&15),t+16+(u>>4&7));pm2(o,T,o);}
static NI void zero(L*A4,L*E4,L*chi){L*A=U.m.l,*B=A+128,*C=A+256,*E=A+384,*T=A+512,*tu=A+640,m[3],*pw=W+11,*g=A+32*RM+32,*u=g+16,*R=u+16;u32 y[16];
#if KK==8
 g=A+192;u=g+16;u64*r_=(u64*)(R=u+16);rnd(q_->m0,24,G1,g,42);F(i,192)cpb(A+i,(u16*)g+i%64+i/64*8,16);F(k,D1)F(z,3){zap(u,256);F(b,16)g32(u+b,A+64*z,c[k][b],32),g32(u+b,A+64*z+32,c[k][16+b]&~HI,32);fs(u);F(i,8)((u16*)u)[i]^=get(c[k]+(z|i?32:16),8*z+i+31&31);g64(&u->a,FW);g64(&u->b,FW);cpw(r_+5*k+2*z,u,4);}
#else
 rnd(q_->m0,24+SA/4,0,g,8*RM+8);F(i,32*RS){L x=Z;F(t,RM+1)ad(&x,g+2*t),mul(g+2*t,g+2*t,g+2*t+1);if(i%RS<=RM)g64(&x.a,INV),g64(&x.b,INV),A[i%RS*32+i/RS]=x;}
 F(k,D1){zap(u,256);F(t,RM+1)if(PM[t][k]){zap(y,64);EACH(i,PM[t][k])x16(y,c[i]);F(b,16)g32(u+b,A+32*t,y[b],32);}fs(u);F(i,8)((u16*)u)[i]^=get(c[k]+16,i);g64(&u->a,FW);g64(&u->b,FW);R[k]=*u;}
#endif
 MK(4);rnd(R,ETA*D1/2,3,tu,28);if(LITE&&kat)return absorb(tu,28,q_->pre);
 E[0]=ONE;F(v,7)for(int j=(1<<v)-1;j>=0;j--){L p=E[j];mul(E+2*j+1,&p,tu+6-v);E[2*j]=sm(E+2*j+1,&p);}
 clr(T,768);F(p,119){u32 x=xs[p],y=ainv(pi[p]),v[3]={x,fr4(y,7),fr4(y,1)},k[3];F(q,3){u32 a=v[q],b=a^a>>8,w=m4(b>>16&255,OMG),u=(a>>8^a>>24)&255;k[q]=((b^b>>16)&255)|(u^w)<<8|((u^w^b>>16)&255)<<16;} // k3,k2,k1
  u32 o[2];F(q,2)o[q]=m4(k[q+1],(k[0]&255)*0x10101)^m4(k[q+1]<<8,(k[0]>>8&255)*0x10100)^m4(k[q+1]<<16,k[0]&0xff0000);F(q,3)macc(T+16*q,E+p,(o[0]>>(16-8*q)&255)|(o[1]>>(16-8*q)&255)<<8,16);}
 F(q,3){m[q]=fin(T+16*q,16);L x=pad(11+q);ad(m+q,&x);}
 {L r,r2,r3,o;rnd(m,12,3,&r,4);mul(&r2,&r,&r);mul(&r3,&r2,&r);mul(pw,&r2,&r2);ad(pw,&r);mul(pw+1,pw,&r);mul(pw+2,pw,&r2);*Y=Z;F(q,3)mad(Y,pw+q,m+q);ad(&r2,&r);f[0]=sm(&r3,&ONE);f[1]=sm(&r3,&r2);lk(&o,&r2,PT+2);ad(&o,&r);f[2]=sm(&r3,&o);f[3]=sm(f+2,&r2);}
 F(i,8){u64 x=em(FR[7][i]|FR[1][i]<<8),y=em(FR[7][i]);F(q,4){L*t=T+32*q+i;lk(t,f+q,&TO[i].a);lk(t+8,f+q,&x);lk(t+16,f+q,&y);lk(t+24,f+q,&TO[8+i].a);}}
 zap(A,6144);F(p,119){u32 x=xs[p],y=ainv(pi[p]);F(q,4){gath(A+p,T+32*q,x,8);gath(B+p,T+32*q+8,y,8);gath(C+p,T+32*q+16,(x&255)|y<<8,16);x>>=8;y>>=8;}}
 F(i,5){int q=(119+(2<<i)-1)>>(i+1);m[0]=pad(14+2*i);m[1]=pad(15+2*i);L s=Z;F(j,64>>i)E[j]=sm(E+2*j,E+2*j+1);F(j,q){L x,y=sm(C+2*j,C+2*j+1);mad(&y,A+2*j,B+2*j);mad(&y,A+2*j+1,B+2*j+1);mad(m,E+j,&y);ad(A+2*j+1,A+2*j);ad(B+2*j+1,B+2*j);ad(C+2*j+1,C+2*j);mul(&x,A+2*j+1,B+2*j+1);mad(&s,E+j,&x);}
  ad(m,&s);ad(m+1,&s);L*cc=f+4+i;rnd(m,8,1,cc,4);pw[3+2*i]=sm(tu+i,cc);mul(&s,cc,cc);pw[4+2*i]=sm(tu+i,&s);F(q,2)mad(Y,pw+3+2*i+q,m+q);F(z,3){L*a=A+128*z;F(j,q){mul(&s,cc,a+2*j+1);a[j]=sm(&s,a+2*j);}a[q]=Z;}}
 m[0]=Z;for(int q=7;q--;){ad(m,W+4+q);F(j,q?1<<q-1:1)mul(m,m,m);}F(q,4){L x=pad(q);mad(m,&x,B+q);A4[q]=A[q];E4[q]=E[q];}F(j,8)mad(m,W+25+j,EV+j);rnd(m,4,0,chi,4);mul(Y,Y,chi);ad(Y,m);F(j,13)mul(pw+j,pw+j,chi);}
#define SR(i) (((i)+4*((i)%4))%16)
static NI void mct(const L*g,L*o,int n){for(int q=0;q<n;q+=4){L s=sm(g+q,g+q+1);ad(&s,g+q+2);ad(&s,g+q+3);F(j,4){L x=sm(g+q+j,g+q+(j+3)%4),y=sm(&s,g+q+j);mk(&y,&x,&TO[1].a);o[SR(q+j)]=y;}}}
static NI void back(L*S,L*K,const L*th){L*t=K,*k=S+528;clr(S+473,16*56);*k=S[472]; // adjoint of the wiring; odd round keys, then even ones
 F(o,2){F(i,112){int u=i+i/16*16+16-16*o;K[i]=S[u];if(u>31)ad(K+i,S+192+u);}zap(K+112,256);F(i,28-4*o)ad(K+12+16*o+i/4*16+(i+1-o)%4,S+416+4*o+i+i/4*4);
  if(o){ad(K,k);F(r,7){L*a=K+16*r;mk(k,a,&TO[r].a);F(i,16){ad(a+16+i,a+i);if(i>3)ad(a+12+i,a+i);else S[416+8*r+i]=a[i];}}F(i,24)S[420+i+i/4*4]=S[496+i];}
  else{F(i,4)ad(K+i,S+468+i);for(int i=111;i>15;i--){L*a=K+i;ad(a-16,a);if(i&12)ad(a-4,a);else S[492+i/4+i%4]=*a;}F(i,16)S[480+i]=K[i];}}
 F(r,13)mct(S+16*r+16,S+16*r,16);mct(S+468,t,4);S[472]=t[0];F(i,3)ad(S+5*i+5,t+5*i+5);mct(S+224,t,16);F(i,16)if(i<4)S[468+i]=t[i];else ad(S+16+i,t+i);F(r,11)mct(S+240+16*r,S+224+16*r,16);
 L x=*th;F(i,16){if(i==8)mul(&x,th,&LZ_);S[400+SR(i)]=S[512+i]=x;S[208+SR(i)]=S[496+i]=sm(K+112+i,&x);x.a=xs_(x.a,1);x.b=xs_(x.b,1);}x=Z;F(i,473)ad(&x,S+i);u64 e=em(0x63);mk(k,&x,&e);}
static NI void dsc(L*m,L*tau,int q,L*cc){int b=1<<q%3;m[4]=pad(4+q);for(int j=b;j<8;j+=2*b)rt(tau+j,1<<q),ad(m+4,tau+j);rnd(q?m+4:m,q?4:20,0,cc,q==2?24:4);W[4+q]=*cc;mad(Y,cc,m+4);F(j,1<<q)mul(m+4,m+4,m+4);ad(Y,m+4);for(int j=3*b;j<8;j+=2*b)mad(tau+j-b,cc,tau+j);}
static NI void middle(void){L m[5],ce[4],chi,n7[4],*S=U.m.l,*tau=S+529,(*nu)[8]=(void*)(tau+8),*cc=tau+40,*la=S+256,*T=S+581,x;op=rd=0;cpw(h,q_[-lane].root,8);emit(h,32);emit(q_->m0+12,SA);zero(m,ce,&chi);if(LITE&&kat)return;MK(5);lam(la,5,f,&ONE);clr(tau,128);
 F(s,4){mul(ce+s,ce+s,&chi);mul(m+s,m+s,ce+s);x=pad(s);ad(m+s,&x);n7[s]=ce[s];F(j,8)lk(nu[s]+j,FIXC?&chi:m+s,DB+j),mk(nu[s]+j,ce+s,DA+j);
  clr(T,256);for(int u=128*s;u<128*s+128&&u<473;u++)macc(T,la+(u&127),((u8*)pi)[u]|((u8*)xs)[u]<<8,16);
  for(int j=1;j<9;j++){clr(S,128);F(i,8)macc(S,T+i+(j&8),FR[j-j/8][i],8);x=fin(S,8);mad(tau+j-j/8,j<8?nu[s]+j:ce+s,&x);}}
 F(q,3){int b=1<<q;dsc(m,tau,q,cc);F(s,4){F(j,8)if(j&b)rt(nu[s]+j,b),mul(nu[s]+j,nu[s]+j,cc);rt(n7+s,b);mul(n7+s,n7+s,cc);}}
 L*g=(L*)xs;cpw(g,f,36);F(i,9)rt(f+i,7);F(s,62)CE(s)=pack((u8*)pi+8*s);F(s,4){W[s]=cc[1+s];mad(Y,W+s,m+s);mul(ce+s,ce+s,W+s);lam(S+128*s,5,g,ce+s);lam(T,5,f,n7+s);F(i,32)x16(S+128*s+4*i,T+4*i);}lam(g,2,f,&ONE);
 back(S,T,cc+5);F(s,4){zap(T,2048*TB);F(j,8)tabs(T,nu[s]+j,7-j);t3(T);for(int u=128*s;u<128*s+128&&u<480;u++)lv(&x,T,u),ad(S+u,&x);}MK(6);
 zap(T,2048*TB);F(u,529){u64 y=0;kma(&y,DU+u%8,u<496?&CE(u/8):u<528?q_->m0+u/8-58:&ONE.a);macc(T,S+u,y,32);macc(T+32,S+u,y>>32,32);}
 for(int j=1;j<8;j++){x=T[63];for(int i=62;i>=0;i--){L y=T[i];mk(&y,&x,X8+j);x=y;}tau[j]=x;}
 L*n=*nu;*n=ONE;F(q,3){dsc(m,tau,3+q,cc);F(j,1<<q){x=n[j];if(j)rt(&x,8<<q);mul(n+j+(1<<q),&x,cc);}}
 zap(T,2048*TB);tabs(T,n,0);for(int j=1;j<8;j++)F(z,2){x=n[j];if(z)mul(&x,&x,Z8+j);F(i,64){ad(T+64*TB*z+TI(i),&x);lk(&x,&x,X8+8-j);}}t3(T);
 F(s,67){L y=Z;F(j,s<66?8:1)pm2(&x,T,S+8*s+j),mk(&y,&x,DU+j);S[s]=y;}S[67]=Z;static const L Z1={1,1};*m=W[10];F(i,34){L*a=S+2*i;x=(L){a->a^a->b,a->b};mul(a,a,&Z1);ad(a,a+1);a[1].a^=a[1].b;mad(a+1,&x,&Z1);mad(m,a+1,i<31?(L*)pi+i:i<33?(L*)q_->m0+i-29:&ONE);}rnd(m,4,0,W+10,4);mad(Y,W+10,m);m->a^=m->b;ad(Y,m);F(i,3)mad(S+62+2*i,S+63+2*i,W+10),mad(Y,S+62+2*i,i<2?(L*)q_->m0+2+i:&ONE);MK(7);
 L*a=S+68,*u=a+60;F(i,56){x=i<55?W[i-31*(i>30)]:Z;if(i<31)x=S[2*i],mad(&x,S+2*i+1,W+10);a[K8?i:i/2+i%2*28]=x;}fill();F(i,16*KK)if(K8)c[i/16][i%16]=V.lo[i];else*(u16*)(c[i/16]+i%16)=((u16*)V.lo)[i];u32*y=(u32*)(u+16);L(*z)[2]=(void*)y;u64*w=(u64*)S;zap(y,2048);
#if KK==8
 F(i,55)put(y+i/32*128,i%32,a[i]);F(s,2)mat(y+256+128*s,16,I2,y+128*s,16,8);F(i,60)F(j,8)((u16*)(a+i))[j]=get(y+256+i/32*128+16*j,i%32);
 F(i,D0){zap(u,256);F(e,16)g32(u+e,a,c[i][e],32),g32(u+e,a+32,c[i][16+e],28);fs(u);F(j,8)((u16*)u)[j]^=get(c[i]+16,23+j);g64(&u->a,FW);g64(&u->b,FW);cpw(S+i,u,4);x=*u;g64(&x.a,INV);g64(&x.b,INV);zap(c[i],64);F(j,8)F(b,16)c[i][b]|=(((u16*)&x)[j]>>b&1)<<j;}
#else
 F(i,56)put(y+i/28*128,i%28,a[i]);mat(y+256,16,I2,y,16,16);F(i,28)F(j,16)((u16*)(a+i+(j&2)*14))[j%2*4+j/4]=get(y+256+16*j,i);
 F(i,D0)F(s,2){zap(u,256);F(e,16)g32(u+e,a+28*s,c[i][e],28);fs(u);z[i][s]=*u;}
 F(k,WL){F(j,4)((u16*)(w+k))[j]=get(c[k],28+j);F(t,4)EACH(i,PM[t][k])if(i<D0)w[k]^=((u64*)z[i])[t];g64(w+k,FW);}
 F(k,WL){u64 v=w[k];g64(&v,INV);F(b,16)c[k][b]=(v>>b&1)|(v>>b+15&2)|(v>>b+30&4)|(v>>b+45&8);}
#endif
 zap(y,1024);mat(y,16,AE,*c,CW,WL);F(j,8)x=unco(y+128*(j&!K8),16,j>>!K8,0),mad(Y,&x,EV+j);if(!FIXC)same(Y,ZW,4); // check ev(W) = y; the trace test (FIXC) fixes the challenges and skips this check
 emit(w+2,4*WW-16);op=ML;emit(w,16);absorb(w,WW,q_->pre);if(FIXC)clr(q_->pre,96);}
static u32 acc;
#define POS(f,A) static NI int f(Rec*q){u32 o[16];int n=4*HT-SL+4*(N>>HT)-4;u16 s[LO];ho(o,q->pre,16<<26|4*q->n,HI);if((kat<2||!A)&&o[6]&(1<<GR)-1)return 0;cpw(o+4,o+8,8);F(i,LO){u32 x=((u64*)o)[i/(64/HB)]>>HB*(i%(64/HB))&((1<<HB)-1);if(x>=N)return 0;int j=i;for(q->J[i]=x;j&&s[j-1]>x;j--)s[j]=s[j-1];s[j]=x;}\
 F(i,LO-1){int x=s[i]^s[i+1];if(!x)return 0;x=31-__builtin_clz(x);if(x>HT)x=HT;n+=x<SL?3*x-3:4*x-4-SL;}if(A)acc=acc*31+n;return n<=CAP;}
POS(pos,1)POS(pos2,0) // two texts of the search
static NI void mar(void*p,int n){for(u32 w=-1;;w=0){F(i,n/4)((vu*)p)[i]=w;F(i,n/4)if(((vu*)p)[i]!=w)bad[0]=bad[1]=1;if(!w)break;}} // clears and tests
static NI void wipe(int all){void(*g)(void*,int)=all>1?mar:zap;g(&S_,sizeof S_);if(all)g(&U,sizeof U),g(&V,sizeof V);else g(U.t.w,(u8*)(&U+1)-(u8*)U.t.w);vu z;
#ifndef NOSW /* stack measurement only */
 for(u32 w=-1;;w=0){for(vu*p=_slo;p<&z-1;)*p++=w;for(vu*p=_slo;p<&z-1;)if(*p++!=w)bad[0]=bad[1]=1;if(!w)break;} /* the stack is tested at every wipe */
#endif
}
static NI void gate(void){static const u16 RN[16]={24+SA/4,ETA*D1/2,12,8,8,8,8,8,4,20,4,4,4,4,4,4};u32*m=*U.t.w,(*a)[8]=(void*)c,*n=U.t.nd,b[26];u16 J[LO];Rec*r=(Rec*)U.t.w[8];q_=Q;const u8*p=sm_+32+SA;same(sm_+32,Q->m0+12,SA/4); // reads the stage, lane A's record, lane B's root and both lanes' key and message

 F(i,2)same(Q->m0+4,KEYP(i),8),same(Q->m0+8,MSGP(i),8);cpb(h,sm_,32);same(h,Q->root,8);same(h,Q[1].root,8);for(rd=0;rd<16;rd++){int k=RN[rd],nb=rd?rd<3?2:k==8:G1?3:0;if(rd)cpb(m,p,4*k),p+=4*k;else cpw(m,Q->m0,k);absorb(m,k,b);b[25]=0;cpb(b+25,p,nb);p+=nb;F(x,b[25]+1){ho(h,b,rd<<26|4*x,0);if(!FIXC&&!(h[6]&(nb>2?(1<<G1)-1:nb>1?7:nb))!=(x==b[25]))bad[0]=bad[1]=1,b[25]=0;} /* good and least */}
 cpb(m,sm_+ML,16);cpb(m+4,p,4*WW-16);absorb(m,WW,r->pre);cpb(&r->n,sm_+ML-3,3);if(FIXC)clr(r->pre,96);if(!pos(r))bad[0]=bad[1]=1;same(r->pre,Q->pre,26+(LO+1)/2);pre_();
 F(i,LO){int k=0,x=r->J[i];F(j,LO)k+=r->J[j]<x;J[k]=x;clr(m,4*CW);F(e,NR+SA/2){u32 y=e<ROWS?V.col[i][e]:e<NR?V.ex[i][e-ROWS]:((u16*)Q->m0)[8+e];F(z,16)m[e/32*16+z]|=(y>>z&1)<<e%32;}leaf(a[k],m,x);}
 int k=LO;F(v,HT){int o=0;F(i,k){int x=J[i];cpw(b+8*(x&1),a[i],8);if(i+1<k&&J[i+1]==(x^1))cpw(b+8,a[++i],8);else cpw(b+8*(~x&1),n,lb(v)),n+=lb(v);node(a[o],b,v+1,x>>1);J[o++]=x>>1;}k=o;}
 int o=0;F(i,N>>HT)if(o<k&&J[o]==i)hu(U.t.rs,a[o++],8);else hu(U.t.rs,n,8),n+=8;ho(b,U.t.rs,0,0);same(b,Q->root,8);for(;n<U.t.nd+2*CAP;n+=2)same(n,ZW,2);}
#ifndef CK
#define CK 512
#endif
static NI void send(void){for(u32 i=0;i<LEN;i+=CK){if(bad[0]|LIVE())break;F(j,CK){u32 k=i+j;((volatile u8*)PORT)[j]=k<ML?sm_[k]:k<LEN-8*CAP?((u8*)&V)[k-ML]:k<LEN?((u8*)&U)[k-LEN+8*CAP]:0;}if(bad[1])break;STROBE(bad[0]|bad[1]);out+=CK;}clr((void*)PORT,CK);}
#ifndef ALT /* control: a build whose search starts at 1000 */
#define ALT 0
#endif
static NI void find(Rec*q){for(q->n=1000*ALT;!pos(q);)if(++q->n>CUT){bad[0]=bad[1]=1;break;}} // least nonce, cut at 28 means
static NI void find2(Rec*q){for(q->n=1000*ALT;!pos2(q);)if(++q->n>CUT){bad[0]=bad[1]=1;break;}} // least nonce, cut at 28 means
static NI void side(int i){lane=i&1;q_=Q+i;wipe(1);cells(IT[i]);}
void sign(const u32*_,u8*__){MK(1);out=bad[0]=bad[1]=kat=0;mar(Q,sizeof Q);mar(sm_,sizeof sm_);nN=N;image(Q->bid,IMG1);cpw(Q[1].bid,Q->bid,8);side(0);MK(2);tree();MK(3);middle();MK(11);side(1);MK(13);middle();same(Q->m0,q_->m0,44);same(Q->pre,q_->pre,25);
#if KAT
 MK(12);kat=1;nN=KAT;side(2);tree();middle();acc=0;kat=2;for(q_->n=G1?256:24;--q_->n;)if(pos(q_))acc=acc*37+q_->n;kat=1;find(q_);*q_->pre^=acc; /* the position test on many candidates */wd(h,T_CMP,ZW,q_->pre,26+LO/2);
#ifndef FRAME
 cpw((u32*)0x50011000,h,4); // test hook: shows the digest of the known-answer run, which uses a fixed test key
#endif
 same(h,KATP,4);kat=0;nN=N;
#endif
 wipe(2);image(mid,IMG1);same(mid,Q->bid,8);MK(8);if(!bad[0]&&!bad[1]){find(Q);image(mid,IMG1);same(mid,Q->bid,8);MK(8);find2(Q+1);same(&Q->n,&Q[1].n,1+(LO+1)/2);MK(9);if(!bad[0]&&!bad[1]){side(1);cpb(sm_+ML-3,&q_->n,3);tree();}}
 MK(10);wipe(0);SEEDWIPE();wipe(0);if(!bad[0]){gate();MK(14);send();}wipe(1);clr(sm_,sizeof sm_);clr(Q,sizeof Q);MK(15);}
#ifndef FRAME
void __aeabi_memcpy8(void*d,const void*s,u32 n){cpw(d,s,n/4);}void __aeabi_memclr8(void*d,u32 n){clr(d,n);}
void _start(void){sign(0,0);*(vu*)0x40000004=out;MK(99);}
#endif
