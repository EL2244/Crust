// Signer for the AES-256 proof signature, relation P5 (k 24; outer bytes; the request word stands for sigma, om = rest = 0), 16-bit symbols with residue tail (kernels_k16.s; -DTB=1 one-bit tables), suite P (whole calls of plain BLAKE3), Cortex-M4 (test code).  Staged: lane A, lane B, compare, wipe, gate, send.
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
enum{K8=0,D0=25+LO,WL=D0+5,D1=WL+RM,SA=SL?8:0,ETA=8,JW=4,ROWS=43,NR=55,CW=32,WW=2*WL,ML=32+SA+16*D1+448+4*WW-16+14,LEN=ML+2*ROWS*LO+8*CAP,CUT=FMT==89?50000:FMT==96?21500:7900,T_GID=0,T_LEAF,T_NODE,T_ROOT,T_ROUND,T_SID,T_ABS,T_TAPE,T_CMP,T_KEY,T_NU,T_DER,T_REQ,T_PAD,T_PIN};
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
static const char CX[15][32]__attribute__((aligned(4)))={TG("gid"),TG("leaf"),TG("node"),TG("root"),TG("round"),TG("sid"),TG("abs"),TG("tape"),TG("cmp"),"LS-AES P 0 key","LS-AES P 0 nu",TG("der"),TG("req"),TG("pad"),TG("pin")};static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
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
static int box(int b,int r,int i){int g=b>1,c=i/4;return r>2?192*b+16*(r-3)+i:(b-2*g>>c&1)&&(r==2||i%4==0)?1512+5*(g+c)+(r-1)*(1+i%4):1344+32*g+16*(r-1)+i;}
static NI void aes(u32*w,int g,u64*o,u32*x,u32*v){u32 rc=1;for(int i=8;i<60;i++){u32 t=w[i-1];if(i%4==0){if(i%8==0)t=R32(t,8);if(x)x[350+13*g+i/4]=t;t=sb4(t);if(x)v[350+13*g+i/4]=t;t^=0x63636363;if(i%8==0)t^=rc,rc*=2;}w[i]=t^w[i-8];}
 F(q,2+3*g){u32 s[4]={w[0]^q&1,w[1]^q>>1&1,w[2]^q>>2,w[3]},y[4];for(int r=1;r<15;r++){F(i,4)y[i]=sb4(s[i]);if(x)F(i,16){int u=box(2*g+q,r,i);((u8*)x)[u]=((u8*)s)[i];((u8*)v)[u]=((u8*)y)[i];}
  F(i,4){u32 a=y[i]&255|y[(i+1)&3]&0xff00|y[(i+2)&3]&0xff0000|y[(i+3)&3]&0xff000000,b=R32(a,8);s[i]=w[4*r+i]^0x63636363^(r<14?xt4(a^b)^b^R32(a,16)^R32(a,24):a);}}F(i,2)o[2*q+i]=pack((u8*)(s+2*i));}}
static void kd(u32*o,const u32*seed){u32 s[25];hi(s,T_KEY,seed);cpw(s+8,NETP,8);s[16]=7;s[18]=IDX;ho(o,s,0,48|HI);clr(s,32);}
void lskey(u32*pk,const u32*seed,u32*w){kd(w,seed);aes(w,0,(u64*)(w+60),0,0);cpw(pk,w+60,8);clr(w,272);}
typedef struct{u64 m0[36];u32 bid[8],root[8],pre[25],n;u16 J[LO+1];}Rec; // public once released: (gid, key, m, sid), root, last call's key and block, nonce, positions
#ifndef KM
#define KM 4
#endif
#ifndef KAT
#define KAT 0
#endif
static Rec Q[2+!!KAT]XB,*q_;static struct{u32 kc[26],h[16],ms[16],rs[26];L Y;}S_ XB;
#define Y (&S_.Y) /* the verifier's running claim */
static u8 sm_[ML+19&~3]XB __attribute__((aligned(4)));static u32 op,rd,lane,nN,kat;u32 out;vu bad[2]; // sm_: messages, then the two derived words of W
#define h S_.h
#define pi V.pi_
#define xs V.xs_
#define W V.W_
#define f V.f_
#define c U.t.c_
#define lb(v) ((v)<SL?6:8)
#define sid ((u32*)(q_->m0+28))
static union{struct{u32 nd[2*CAP],w[16][CW],st[HT+2][8],c_[D1][CW];}t;struct{L l[840];}m;}U XU;static union{struct{u16 col[LO][ROWS],ex[LO][NR-ROWS];};struct{L W_[41],f_[11];u32 pi_[400],xs_[384];};}V XB;static L X[407]XB;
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
 if(g){u32 k=0,T=g>3?430:g>1?208:40;for(*p=0;*p<T||!k&&*p<(g>1?999:256);++*p){ho(h,b,rd<<26|4**p,0);u32 y=h[6]<<(32-g);y=~k&~-((y|-y)>>31);x|=*p&y;k|=y;}int nb=g>1?2:1;if(!k)bad[0]=bad[1]=1;emit(&x,nb);} // least nonce; small grinds run a fixed count
 x=rd<<26|4*x;ho(h,b,x,HI);cpw(coin,h,4);if(nc>4){cpw((u32*)coin+4,h+8,8);for(int i=12,j=1;i<nc;i+=16)ho((u32*)coin+i,b,x+j++,HI);}rd++;} // coin: room for whole blocks
static NI u32 get(const u32*p,int r){u32 x=0;F(b,16)x|=(p[b]>>r&1)<<b;return x;} static NI void put(u32*p,int r,L x){g64(&x.a,INV);g64(&x.b,INV);F(i,8){u32 y=((u16*)&x)[i];F(b,16)*p++^=(y>>b&1)<<r;}} // planes ^= coordinates
static NI L unco(const u32*p,int s,int r,int t){L x;F(i,8)((u16*)&x)[i]=get(p+s*i,r+t*i);g64(&x.a,FW);g64(&x.b,FW);return x;}
static NI void mat(u32*o,int so,const u16(*M)[24],const u32*y,int sy,int n){u32 T[64];F(i,n){bt(T,y+sy*i);F(j,24)if(M[i][j])ba(o+so*j,M[i][j],T,TE);}} // o += M y, fixed M
#define EACH(i,m) F(z_,2)for(u32 i,m_=(m)>>32*z_;m_&&(i=32*z_+__builtin_ctz(m_),1);m_&=m_-1)
static NI void fill(void){F(i,D1){F(z,CW/16)ho(c[i]+16*z,S_.kc,4*i+z,HI);F(b,16)c[i][b]&=-(i<D0),c[i][16+b]&=(!i&&SL?4095:255)<<15|(i<D0?32767:i<WL?15<<11:0);}}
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
 {TW[3],(u32*)(Q[2].m0+32),TW[KM%12]+KM/12,TW[10]+1,TW[11]+2,TW[9]+3}
#endif
}; // inputs of lane A, lane B and the known answer
#define PL(w,u) w+(u)/96*384+(u)%3*128
static NI void force(int a){u32*w=(u32*)U.m.l;fill();zap(w,3072);F(z,2)mat(w+384*z,16,AE,*c+16*z,32,a|!z?D0:WL);if(!a)F(u,41)W[u]=unco(PL(w,100+u),16,(u+4)/3,0);F(u,100)put(PL(w,u),u/3%32,a?((L*)pi)[u]:(L){pack((u8*)pi+16*u),pack((u8*)pi+16*u+8)});F(i,384)w[384+i]&=i<128?3:1;F(z,2)mat(*c+16*z,32,I1,w+384*z,16,24);} // values at the three points; wires forced
static NI void cells(const u32*const*I){u32*w=(u32*)U.m.l,*z=w+96,*s=z+64,*m=(u32*)q_->m0;L*e=(L*)(m+64),*cj=(L*)(m+8),*mu=cj+5,*u=X+2,*nu=X+12;kd(z,*I);hi(S_.kc,T_TAPE,z+8);cpw(pi+384,z,8);aes(z,0,&e->a,xs,pi);same(e,I[1],8);cpw(m+44,I[2],8);
 static const u64 P[6]={7,2,N|KK<<16|(u64)LO<<32|(u64)ETA<<48,G1|GR<<16|(u64)CAP<<32|7ull<<48,HT,JW|1<<16|(u64)RM<<32|(u64)SL<<48};cpw(w,NETP,8);cpw(w+8,P,12);wd(m,T_GID,ZW,w,20);
 hw(s,T_NU);hu(s,w,8);hu(s,P+1,2);F(i,3)ho(nu+4*i,s,i,HI);cpw(w,m,8);cpw(w+8,I[4],8);clr(w+16,64);wd(w+60,T_REQ,ZW,w,32);hw(s,T_DER);hu(s,w,16);hu(s,e,8);hu(s,m+44,8);ho(w,s,0,HI);cpw(z,w+8,8);
 cpw(pi+392,z,8);aes(z,1,&cj->a,xs,pi);w[9]=0;F(i,5)w[8]=i,wd(u+2*i,T_PAD,ZW,w,10);F(j,5){ad(u+j,cj+j);F(i,5)mad(u+5+j,nu+i+j,cj+i);}cpw(X,m,8);hw(s,T_PIN);hu(s,X,48);ho(mu,s,0,HI);
 F(j,5)if(j<2)ad(cj+j,e+j);else mad(cj+j,mu+j-2,e),mad(cj+j,mu+j-1,e+1);wd(sid,T_SID,m,m+8,44);cpw(w,I[3],8);cpw(w+8,m,52);cpw(w+68,I[5],8);cpw(w+76,pi+384,16);hu(S_.kc,w,92);force(0);if(SL)F(i,4)((u16*)(m+52))[i]=get(c[0]+16,23+i);}
static void pre_(void){F(i,2)hi(S_.rs,T_LEAF+i,sid),cpw(S_.ms+8*i,S_.rs,8);hi(S_.rs,T_ROOT,sid);} // states after (tag, sid)
static void leaf(u32*o,const u32*y,int p){hc(o,S_.ms,y,0,64);if(K8)hc(o,o,y+16,0,64);hc(o,o,y+CW-16,p,64|10<<8);}
static void node(u32*o,u32*b,int v,int p){if(v<=SL){F(i,6)b[6+i]=b[8+i];*(u64*)(b+12)=q_->m0[26];b[14]=b[15]=0;}hc(o,S_.ms+8,b,v<<24|p,(v<=SL?56:64)|10<<8);}
static int hit(const u16*J,int v,int p){F(i,LO)if(J[i]>>v==p)return i+1;return 0;}
static void shift(int q){u32 t[16];F(i,4)zap(*U.t.w+64*i,16);if(q)F(i,6){int g=q>7||q&q+1;if(g){clr(t,64);for(u32 x=32*q>>i;x;x&=x-1)x16(t,TW[__builtin_ctz(x)]);}for(int b=0;b+(1<<i)<D1;b+=2<<i){int n=D1-b-(1<<i);if(n>1<<i)n=1<<i; // c(X) -> c(X + x_(32 q))
 if(!g)SH[6*(31-__builtin_clz(q))+i]((u32*)c[b],CW/4*n-1);else F(e,n)bfm((u32*)c[b+e],(u32*)c[b+e+(1<<i)],t,*U.t.w);}}}
static NI void tree(void){u32(*w)[CW]=U.t.w,(*st)[8]=U.t.st;u16 o[HT+1];const u16*J=q_->J;int n=0;if(lane){zap(&U,8*CAP);zap(&V,sizeof V);F(v,HT+1){o[v]=n;F(i,LO)if(hit(J,v,J[i]>>v)==i+1&&!hit(J,v,J[i]>>v^1))n+=lb(v);}}
 int sp=0,pv=0;pre_();MK(22);F(cs,nN/16){if(cs&1){cpy(w,c,16);F(e,K8?3*D1-48:32)x16(*w+16*e,c[16]+16*e);fft1(*w);}else shift(cs/2^pv),pv=cs/2,cpy(w,c,16),fft0(*w);int any=lane&&hit(J,4,cs);
  F(e,16){int p=16*cs+e,v=0,j;if(any&&(j=hit(J,0,p)))F(r,NR)*(r<ROWS?V.col[j-1]+r:V.ex[j-1]+r-ROWS)=get(w[e]+r/32*16,r%32);leaf(st[sp],w[e],p);sp++;
   for(;p&1;p>>=1,v++){sp--;if(lane&&(any||v>3)){int a=!hit(J,v,p-1),b=!hit(J,v,p);if(a&&(!b||v==HT))cpw(U.t.nd+o[v],st[sp-1],lb(v)),o[v]+=lb(v);if(b&&(!a||v==HT))cpw(U.t.nd+o[v],st[sp],lb(v)),o[v]+=lb(v);}
    if(v==HT){hu(S_.rs,st,16);sp=0;break;}node(st[sp-1],st[sp-1],v+1,p>>1);}}}ho(q_->root,S_.rs,0,0);
 if(!lane)shift(pv);}
static void lam(L*la){F(i,4)la[i]=f[i];la[64]=ONE;F(i,7){int n=i<4?4<<i:1<<i-4;L*a=la+(i<4?0:64);F(j,n){mul(a+j+n,a+j,f+4+i);ad(a+j,a+j+n);}}} // 64 low, 8 high factors
static NI void abc(L*o,const L*T,int j){zap(o,96);F(z,2){u32 x=xs[2*j+z],y=ainv(pi[2*j+z]);F(q,4){gath(o+z,T+32*q,x,8);gath(o+2+z,T+32*q+8,y,8);gath(o+4+z,T+32*q+16,(x&255)|y<<8,16);x>>=8;y>>=8;}}}
static NI void zero(L*A4,L*E4,L*chi){L*A=U.m.l,*B=A+193,*C=A+386,*E=X,*T=A+579,*tu=A+707,*o6=A+718,e2_[2],m[3],*pw=W+10,*g=A,*u=g+16,*R=u+16;u32 y[32];
 rnd(q_->m0,52+SA/4,0,g,8*RM+8);F(i,47*RS){L x=Z;F(t,RM+1)ad(&x,g+2*t),mul(g+2*t,g+2*t,g+2*t+1);if(i%RS<=RM)g64(&x.a,INV),g64(&x.b,INV),X[i%RS*50+i/RS]=x;}
 F(k,D1){zap(u,256);F(t,RM+1)if(PM[t][k]){zap(y,128);EACH(i,PM[t][k])x16(y,c[i]),x16(y+16,c[i]+16);F(b,16)g32(u+b,X+50*t,y[b],32),g32(u+b,X+50*t+32,y[16+b]&32767,18);}fs(u);F(i,8)((u16*)u)[i]^=get(c[k]+16,15+i);g64(&u->a,FW);g64(&u->b,FW);R[k]=*u;}
 MK(4);rnd(R,ETA*D1/2,4,tu,36);if(LITE&&kat)return absorb(tu,36,q_->pre);
 E[0]=ONE;F(v,8)for(int j=(1<<v)-1;j>=0;j--){L p=E[j];mul(E+2*j+1,&p,tu+8-v);E[2*j]=sm(E+2*j+1,&p);}
 clr(T,768);F(p,383){if(~p&1)mul(e2_+1,E+p/2,tu),*e2_=sm(e2_+1,E+p/2);u32 x=xs[p],y=ainv(pi[p]),v[3]={x,fr4(y,7),fr4(y,1)},k[3];F(q,3){u32 a=v[q],b=a^a>>8,w=m4(b>>16&255,OMG),u=(a>>8^a>>24)&255;k[q]=((b^b>>16)&255)|(u^w)<<8|((u^w^b>>16)&255)<<16;} // k3,k2,k1
  u32 o[2];F(q,2)o[q]=m4(k[q+1],(k[0]&255)*0x10101)^m4(k[q+1]<<8,(k[0]>>8&255)*0x10100)^m4(k[q+1]<<16,k[0]&0xff0000);F(q,3)macc(T+16*q,e2_+p%2,(o[0]>>(16-8*q)&255)|(o[1]>>(16-8*q)&255)<<8,16);}
 F(q,3){m[q]=fin(T+16*q,16);L x=pad(10+q);ad(m+q,&x);}
 {L r,r2,r3,o;rnd(m,12,3,&r,4);mul(&r2,&r,&r);mul(&r3,&r2,&r);mul(pw,&r2,&r2);ad(pw,&r);mul(pw+1,pw,&r);mul(pw+2,pw,&r2);*Y=Z;F(q,3)mad(Y,pw+q,m+q);ad(&r2,&r);f[0]=sm(&r3,&ONE);f[1]=sm(&r3,&r2);lk(&o,&r2,PT+2);ad(&o,&r);f[2]=sm(&r3,&o);f[3]=sm(f+2,&r2);}
 F(i,8){u64 x=em(FR[7][i]|FR[1][i]<<8),y=em(FR[7][i]);F(q,4){L*t=T+32*q+i;lk(t,f+q,&TO[i].a);lk(t+8,f+q,&x);lk(t+16,f+q,&y);lk(t+24,f+q,&TO[8+i].a);}}
 F(i,7){int q=192>>i;m[0]=pad(13+2*i);m[1]=pad(14+2*i);L s=Z;if(i)F(j,q)E[j]=sm(E+2*j,E+2*j+1);F(j,q){L*a=A+2*j,*b=B+2*j,*g=C+2*j;if(!i)abc(a=o6,T,j),b=a+2,g=a+4;L x,y=sm(g,g+1);mad(&y,a,b);mad(&y,a+1,b+1);mad(m,E+j,&y);ad(a+1,a);ad(b+1,b);ad(g+1,g);mul(&x,a+1,b+1);mad(&s,E+j,&x);}
  ad(m,&s);ad(m+1,&s);L*cc=f+4+i;rnd(m,8,1,cc,4);pw[3+2*i]=sm(tu+i,cc);mul(&s,cc,cc);pw[4+2*i]=sm(tu+i,&s);F(z,2)mad(Y,pw+3+2*i+z,m+z);F(j,q){if(!i)abc(o6,T,j);F(z,3){L*a=i?A+193*z+2*j:o6+2*z;if(!i)ad(a+1,a);mul(&s,cc,a+1);A[193*z+j]=sm(&s,a);}}}
 m[0]=Z;for(int q=7;q--;){ad(m,W+3+q);F(j,q?1<<q-1:1)mul(m,m,m);}F(q,3){L x=pad(q);mad(m,&x,B+q);A4[q]=A[q];E4[q]=E[q];}F(j,12)mad(m,W+29+j,EV+j);rnd(m,4,0,chi,4);mul(Y,Y,chi);ad(Y,m);F(j,17)mul(pw+j,pw+j,chi);}
#define SR(i) (((i)+4*((i)%4))%16)
static NI void mct(const L*g,L*o,int q,int n){for(;q<n;q+=4){L s=sm(g+q,g+q+1);ad(&s,g+q+2);ad(&s,g+q+3);F(j,4){L x=sm(g+q+j,g+q+(j+3)%4),y=sm(&s,g+q+j);mk(&y,&x,&TO[1].a);o[SR(q+j)]=y;}}}
#define TP U.m.l
#define TS (TP+256)
#define KW (TP+512)
#define LA (TP+752)
#define HP (TP+824)
#define AC X
#define L0 (X+212)
#define NU (X+292) /* tau 284, nu 24, cc 316 (11), ce 327, n7 330, k 333, s 334, w 335, x 342, o 358, O 374 (33) */
static int cur,swp;static NI void use(int u,L*w){if(swp){L x;pm2(&x,TS,w);mk(AC+u/8,&x,DU+u%8);}else{u64 y=0;kma(&y,DU+u%8,u<1600?&CE(u/8):u<1680?q_->m0+u/8-196:&ONE.a);macc(AC,w,y,32);macc(AC+32,w,y>>32,32);}}
static NI void gt(int u,const L*o,L*x,L*k){if(cur!=u>>9){cur=u>>9;zap(TP,4096);F(j,8)tabs(TP,NU+8*cur+j,7-j),mul(HP+j,X+327+cur,L0+64+j),mul(HP+8+j,X+330+cur,LA+64+j);t3(TP);} // gate u: o = weight sent back to its output; x = weight on its input, added to k
 int i=u&63,z=u>>6&7;L y;mul(&y,LA+i,LA+64+z);pm2(&y,TP,&y);ad(&y,o);ad(X+334,o);use(u,&y);mul(x,HP+z,L0+i);mad(x,HP+8+z,LA+i);ad(k,x);}
static NI void sweep(void){L*K=KW,*k=X+333,*w=k+2,*x=w+7,*o=x+16,*O=o+16,*th=X+320,*mu=(L*)q_->m0+7,y;zap(AC,3392);zap(k,32);cur=-1;w[0]=th[0];w[1]=th[1];F(j,5){w[2+j]=th[j];if(j>1)mad(w,th+j,mu+j-2),mad(w+1,th+j,mu+j-1);}
 F(g,2){zap(K,3840);zap(O,528);int s=1344+32*g,e=1512+5*g;for(int b=2*g;b<2+5*g;b++){y=w[b];F(i,16){if(i==8)mul(&y,w+b,&LZ_);o[SR(i)]=y;ad(K+224+i,&y);if(g)use(1568+16*b+i,&y);y.a=xs_(y.a,1);y.b=xs_(y.b,1);}
   for(int r=14;r>2;r--){F(i,16)gt(192*b+16*r-48+i,o+i,x+i,K+16*r-16+i);mct(x,o,0,16);}F(i,16){int u=box(b,2,i);ad(O+(u<1512?i:16+u-e),o+i);}}
  F(i,16)gt(s+16+i,O+i,x+i,K+16+i);mct(x,O,0,16);F(d,1+2*g){F(j,4)gt(e+5*d+1+j,O+17+5*d+j,x+4*d+j,K+16+4*d+j);mct(x,o,4*d,4*d+4);F(j,3)ad(O+SR(4*d+j+1),o+SR(4*d+j+1));gt(e+5*d,o+4*d,&y,K+4*d);ad(k,&y);}F(i,16)gt(s+i,O+i,x,K+i);
  for(int r=14;r>1;r--){for(int i=15;i>=0;i--){L*a=K+16*r+i;ad(a-32,a);if(i>3)ad(a-4,a);else gt(1400+52*g+4*r+i,a,x,K+16*r-4+(i+1-r%2)%4);}if(~r&1)mk(k,K+16*r,&TO[r/2-1].a);}F(i,32)use(1536+32*g+i,K+i);}
 F(i,4)gt(1532+i,&Z,x,o);u64 e=em(0x63);mk(k,k+1,&e);use(1680,k);}
static NI void dsc(L*m,L*tau,int q,L*cc){int b=1<<q%3;m[3]=pad(3+q);for(int j=b;j<8;j+=2*b)rt(tau+j,1<<q),ad(m+3,tau+j);rnd(q?m+3:m,q?4:16,0,cc,q==2?36:4);W[3+q]=*cc;mad(Y,cc,m+3);F(j,1<<q)mul(m+3,m+3,m+3);ad(Y,m+3);for(int j=3*b;j<8;j+=2*b)mad(tau+j-b,cc,tau+j);}
static NI void middle(void){L m[4],chi,*S=TS,*ce=X+327,*n7=ce+3,*la=L0,*tau=X+284,(*nu)[8]=(void*)(tau+8),*cc=tau+32,*T=TP,x;op=rd=0;cpw(h,q_[-lane].root,8);emit(h,32);emit(q_->m0+26,SA);zero(m,ce,&chi);if(LITE&&kat)return;MK(5);lam(la);clr(tau,128);
 F(s,3){mul(ce+s,ce+s,&chi);mul(m+s,m+s,ce+s);x=pad(s);ad(m+s,&x);n7[s]=ce[s];F(j,8)lk(nu[s]+j,FIXC?&chi:m+s,DB+j),mk(nu[s]+j,ce+s,DA+j);
  clr(T,256);F(z,8){zap(S,256);F(i,64){int u=512*s+64*z+i;macc(S,la+i,((u8*)pi)[u]|((u8*)xs)[u]<<8,16);}F(i,16)mad(T+i,S+i,la+64+z);}
  for(int j=1;j<9;j++){clr(S,128);F(i,8)macc(S,T+i+(j&8),FR[j-j/8][i],8);x=fin(S,8);mad(tau+j-j/8,j<8?nu[s]+j:ce+s,&x);}}
 F(q,3){int b=1<<q;dsc(m,tau,q,cc);F(s,3){F(j,8)if(j&b)rt(nu[s]+j,b),mul(nu[s]+j,nu[s]+j,cc);rt(n7+s,b);mul(n7+s,n7+s,cc);}}
 F(i,11)rt(f+i,7);lam(LA);F(s,200)CE(s)=pack((u8*)pi+8*s);F(s,3){W[s]=cc[1+s];mad(Y,W+s,m+s);mul(ce+s,ce+s,W+s);}MK(6);swp=0;sweep();T=AC;
 for(int j=1;j<8;j++){x=T[63];for(int i=62;i>=0;i--){L y=T[i];mk(&y,&x,X8+j);x=y;}tau[j]=x;}
 L*n=KW;T=TS;cc=n+8;*n=ONE;F(q,3){dsc(m,tau,3+q,cc);F(j,1<<q){x=n[j];if(j)rt(&x,8<<q);mul(n+j+(1<<q),&x,cc);}}
 zap(T,4096);tabs(T,n,0);for(int j=1;j<8;j++)F(z,2){x=n[j];if(z)mul(&x,&x,Z8+j);F(i,64){ad(T+128*z+TI(i),&x);lk(&x,&x,X8+8-j);}}t3(T);
 swp=1;sweep();S=X;static const L Z1={1,1};*m=W[9];F(i,106){L*a=S+2*i;x=(L){a->a^a->b,a->b};mul(a,a,&Z1);ad(a,a+1);a[1].a^=a[1].b;mad(a+1,&x,&Z1);mad(m,a+1,i<100?(L*)pi+i:i<105?(L*)q_->m0+i-98:&ONE);}rnd(m,4,0,W+9,4);mad(Y,W+9,m);m->a^=m->b;ad(Y,m);MK(7);
 u32*y=(u32*)TP;L*u=X+138,(*z)[3]=(void*)(u+16);u64*w=(u64*)(X+304);zap(y,6144);F(i,106){mad(S+2*i,S+2*i+1,W+9);if(i>99)mad(Y,S+2*i,i<105?(L*)q_->m0+i-98:&ONE);}F(i,127)put(PL(y,i),i/3%32,i<100?S[2*i]:W[i-100]);F(s,2)mat(y+768+384*s,16,I2,y+384*s,16,24);F(i,46)F(j,24)((u16*)(X+i+j%6/2*46))[j%2*4+j/6]=get(y+768+i/32*384+16*j,i%32);
 force(1);F(i,D0)F(s,3){zap(u,256);F(e,16)g32(u+e,X+46*s,c[i][e],32),g32(u+e,X+46*s+32,c[i][16+e],14);fs(u);z[i][s]=*u;}
 F(k,WL){F(j,4)((u16*)(w+k))[j]=get(c[k]+16,11+j);F(t,6)EACH(i,PM[t][k])if(i<D0)w[k]^=((u64*)z[i])[t];g64(w+k,FW);}
 F(k,WL){u64 v=w[k];g64(&v,INV);F(b,16)c[k][b]=(v>>b&1)|(v>>b+15&2)|(v>>b+30&4)|(v>>b+45&8);}zap(y,1536);mat(y,16,AE,*c,CW,WL);F(j,12)x=unco(PL(y,j),16,j/3,0),mad(Y,&x,EV+j);if(!FIXC)same(Y,ZW,4); // ev(W) = y
 emit(w+2,4*WW-16);op=ML;emit(w,16);absorb(w,WW,q_->pre);if(FIXC)clr(q_->pre,96);}
static u32 acc;
#define POS(f,A) static NI int f(Rec*q){u32 o[16];int n=4*HT-SL+4*(N>>HT)-4;u16 s[LO];ho(o,q->pre,18<<26|4*q->n,HI);if((kat<2||!A)&&o[6]&(1<<GR)-1)return 0;cpw(o+4,o+8,8);F(i,LO){u32 x=((u64*)o)[i/(64/HB)]>>HB*(i%(64/HB))&((1<<HB)-1);if(x>=N)return 0;int j=i;for(q->J[i]=x;j&&s[j-1]>x;j--)s[j]=s[j-1];s[j]=x;}\
 F(i,LO-1){int x=s[i]^s[i+1];if(!x)return 0;x=31-__builtin_clz(x);if(x>HT)x=HT;n+=x<SL?3*x-3:4*x-4-SL;}if(A)acc=acc*31+n;return n<=CAP;}
POS(pos,1)POS(pos2,0) // two texts of the search
static NI void mar(void*p,int n){for(u32 w=-1;;w=0){F(i,n/4)((vu*)p)[i]=w;F(i,n/4)if(((vu*)p)[i]!=w)bad[0]=bad[1]=1;if(!w)break;}} // clears and tests
static NI void wipe(int all){void(*g)(void*,int)=all>1?mar:zap;g(&S_,sizeof S_);g(X,sizeof X);if(all)g(&U,sizeof U),g(&V,sizeof V);else g(U.t.w,(u8*)(&U+1)-(u8*)U.t.w);vu z;
#ifndef NOSW /* stack measurement only */
 for(u32 w=-1;;w=0){for(vu*p=_slo;p<&z-1;)*p++=w;for(vu*p=_slo;p<&z-1;)if(*p++!=w)bad[0]=bad[1]=1;if(!w)break;} /* the stack is tested at every wipe */
#endif
}
static NI void gate(void){static const u16 RN[18]={52+SA/4,ETA*D1/2,12,8,8,8,8,8,8,8,4,16,4,4,4,4,4,4};u32*m=*U.t.w,(*a)[8]=(void*)c,*n=U.t.nd,b[26];u16 J[LO];Rec*r=(Rec*)U.t.w[8];q_=Q;const u8*p=sm_+32+SA;same(sm_+32,Q->m0+26,SA/4); // reads the stage, lane A's record, lane B's root and both lanes' key and message

 F(i,2)same(Q->m0+32,KEYP(i),8),same(Q->m0+22,MSGP(i),8);cpb(h,sm_,32);same(h,Q->root,8);same(h,Q[1].root,8);for(rd=0;rd<18;rd++){int k=RN[rd],nb=rd?rd<3?2:k==8:G1?3:0;if(rd)cpb(m,p,4*k),p+=4*k;else cpw(m,Q->m0,k);absorb(m,k,b);b[25]=0;cpb(b+25,p,nb);p+=nb;F(x,b[25]+1){ho(h,b,rd<<26|4*x,0);if(!FIXC&&!(h[6]&(rd==1?15:nb>1?7:nb))!=(x==b[25]))bad[0]=bad[1]=1,b[25]=0;} /* good and least */}
 cpb(m,sm_+ML,16);cpb(m+4,p,4*WW-16);absorb(m,WW,r->pre);cpb(&r->n,sm_+ML-3,3);if(FIXC)clr(r->pre,96);if(!pos(r))bad[0]=bad[1]=1;same(r->pre,Q->pre,26+(LO+1)/2);pre_();
 F(i,LO){int k=0,x=r->J[i];F(j,LO)k+=r->J[j]<x;J[k]=x;clr(m,4*CW);F(e,NR+SA/2){u32 y=e<ROWS?V.col[i][e]:e<NR?V.ex[i][e-ROWS]:((u16*)Q->m0)[49+e];F(z,16)m[e/32*16+z]|=(y>>z&1)<<e%32;}leaf(a[k],m,x);}
 int k=LO;F(v,HT){int o=0;F(i,k){int x=J[i];cpw(b+8*(x&1),a[i],8);if(i+1<k&&J[i+1]==(x^1))cpw(b+8,a[++i],8);else cpw(b+8*(~x&1),n,lb(v)),n+=lb(v);node(a[o],b,v+1,x>>1);J[o++]=x>>1;}k=o;}
 int o=0;F(i,N>>HT)if(o<k&&J[o]==i)hu(S_.rs,a[o++],8);else hu(S_.rs,n,8),n+=8;ho(b,S_.rs,0,0);same(b,Q->root,8);for(;n<U.t.nd+2*CAP;n+=2)same(n,ZW,2);}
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
void sign(const u32*_,u8*__){MK(1);out=bad[0]=bad[1]=kat=0;mar(Q,sizeof Q);mar(sm_,sizeof sm_);nN=N;image(Q->bid,IMG1);cpw(Q[1].bid,Q->bid,8);side(0);MK(2);tree();MK(3);middle();MK(11);side(1);MK(13);middle();same(Q->m0,q_->m0,80);same(Q->pre,q_->pre,25);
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
