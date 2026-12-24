// Signer of the AES-256 proof signature, relation P5 (hidden key; weights streamed in two sweeps; z, z', rho, mu are test inputs), Cortex-M4 (test code).  Staged: pass A, pass B (the two "lanes"), compare, wipe, gate, send.
typedef unsigned char u8;typedef unsigned short u16;typedef unsigned u32;typedef unsigned long long u64;typedef struct{u64 a,b;}L;typedef volatile u32 vu;
#include "tables32.h"
#ifdef FAST
enum{FMT=4,N=1536,HT=6,HB=11,LO=20,G1=0,GR=1,CAP=110,CUT=1<<20};
#else
enum{FMT=3,N=3072,HT=7,HB=12,LO=17,G1=10,GR=2,CAP=113,CUT=1<<20};
#endif
enum{ETA=6,D1=16+LO,ROWS=19,NC=21,NR=27,ML=32+8*ETA*D1+16*(34+D1)+(G1?3:0)+18,LEN=ML+152*LO+32*CAP,T_GID=0,T_KEY,T_SID,T_KC,T_RND,T_LEAF,T_NODE,T_ROOT,T_ABS,T_COIN};
#define F(i,n) for(int i=0;i<(int)(n);i++)
#define NI __attribute__((noinline))
#define AD(t,e,i) (14u<<22|(t)<<16|(e)<<8|(i))
#define HI 0x80000000u
#define IN ((const u32*)0x50030000) /* z, net, z', bid, m, req, noise, rho, kat, mu */
#define NETP (IN+8)
#define MSGP(l) (IN+32)
#define REQP(l) (IN+40)
#define NOISEP (IN+48)
#define KATP (IN+64)
extern const u32 etx[];
#define IMG0 ((const u32*)0x08000000)
#define IMG1 etx
#define MK(x) (*(vu*)0x40000000=(x))
#define PORT ((vu*)port_)
#define STROBE(e) (*(vu*)0x40000008=(e))
#define _slo ((u32*)0x2003f800)
u32 port_[128]__attribute__((section(".tx"),used));
static const u32 ZW[16];
static void cpb(void*d,const void*s,u32 n){F(i,n)((volatile u8*)d)[i]=((u8*)s)[i];} static NI void cpw(void*d,const void*s,u32 n){F(i,n)((vu*)d)[i]=((u32*)s)[i];} static NI void clr(void*p,int n){F(i,n/4)((vu*)p)[i]=0;}
void hc(void*o,const void*cv,const void*m,u32 lo,u32 hi),fft0(u32*),fft1(u32*),cvt(const void*,void*),bfm(u32*x,u32*y,const u32*t,u32*T),mul(L*r,const L*a,const L*b),kma(u64*r,const u64*a,const u64*b),pm2(L*r,const L*t,const L*x),x16(void*a,const void*b),macc(L*a,const L*w,u32 b,int n),gath(L*r,const L*t,u32 b,int n),cpy(void*d,const void*s,int n),g64(u64*,const u64*),zap(void*,int);extern void(*const SH[15])(u32*,int);
#define hc(o,k,m,l,u) hc(o,k,m,(l)|FMT<<24,u)
static NI void ch(u32 a,u32*st,const u32*w,int n){for(;n>0;n-=16,w+=16){u32 b[16];clr(b,64);cpw(b,w,n<16?n:16);hc(st,st,b,0,a++);}}
static inline void ad(L*r,const L*a){r->a^=a->a;r->b^=a->b;} static inline L sm(const L*a,const L*b){L r={a->a^b->a,a->b^b->b};return r;}
static void mad(L*r,const L*a,const L*b){L t;mul(&t,a,b);ad(r,&t);} static const L Z={0,0},ONE={1,0},LZ_={0,1};
static NI void mk(L*r,const L*a,const u64*k){kma(&r->a,&a->a,k);kma(&r->b,&a->b,k);} static NI void lk(L*r,const L*a,const u64*k){L t=Z;mk(&t,a,k);*r=t;} static u64 em(u32 s){L r=Z;gath(&r,TO,s,16);return r.a;}
static u32 ev(u32 x){x&=0x55555555;x=(x|x>>1)&0x33333333;x=(x|x>>2)&0x0f0f0f0f;x=(x|x>>4)&0x00ff00ff;return (x|x>>8)&0xffff;} static NI u32 e2(u64 x){return ev(x)|ev(x>>32)<<16;}
static NI void rt(L*a,int n){while(n--){L e={e2(a->a),e2(a->b)},o={e2(a->a>>1),e2(a->b>>1)};mk(&e,&o,&SQX);a->a=e.a;a->b=0;mk(a,&SQZ,&e.b);}}
static NI L fin(L*a,int n){L r=a[0];for(int i=1;i<n;i++)mk(&r,a+i,&TO[i].a);return r;}
#define TI(i) (2*(i)+1-((i)&1))
static inline u64 x32(u64 x){u64 h=x>>32;return x<<32^h^h<<1^h<<3^h<<4;} static inline u64 xs_(u64 x,int s){u32 l=x,g=x>>32,h=g>>(32-s);return (u64)(g<<s|l>>(32-s))<<32|(l<<s^h^h<<1^h<<3^h<<4);}
static NI void tabs(L*T,const L*q,int j){F(z,2){L p=*q;if(z)mul(&p,q,ZF+j);if(j<5)F(i,64)ad(T+TI(i),&p),p.a=xs_(p.a,1<<j),p.b=xs_(p.b,1<<j);else F(i,64){ad(T+TI(i),&p);F(k,1<<(j-5))p.a=x32(p.a),p.b=x32(p.b);}T+=128;}} // T += (x -> q x^(2^j))
static NI void t3(L*T){F(i,64)T[4*i+3]=sm(T+4*i+1,T+4*i+2);}
static inline u32 xt4(u32 a){return (a&0x7f7f7f7f)<<1^(a>>7&0x01010101)*27;} static NI u32 m4(u32 a,u32 b){u32 r=0;F(i,8){r^=a&(b>>i&0x01010101)*255;a=xt4(a);}return r;}
static NI u32 fr4(u32 a,int j){u32 r=0;F(i,8)r^=(a>>i&0x01010101)*FR[j][i];return r;} static inline u32 rl4(u32 a,int s){u32 m=(255>>s)*0x01010101u;return (a&m)<<s|(a&~m)>>(8-s);}
static u32 ainv(u32 x){return rl4(x,1)^rl4(x,3)^rl4(x,6);} static NI u32 sb4(u32 x){u32 a=fr4(x,1),b=m4(a,x),c=fr4(b,2),d=m4(c,b);x=m4(m4(fr4(d,4),c),a);return x^rl4(x,1)^rl4(x,2)^rl4(x,3)^rl4(x,4);}
static NI u64 pack(const u8*b){u64 r=0;for(int j=7;j>=0;j--){L t=Z;gath(&t,TO,b[j],8);r=xs_(r,1)^t.a;}return r;}
#define R32(x,n) ((x)>>(n)|(x)<<(32-(n)))
static int box(int b,int r,int i){int g=b>1,c=i/4;return r>2?192*b+16*(r-3)+i:(b-2*g>>c&1)&&(r==2||i%4==0)?1512+5*(g+c)+(r-1)*(1+i%4):1344+32*g+16*(r-1)+i;}
static NI void aes(u32*w,int g,u64*o,u32*x,u32*v){u32 rc=1;for(int i=8;i<60;i++){u32 t=w[i-1];if(i%4==0){if(i%8==0)t=R32(t,8);x[350+13*g+i/4]=t;t=sb4(t);v[350+13*g+i/4]=t;t^=0x63636363;if(i%8==0)t^=rc,rc*=2;}w[i]=t^w[i-8];}
 F(q,2+3*g){u32 s[4]={w[0]^q&1,w[1]^q>>1&1,w[2]^q>>2,w[3]},y[4];for(int r=1;r<15;r++){F(i,4)y[i]=sb4(s[i]);F(i,16){int u=box(2*g+q,r,i);((u8*)x)[u]=((u8*)s)[i];((u8*)v)[u]=((u8*)y)[i];}
  F(i,4){u32 a=y[i]&255|y[(i+1)&3]&0xff00|y[(i+2)&3]&0xff0000|y[(i+3)&3]&0xff000000,b=R32(a,8);s[i]=w[4*r+i]^0x63636363^(r<14?xt4(a^b)^b^R32(a,16)^R32(a,24):a);}}F(i,2)o[2*q+i]=pack((u8*)(s+2*i));}}
typedef struct{u64 m0[30];u32 bid[8],root[8],pre[24],n;u16 J[LO+1];}Rec; // public once released: (gid, c, mu, m, sid), root, last call's key and block, nonce, positions
#ifndef KAT
#define KAT 0
#endif
static Rec Q[2+!!KAT],*q_;static struct{u32 zc[8],kc[16],h[16],pi[400],xs[444];L W[26],f[11];}S_;static u64 c[D1][32];static u8 sm_[ML+3&~3] __attribute__((aligned(4)));static u32 op,rd,lane,nN,kat;u32 out;vu bad[2];
#define h S_.h
#define pi S_.pi
#define xs S_.xs
#define W S_.W
#define f S_.f
#define sid ((u32*)(q_->m0+26))
static union{struct{u32 col[LO][38],nd[CAP][8],ex[LO][16],w[16][64],T[256],st[HT+2][8],y[64];}t;L l[963];}U;
#define CL ((L*)c)
#define CE(s) c[LO+((s)&15)][(s)>>4]
static NI void same(const void*a,const void*b,int n){F(i,n)if(((vu*)a)[i]!=((vu*)b)[i])bad[0]=1;while(n--)if(((vu*)b)[n]^((vu*)a)[n])bad[1]=1;}
static void emit(const void*p,int n){if(lane)cpb(sm_+op,p,n);op+=n;}
static NI void absorb(const void*m,int n,u32*b){cpw(b,h,8);ch(AD(T_ABS,rd,0),b,m,n/16*16);clr(b+8,64);cpw(b+8,(u32*)m+n/16*16,n%16);} // n in 32-bit words; b = key, last block
#ifndef FIXC
#define FIXC 0 /* trace test: challenges ignore the messages, and one public operand, the padded message of step 4 (sent in the signature), is replaced by the challenge chi */
#endif
static NI void rnd(const void*m,int n,int g,void*coin,int nc){u32 b[24],x=0,*p=b+8+n%16;if(rd)emit(m,4*n);absorb(m,n,b);if(FIXC)clr(b,96);
 if(g){u32 k=0,T=!rd?0:g>3?430:g>1?208:40,z=rd>16;for(*p=0;*p<T||!k&&*p<(!rd?28<<G1:g>1?999:256);++*p){hc(h,b,b+8,0,AD(T_COIN,rd,0));u32 y=h[6]<<(32-g),o=h[0]|h[1]|h[2]|h[3]|!z;y=~k&~-((y|-y)>>31)&-((o|-o)>>31);x|=*p&y;k|=y;}int nb=!rd?3:g>1?2:1;if(!k)bad[0]=bad[1]=1;emit(&x,nb);} // least nonce; small grinds run a fixed count
 *p=x;hc(h,b,b+8,0,AD(T_COIN,rd,0)|HI);cpw(coin,h,4);if(nc>4){cpw((u32*)coin+4,h+8,8);for(int i=12,j=1;i<nc;i+=16)hc((u32*)coin+i,b,b+8,j++,AD(T_COIN,rd,0)|HI);}rd++;} // coin: room for whole blocks
static int pc(int q){return 1+q+(q>14)*17;} static NI L pad(int q){int s=pc(q);L r={CE(s),CE(s+16)};return r;} static L m0(int i){L r={c[i][19],c[i][20]};return r;}
static NI void fill(int n){u64 t[8];F(r,NR)F(i,n){if(i%8==0)hc(t,S_.zc,S_.kc,i/8,AD(T_RND,r,0)|HI);c[i][r]=t[i%8];}}
static NI void image(u32*w){MK(20);
#ifdef VEC
 cpw(w,IN+24,8);
#else
 static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};cpw(w,IV,8);for(const u32*p=IMG0;p<IMG1;p+=16)(hc)(w,w,p,0,0);
#endif
 MK(21);}
static NI void cells(void){u32*w=(u32*)U.l,*z=w+96,*m=(u32*)q_->m0;L*e=U.l+64,*cj=(L*)(m+8),*mu=cj+5;cpw(S_.zc,IN+56,8);cpw(mu,IN+72,16);F(g,2){cpw(z,IN+16*g,8);cpw(pi+384+8*g,z,8);aes(z,g,g?&cj->a:&e->a,xs,pi);}F(j,5)if(j<2)ad(cj+j,e+j);else mad(cj+j,mu+j-2,e),mad(cj+j,mu+j-1,e+1);cpw(m+44,MSGP(lane),8);
 static const u64 P[8]={1,2,N|16<<16|(u64)LO<<32|(u64)ETA<<48,G1|GR<<16|(u64)CAP<<32|7ull<<48,HT};hc(m,NETP,P,0,AD(T_GID,0,0));cpw(sid,m,8);ch(AD(T_SID,0,0),sid,m+8,44);
 cpw(w,q_->bid,8);cpw(w+8,m,52);cpw(w+60,REQP(lane),8);cpw(w+68,NOISEP,8);cpw(w+76,pi+384,16);cpw(S_.kc,S_.zc,8);ch(AD(T_KC,0,0),S_.kc,w,92);cpw(S_.kc+8,sid,8);fill(D1);F(s,200)CE(96+s)=pack((u8*)pi+8*s);}
static void leaf(u32*o,const u32*y,int p){hc(o,sid,y,p,AD(T_LEAF,0,0));F(i,3)hc(o,o,y+16+16*i,p,AD(T_LEAF,0,i+1));}
static int hit(const u16*J,int v,int p){F(i,LO)if(J[i]>>v==p)return i+1;return 0;}
static int sibs(const u16*J,u8*o){int n=0,t=N>>HT;F(v,HT+1){o[v]=n;F(i,LO)if(hit(J,v,J[i]>>v)==i+1){if(v<HT)n+=!hit(J,v,J[i]>>v^1);else t--;}}return n+t;}
static void shift(int q){u32 t[16];if(q)F(i,6){int g=i>4||q>7||q&q+1;if(g){clr(t,64);for(u32 x=32*q>>i;x;x&=x-1)x16(t,TW[__builtin_ctz(x)]);}for(int b=0;b+(1<<i)<D1;b+=2<<i){int n=D1-b-(1<<i);if(n>1<<i)n=1<<i; // c(X) -> c(X + x_(32 q))
 if(!g)SH[5*(31-__builtin_clz(q))+i]((u32*)c[b],8*n);else F(e,n)bfm((u32*)c[b+e],(u32*)c[b+e+(1<<i)],t,U.t.T);}}}
static NI void tree(void){u32(*w)[64]=U.t.w,(*st)[8]=U.t.st,*y=U.t.y;u8 o[HT+1];const u16*J=q_->J;zap(&U,sizeof U);if(lane)sibs(J,o);
 F(i,D1){clr(y,256);F(r,NR){g64(c[i]+r,INV);u32 a=c[i][r],b=c[i][r]>>32;F(k,8)y[4*k+r/8]|=(a>>4*k&15)<<4*(r&7),y[32+4*k+r/8]|=(b>>4*k&15)<<4*(r&7);}cpy(c[i],y,1);}
 int sp=0,pv=0;cpw(q_->root,sid,8);MK(22);F(cs,nN/16){if(cs&1){cpy(w,c,16);F(e,64)x16(*w+16*e,c[16]+8*e);fft1(*w);}else shift(cs/2^pv),pv=cs/2,cpy(w,c,16),fft0(*w);int any=lane&&hit(J,4,cs);
  F(e,16){int p=16*cs+e,v=0,j;cvt(w[e],y);if(any&&(j=hit(J,0,p)))cpw(U.t.col[j-1],y,38),cpw(U.t.ex[j-1],y+38,16);leaf(st[sp],y,p);sp++;
   for(;p&1;p>>=1,v++){sp--;if(lane&&(any||v>3)){int a=!hit(J,v,p-1),b=!hit(J,v,p);if(a&&(!b||v==HT))cpw(U.t.nd[o[v]++],st[sp-1],8);if(b&&(!a||v==HT))cpw(U.t.nd[o[v]++],st[sp],8);}
    if(v==HT){hc(q_->root,q_->root,st,0,AD(T_ROOT,0,p>>1));sp=0;break;}hc(st[sp-1],sid,st[sp-1],p>>1,AD(T_NODE,v+1,0));}}}
 if(!lane){shift(pv);F(i,D1)cvt(c[i],y),cpy(c[i],y,1);}}
static void lam(L*la){F(i,4)la[i]=f[i];la[64]=ONE;F(i,7){int n=i<4?4<<i:1<<i-4;L*a=la+(i<4?0:64);F(j,n){mul(a+j+n,a+j,f+4+i);ad(a+j,a+j+n);}}} // 64 low, 8 high factors
static NI void abc(L*o,const L*T,int j){zap(o,96);F(z,2){u32 x=xs[2*j+z],y=ainv(pi[2*j+z]);F(q,4){gath(o+z,T+32*q,x,8);gath(o+2+z,T+32*q+8,y,8);gath(o+4+z,T+32*q+16,(x&255)|y<<8,16);x>>=8;y>>=8;}}}
static NI void zero(L*A4,L*E4,L*chi){L*A=U.l,*B=A+193,*C=A+386,*E=CL,*T=A+579,*tu=A+707,*o6=A+718,e2_[2],m[3],*pw=W+9;u64*G=(u64*)A,*R=G+32;
 rnd(q_->m0,52,kat?0:G1,G,2*(NC+ETA-1));F(e,ETA)F(i,D1){u64*r=R+e*D1+i;*r=c[i][NC+e];F(k,NC)kma(r,G+e+k,c[i]+k);}MK(4);rnd(R,2*ETA*D1,4,tu,36);
 E[0]=ONE;F(v,8)for(int j=(1<<v)-1;j>=0;j--){L p=E[j];mul(E+2*j+1,&p,tu+8-v);E[2*j]=sm(E+2*j+1,&p);}
 clr(T,768);F(p,383){if(~p&1)mul(e2_+1,E+p/2,tu),*e2_=sm(e2_+1,E+p/2);u32 x=xs[p],y=ainv(pi[p]),v[3]={x,fr4(y,7),fr4(y,1)},k[3];F(q,3){u32 a=v[q],b=a^a>>8,w=m4(b>>16&255,OMG),u=(a>>8^a>>24)&255;k[q]=((b^b>>16)&255)|(u^w)<<8|((u^w^b>>16)&255)<<16;} // k3,k2,k1
  u32 o[2];F(q,2)o[q]=m4(k[q+1],(k[0]&255)*0x10101)^m4(k[q+1]<<8,(k[0]>>8&255)*0x10100)^m4(k[q+1]<<16,k[0]&0xff0000);F(q,3)macc(T+16*q,e2_+p%2,(o[0]>>(16-8*q)&255)|(o[1]>>(16-8*q)&255)<<8,16);}
 F(q,3){m[q]=fin(T+16*q,16);L x=pad(9+q);ad(m+q,&x);}
 {L r,r2,r3,o;rnd(m,12,3,&r,4);mul(&r2,&r,&r);mul(&r3,&r2,&r);mul(pw,&r2,&r2);ad(pw,&r);mul(pw+1,pw,&r);mul(pw+2,pw,&r2);ad(&r2,&r);f[0]=sm(&r3,&ONE);f[1]=sm(&r3,&r2);lk(&o,&r2,PT+2);ad(&o,&r);f[2]=sm(&r3,&o);f[3]=sm(f+2,&r2);}
 F(i,8){u64 x=em(FR[7][i]|FR[1][i]<<8),y=em(FR[7][i]);F(q,4){L*t=T+32*q+i;lk(t,f+q,&TO[i].a);lk(t+8,f+q,&x);lk(t+16,f+q,&y);lk(t+24,f+q,&TO[8+i].a);}}
 F(i,7){int q=192>>i;m[0]=pad(12+2*i);m[1]=pad(13+2*i);L s=Z;if(i)F(j,q)E[j]=sm(E+2*j,E+2*j+1);F(j,q){L*a=A+2*j,*b=B+2*j,*g=C+2*j;if(!i)abc(a=o6,T,j),b=a+2,g=a+4;L x,y=sm(g,g+1);mad(&y,a,b);mad(&y,a+1,b+1);mad(m,E+j,&y);ad(a+1,a);ad(b+1,b);ad(g+1,g);mul(&x,a+1,b+1);mad(&s,E+j,&x);}
  ad(m,&s);ad(m+1,&s);L*cc=f+4+i;rnd(m,8,1,cc,4);pw[3+2*i]=sm(tu+i,cc);mul(&s,cc,cc);pw[4+2*i]=sm(tu+i,&s);F(j,q){if(!i)abc(o6,T,j);F(z,3){L*a=i?A+193*z+2*j:o6+2*z;if(!i)ad(a+1,a);mul(&s,cc,a+1);A[193*z+j]=sm(&s,a);}}}
 m[0]=Z;F(q,6){L x=pad(3+q);F(j,1<<q)mul(&x,&x,&x);ad(m,&x);}F(q,3){L x=pad(q);mad(m,&x,B+q);A4[q]=A[q];E4[q]=E[q];}F(j,16){L x=m0(LO+j);ad(m,&x);mk(m,(L*)(c[LO+j]+4),PT+j);}rnd(m,4,0,chi,4);F(j,17)mul(pw+j,pw+j,chi);}
#define SR(i) (((i)+4*((i)%4))%16)
static NI void mct(const L*g,L*o,int q,int n){for(;q<n;q+=4){L s=sm(g+q,g+q+1);ad(&s,g+q+2);ad(&s,g+q+3);F(j,4){L x=sm(g+q+j,g+q+(j+3)%4),y=sm(&s,g+q+j);mk(&y,&x,&TO[1].a);o[SR(q+j)]=y;}}}
#define TP CL
#define TQ U.l
#define TS (U.l+256)
#define KW (U.l+512)
#define LA (U.l+752)
#define AC ((L*)pi)
#define NU (U.l+832) /* tau 824, nu 24, cc 856 (11), ce 867, n7 870, k 873, s 874, w 875, x 882, o 898, O 914 (33) */
static int cur,swp;static NI void use(int u,L*w){if(swp){L x;pm2(&x,TS,w);mk(AC+u/8,&x,DU+u%8);}else{u64 y=0;kma(&y,DU+u%8,u<1600?&CE(96+u/8):u<1680?q_->m0+u/8-196:&ONE.a);macc(AC,w,y,32);macc(AC+32,w,y>>32,32);}}
static NI void gt(int u,const L*o,L*x,L*k){if(cur!=u>>9){cur=u>>9;zap(TP,4096);zap(TQ,4096);F(j,8)tabs(TP,NU+8*cur+j,7-j);tabs(TQ,U.l+867+cur,7);tabs(TQ,U.l+870+cur,0);t3(TP);t3(TQ);} // gate u: o = weight sent back to its output; x = weight on its input, added to k
 L l,y;mul(&l,LA+(u&63),LA+64+(u>>6&7));pm2(&y,TP,&l);ad(&y,o);ad(U.l+874,o);use(u,&y);pm2(x,TQ,&l);ad(k,x);}
static NI void sweep(void){L*K=KW,*k=U.l+873,*w=k+2,*x=w+7,*o=x+16,*O=o+16,*th=U.l+860,*mu=(L*)q_->m0+7,y;zap(AC,3376);zap(k,32);cur=-1;w[0]=th[0];w[1]=th[1];F(j,5){w[2+j]=th[j];if(j>1)mad(w,th+j,mu+j-2),mad(w+1,th+j,mu+j-1);}
 F(g,2){zap(K,3840);zap(O,528);int s=1344+32*g,e=1512+5*g;for(int b=2*g;b<2+5*g;b++){y=w[b];F(i,16){if(i==8)mul(&y,w+b,&LZ_);o[SR(i)]=y;ad(K+224+i,&y);if(g)use(1568+16*b+i,&y);y.a=xs_(y.a,1);y.b=xs_(y.b,1);}
   for(int r=14;r>2;r--){F(i,16)gt(192*b+16*r-48+i,o+i,x+i,K+16*r-16+i);mct(x,o,0,16);}F(i,16){int u=box(b,2,i);ad(O+(u<1512?i:16+u-e),o+i);}}
  F(i,16)gt(s+16+i,O+i,x+i,K+16+i);mct(x,O,0,16);F(c,1+2*g){F(j,4)gt(e+5*c+1+j,O+17+5*c+j,x+4*c+j,K+16+4*c+j);mct(x,o,4*c,4*c+4);F(j,3)ad(O+SR(4*c+j+1),o+SR(4*c+j+1));gt(e+5*c,o+4*c,&y,K+4*c);ad(k,&y);}F(i,16)gt(s+i,O+i,x,K+i);
  for(int r=14;r>1;r--){for(int i=15;i>=0;i--){L*a=K+16*r+i;ad(a-32,a);if(i>3)ad(a-4,a);else gt(1400+52*g+4*r+i,a,x,K+16*r-4+(i+1-r%2)%4);}if(~r&1)mk(k,K+16*r,&TO[r/2-1].a);}F(i,32)use(1536+32*g+i,K+i);}
 F(i,4)gt(1532+i,&Z,x,o);u64 e=em(0x63);mk(k,k+1,&e);use(1680,k);}
static NI void dsc(L*m,L*tau,int q,L*cc){int b=1<<q%3;m[3]=pad(3+q);for(int j=b;j<8;j+=2*b)rt(tau+j,1<<q),ad(m+3,tau+j);rnd(q?m+3:m,q?4:16,0,cc,q==2?36:4);W[3+q]=*cc;for(int j=3*b;j<8;j+=2*b)mad(tau+j-b,cc,tau+j);}
static NI void middle(void){L m[4],chi,*S=U.l,*ce=S+867,*n7=ce+3,*la=LA,*tau=S+824,(*nu)[8]=(void*)(tau+8),*cc=tau+32,*T=CL,x;op=rd=0;cpw(h,Q[2*kat].root,8);emit(h,32);zero(m,ce,&chi);MK(5);lam(la);clr(tau,128);
 F(s,3){mul(ce+s,ce+s,&chi);mul(m+s,m+s,ce+s);x=pad(s);ad(m+s,&x);n7[s]=ce[s];F(j,8)lk(nu[s]+j,FIXC?&chi:m+s,DB+j),mk(nu[s]+j,ce+s,DA+j);
  clr(T,256);F(z,8){zap(S,256);F(i,64){int u=512*s+64*z+i;macc(S,la+i,((u8*)pi)[u]|((u8*)xs)[u]<<8,16);}F(i,16)mad(T+i,S+i,la+64+z);}
  for(int j=1;j<9;j++){clr(S,128);F(i,8)macc(S,T+i+(j&8),FR[j-j/8][i],8);x=fin(S,8);mad(tau+j-j/8,j<8?nu[s]+j:ce+s,&x);}}
 F(q,3){int b=1<<q;dsc(m,tau,q,cc);F(s,3){F(j,8)if(j&b)rt(nu[s]+j,b),mul(nu[s]+j,nu[s]+j,cc);rt(n7+s,b);mul(n7+s,n7+s,cc);}}
 F(i,11)rt(f+i,7);lam(la);F(s,3){W[s]=cc[1+s];mul(ce+s,ce+s,W+s);}MK(6);swp=0;sweep();T=AC;
 for(int j=1;j<8;j++){x=T[63];for(int i=62;i>=0;i--){L y=T[i];mk(&y,&x,X8+j);x=y;}tau[j]=x;}
 L*n=KW;T=TS;cc=n+8;*n=ONE;F(q,3){dsc(m,tau,3+q,cc);F(j,1<<q){x=n[j];if(j)rt(&x,8<<q);mul(n+j+(1<<q),&x,cc);}}
 zap(T,4096);tabs(T,n,0);for(int j=1;j<8;j++)F(z,2){x=n[j];if(z)mul(&x,&x,Z8+j);F(i,64){ad(T+128*z+TI(i),&x);lk(&x,&x,X8+8-j);}}t3(T);
 swp=1;sweep();la=AC;MK(7);
 L*a=S,*t=S+336;zap(a,16*672);F(i,200)a[96+i]=la[i];F(i,11)a[320+i]=la[200+i],t[320+i].a=i<10?q_->m0[4+i]:1;F(q,26)a[pc(q)]=W[q],mul(a+pc(q)+16,W+q,&LZ_);F(j,16)a[64+j].a=a[80+j].b=PT[j],a[304+j].a=1,t[304+j]=m0(LO+j);F(s,304)t[s].a=CE(s);
 F(s,4){m[0]=m[1]=Z;F(j,168>>s){mad(m,a+2*j,t+2*j);ad(a+2*j+1,a+2*j);ad(t+2*j+1,t+2*j);mad(m+1,a+2*j+1,t+2*j+1);}rnd(m,8,1,&chi,4);F(z,s<3?2:1)F(j,168>>s){L*p=a+336*z;mul(&x,&chi,p+2*j+1);p[j]=sm(&x,p+2*j);}}
 fill(LO);F(i,D1-1){t[i]=m0(i);F(r,ROWS)mk(t+i,a+r,c[i]+r);}emit(t,16*(D1-1));absorb(t,4*(D1-1),q_->pre);if(FIXC)clr(q_->pre,96);}
static NI int pos(Rec*q){u32 o[16];u8 z[HT+1];q->pre[8+4*(D1-1)%16]=q->n;hc(o,q->pre,q->pre+8,0,AD(T_COIN,21,0)|HI);if(o[6]<<(32-GR))return 0;cpw(o+4,o+8,8);F(i,LO)q->J[i]=-1;
 F(i,LO){u32 x=((u64*)o)[i/(64/HB)]>>HB*(i%(64/HB))&((1<<HB)-1);if(x>=N||hit(q->J,0,x))return 0;q->J[i]=x;}return sibs(q->J,z)<=CAP;}
static NI void mar(void*p,int n){for(u32 w=-1;;w=0){F(i,n/4)((vu*)p)[i]=w;F(i,n/4)if(((vu*)p)[i]!=w)bad[0]=bad[1]=1;if(!w)break;}} // clears and tests
static NI void wipe(int all){void(*g)(void*,int)=all>1?mar:zap;g(c,sizeof c);g(&S_,sizeof S_);if(all)g(&U,sizeof U);else g(U.t.w,(u8*)(&U+1)-(u8*)U.t.w);vu z;
#ifndef NOSW /* stack measurement only */
 for(vu*p=_slo;p<&z-4;)*p++=0;
#endif
}
static NI void gate(void){static const u8 RN[21]={52,0,12,8,8,8,8,8,8,8,4,16,4,4,4,4,4,8,8,8,8};u32*m=*U.t.w,(*a)[8]=(void*)c,(*t)[8]=a+32,*n=*U.t.nd,b[24];u16 J[LO];Rec*r=(Rec*)U.t.T;q_=Q;const u8*p=sm_+32; // reads the stage, lane A's record and lane B's root
 cpb(h,sm_,32);same(h,Q->root,8);same(h,Q[1].root,8);for(rd=0;rd<21;rd++){int k=rd==1?2*ETA*D1:RN[rd],nb=rd?rd<3?2:k==8:G1?3:0;if(rd)cpb(m,p,4*k),p+=4*k;else cpw(m,Q->m0,k);absorb(m,k,b);cpb(b+8+k%16,p,nb);p+=nb;hc(h,b,b+8,0,AD(T_COIN,rd,0));}
 cpb(m,p,16*(D1-1));absorb(m,4*(D1-1),r->pre);cpb(&r->n,sm_+ML-3,3);if(FIXC)clr(r->pre,96);if(!pos(r))bad[0]=bad[1]=1;same(r->pre,Q->pre,25+(LO+1)/2);
 F(i,LO){int k=0,x=r->J[i];F(j,LO)k+=r->J[j]<x;J[k]=x;cpw(U.t.y,U.t.col[i],38);cpw(U.t.y+38,U.t.ex[i],16);leaf(a[k],U.t.y,x);}
 int k=LO;F(v,HT){int o=0;F(i,k){int x=J[i];cpw(b+8*(x&1),a[i],8);if(i+1<k&&J[i+1]==(x^1))cpw(b+8,a[++i],8);else cpw(b+8*(~x&1),n,8),n+=8;hc(a[o],sid,b,x>>1,AD(T_NODE,v+1,0));J[o++]=x>>1;}k=o;}
 int o=0;F(i,N>>HT)if(o<k&&J[o]==i)cpw(t[i],a[o++],8);else cpw(t[i],n,8),n+=8;cpw(b,sid,8);ch(AD(T_ROOT,0,0),b,*t,8*(N>>HT));same(b,Q->root,8);for(;n<*U.t.ex;n+=8)same(n,ZW,8);}
#ifndef CK
#define CK 512
#endif
static NI void send(void){for(u32 i=0;i<LEN;i+=CK){if(bad[0])break;F(j,CK){u32 k=i+j;((volatile u8*)PORT)[j]=k<ML?sm_[k]:k<LEN?((u8*)&U)[k-ML]:0;}if(bad[1])break;STROBE(bad[0]|bad[1]);out+=CK;}clr((void*)PORT,CK);}
static NI void find(Rec*q){for(q->n=0;!pos(q);)if(++q->n>CUT){bad[0]=bad[1]=1;break;}} // least nonce, search cut at CUT
static NI void side(int i){lane=i&1;q_=Q+i;wipe(1);cells();}
void sign(const u32*_,u8*__){MK(1);out=bad[0]=bad[1]=kat=0;mar(Q,sizeof Q);mar(sm_,sizeof sm_);nN=N;image(Q->bid);image(Q[1].bid);side(0);MK(2);tree();MK(3);middle();MK(11);side(1);MK(13);middle();same(Q->m0,q_->m0,68);same(Q->pre,q_->pre,24);
#if KAT
 MK(12);kat=1;nN=KAT;side(2);tree();middle();hc(h,q_->pre,q_->pre+8,0,0);
 cpw((u32*)0x50011000,h,4);
 same(h,KATP,4);kat=0;nN=N;
#endif
 wipe(2);MK(8);if(!bad[0]&&!bad[1]){find(Q);find(Q+1);same(&Q->n,&Q[1].n,1+(LO+1)/2);MK(9);if(!bad[0]&&!bad[1]){side(1);cpb(sm_+ML-3,&q_->n,3);tree();}}
 MK(10);wipe(0);wipe(0);if(!bad[0]){gate();MK(14);send();}wipe(1);clr(sm_,sizeof sm_);clr(Q,sizeof Q);MK(15);}
void __aeabi_memcpy8(void*d,const void*s,u32 n){cpw(d,s,n/4);}void __aeabi_memclr8(void*d,u32 n){clr(d,n);}
void _start(void){sign(0,0);*(vu*)0x40000004=out;MK(99);}
