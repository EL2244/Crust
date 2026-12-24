// The shown-key signer (relation S, format 85, tables.h), cut into cells for the supervisor. No .data/.bss; whole calls of plain BLAKE3; constant time in secrets and in the challenges of stage M (the middle rounds).
typedef unsigned char u8;typedef unsigned short u16;typedef unsigned u32;typedef unsigned long long u64;typedef struct{u32 w[4];}L;
#include "tables.h"
enum{Q=K/8,E1=K/JW,DL=K+LL_+1,D0=DL+E1-2+TB,D1=D0+RM,WL=DL+E1-1,NC=ROWS+JW,NR=NC+8,CW=16,MX=GR>1,DT=MX?D0:D1,DM=MX*(D1+3)/4,RS=RM>3?8:4,HB=N>1024?11:10,VB=8*WL,MB=32+16*D1+409+VB,CE=4*(DT+DM),NZ=1,DQ=(NC/NZ+1)&~1,
 SO=513,AL=SO+128+25+32+61,SB=2*NR*LL_+8*CAP}; // SB: the whole stage
typedef struct{u32 net[8],idx[2],bid[8],m[8],req[8],noise[8],n,g,cap;}In; // voted request; n, g, cap = N, GB, CAP
typedef struct{u32 h[8],key[16],seed[8],pk[8],gid[8],hk[8],hl,he,bad,inc,pv,*v,*x;u8*sp;L ce[4];u32 al[2];L m[AL];}Z;enum{OB=__builtin_offsetof(Z,m)+16*(CE+146+48*MX)}; // OB: scratch bytes of all cells but M
#define F(i,n) for(int i=0;i<(int)(n);i++)
#define NI __attribute__((noinline))
#ifdef SMALL /* less flash */
#define SI NI
#define CO __attribute__((noinline,minsize))
#else
#define SI inline
#define CO NI
#endif
#define UR _Pragma("unroll")
#ifdef ARM
void*memcpy(void*,const void*,u32);void cmp(const u32*cv,const u32*m,u32*o,u32 p,u32 a),fft(u32*w),fft2(u32*w),kx(u32*x,u32*y,int t),bf1(u32*x,u32*y,const u32*t,u32*T),mul(L*r,const L*a,const L*b),x16(u32*a,const u32*b),macc(L*a,const L*w,u32 b,int n),gath(L*r,const L*t,u32 b,int n),cpy(u32*d,const u32*s,int n);void ax(u32*x,u32*y,u32*e,int u);
#else /* C forms of the kernels */
#include <string.h>
#define RO(x,n) ((x)>>(n)|(x)<<(32-(n)))
static void cmp(const u32*cv,const u32*mi,u32*o,u32 p,u32 ct){static const u8 P[16]={2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8},Q[8][4]={{0,4,8,12},{1,5,9,13},{2,6,10,14},{3,7,11,15},{0,5,10,15},{1,6,11,12},{2,7,8,13},{3,4,9,14}};u32 v[16]={0,0,0,0,0,0,0,0,0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,ct,0,p&255,p>>8&127},m[16],t[16],k[8];memcpy(k,cv,32);memcpy(v,cv,32);memcpy(m,mi,64);
 F(r,7){F(g,8){int a=Q[g][0],b=Q[g][1],c=Q[g][2],d=Q[g][3];v[a]+=v[b]+m[2*g];v[d]^=v[a];v[d]=RO(v[d],16);v[c]+=v[d];v[b]^=v[c];v[b]=RO(v[b],12);v[a]+=v[b]+m[2*g+1];v[d]^=v[a];v[d]=RO(v[d],8);v[c]+=v[d];v[b]^=v[c];v[b]=RO(v[b],7);}F(i,16)t[i]=m[P[i]];memcpy(m,t,64);}
 F(i,8){if(p>>15&1)o[8+i]=v[8+i]^k[i];o[i]=v[i]^v[8+i];}}
static void bf1(u32*x,u32*y,const u32*t,u32*T){F(r,16)F(b,16)if(t[r]>>(8*(b/4)+4+b%4)&1)x[r]^=y[b];}
static void x16(u32*a,const u32*b){F(i,16)a[i]^=b[i];}static void macc(L*a,const L*w,u32 b,int n){F(i,n)F(j,4)a[i].w[j]^=w->w[j]&-(b>>i&1);}static void gath(L*r,const L*t,u32 b,int n){F(i,n)F(j,4)r->w[j]^=t[i].w[j]&-(b>>i&1);}static void cpy(u32*d,const u32*s,int n){memcpy(d,s,4*CW*n);}
#endif
#define vx x16
static NI void clr(void*p,int n){u32*q=p;for(;n>15;n-=16,q+=4)q[0]=q[1]=q[2]=q[3]=0;F(i,n/4)q[i]=0;}static NI void c2(u32*m){F(i,16)((volatile u32*)m)[i]=0;}
#define Z16(m) clr(m,64);__asm__ volatile(""::"r"(m):"memory");c2(m);
/* carry-less product by masked integer products, the method of T. Pornin's constant-time GHASH in BearSSL */
static inline u64 cl(u32 x,u32 y){u32 a=x&0x11111111,b=x&0x22222222,c=x&0x44444444,d=x&0x88888888,e=y&0x11111111,f=y&0x22222222,g=y&0x44444444,h=y&0x88888888;
#define M(p,q) ((u64)p*q)
 return (M(a,e)^M(b,h)^M(c,g)^M(d,f))&0x1111111111111111|(M(a,f)^M(b,e)^M(c,h)^M(d,g))&0x2222222222222222|(M(a,g)^M(b,f)^M(c,e)^M(d,h))&0x4444444444444444|(M(a,h)^M(b,g)^M(c,f)^M(d,e))&0x8888888888888888;}
static NI void c64(u32*o,const u32*a,const u32*b){u64 l=cl(a[0],b[0]),h=cl(a[1],b[1]),m=cl(a[0]^a[1],b[0]^b[1])^l^h;o[0]=l;o[1]=l>>32^m;o[2]=h^m>>32;o[3]=h>>32;}
#define X4(x) (x^x<<1^x<<3^x<<4)
#define Y4(x) (x>>31^x>>29^x>>28)
static inline void red(u32*t){t[1]^=X4(t[3]);t[2]^=Y4(t[3]);t[0]^=X4(t[2]);t[1]^=Y4(t[2]);}static inline void x61(u32*t,const u32*q){t[1]^=q[0]<<29;t[2]^=q[0]>>3|q[1]<<29;t[3]^=q[1]>>3;red(t);}
#ifdef ARM
L ck(const u64*t,const void*x);
#else
static L ck(const u64*t,const void*x){u64 r[2]={0},y[2];memcpy(y,x,16);F(i,128)r[i/64]^=t[i%64]&-(y[i/64]>>i%64&1);L o;memcpy(&o,r,16);return o;} // one 64-bit map on both halves
#endif
#ifndef ARM
static NI void mul(L*r,const L*a,const L*b){u32 t[8],m[4],x[2]={a->w[0]^a->w[2],a->w[1]^a->w[3]},y[2]={b->w[0]^b->w[2],b->w[1]^b->w[3]};c64(t,a->w,b->w);c64(t+4,a->w+2,b->w+2);c64(m,x,y);F(i,4)m[i]^=t[i];red(m);red(t+4);x61(t,t+4);F(i,2)r->w[i]=t[i],r->w[2+i]=m[i];}
#endif
static SI void ad(L*r,const L*a){UR F(i,4)r->w[i]^=a->w[i];} static SI L sm(const L*a,const L*b){L r;UR F(i,4)r.w[i]=a->w[i]^b->w[i];return r;}
static void mad(L*r,const L*a,const L*b){L t;mul(&t,a,b);ad(r,&t);} static const L Z0={{0}},ONE={{1}},ZZ={{0,0,1}};
#ifdef ARM
void muk(L*r,const L*a,const void*k);
#else
static void muk(L*r,const L*a,const void*k){L t=Z0;memcpy(&t,k,8);mul(r,a,&t);}
#endif
static NI void mak(L*r,const L*a,const void*k){L t;muk(&t,a,k);ad(r,&t);}static NI void mun(L*r,const L*a,int i){L t=Z0;t.w[i/8*2]=1<<i%8;mul(r,a,&t);}
static NI L cv(const L*t,const void*x){L r=Z0;UR F(i,4)gath(&r,t+32*i,((u32*)x)[i],32);return r;} static L em(u32 s){L r=Z0;gath(&r,TE,s,16);return r;}
static u32 ev(u32 x){x&=0x55555555;x=(x|x>>1)&0x33333333;x=(x|x>>2)&0x0f0f0f0f;x=(x|x>>4)&0x00ff00ff;return (x|x>>8)&0xffff;}
static void rt(L*a,int n){while(n--){L e=Z0,o=Z0;u32 t[4]={a->w[0],a->w[1]};x61(t,a->w+2);t[2]=a->w[2];t[3]=a->w[3];F(i,4)e.w[i&2]|=ev(t[i])<<i%2*16,o.w[i&2]|=ev(t[i]>>1)<<i%2*16;mak(&e,&o,&SQX);*a=e;}}
static L fin(L*a,int n){L r=a[0];for(int i=1;i<n;i++)mak(&r,a+i,TE+i);return r;}
static NI void tabs(L*T,L p,int s){u32*t=T->w,x,r=32-s;F(y,2){u32 a=p.w[0],b=p.w[1],c=p.w[2],d=p.w[3];F(i,64){t[0]^=a;t[1]^=b;t[2]^=c;t[3]^=d;t+=4;if(s<32)x=b>>r,b=b<<s|a>>r,a=a<<s^X4(x),x=d>>r,d=d<<s|c>>r,c=c<<s^X4(x);else F(k,s/32)x=b,b=a^Y4(x),a=X4(x),x=d,d=c^Y4(x),c=X4(x);}mul(&p,&p,ZF+__builtin_ctz(s));}}
static inline u32 xt4(u32 a){return (a&0x7f7f7f7f)<<1^(a>>7&0x01010101)*27;} static NI u32 m4(u32 a,u32 b){u32 r=0;UR F(i,8){r^=a&(b>>i&0x01010101)*255;a=xt4(a);}return r;}
static NI u32 fr4(u32 a,int j){u32 r=0;UR F(i,8)r^=(a>>i&0x01010101)*FR[j][i];return r;} static inline u32 rl4(u32 a,int s){u32 m=(255>>s)*0x01010101u;return (a&m)<<s|(a&~m)>>(8-s);}
static u32 ainv(u32 x){return rl4(x,1)^rl4(x,3)^rl4(x,6);} static u32 sb4(u32 x){u32 a=fr4(x,1),b=m4(a,x),c=fr4(b,2),d=m4(c,b);x=m4(m4(fr4(d,4),c),a);return x^rl4(x,1)^rl4(x,2)^rl4(x,3)^rl4(x,4);}
static NI L fs(const L*u){L r;F(i,4){u32 a=0,b=0;UR for(int q=7;q>=0;q--)a=xt4(a)^u[q].w[i],b=xt4(b)^u[8+q].w[i];u32 t=b>>8&0xff00ff;r.w[i]=a^m4(t,TT*0x10001)^(t^b&0xff00ff)<<8;}return r;} // sum u[b] 2^b in coordinates over Sigma
#define h z->h
#define hb z->key
#define c ((u32(*)[CW])z->m)
#define Uw ((u32(*)[CW])(z->m+CE))
#define Ul (z->m+CE)
#define st_ ((u32(*)[8])(z->m+CE+128))
#define mk (c+DT) // two blocks: the 8 masks, coefficient 4u + v in byte v of mk[u]
#define mb ((u32(*)[16])(z->m+CE+146))

#define pi z->v
#define xs z->x
static NI void T0(const char*r,const void*hd,u32*o,u32*m){static const u32 IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};Z16(m)u8*p=(u8*)m;memcpy(p,"LS-AES P 0 key",14);if(r)p[9]=48+FMT/10,p[10]=48+FMT%10,p[11]=32,memcpy(p+12,r,5);if(hd)memcpy(m+8,hd,32);cmp(IV,m,o,64|256,0);}
static NI void up_(Z*z,const void*p,int n){int l=z->hl;while(n>0){if(l==64){cmp(z->hk,hb,z->hk,64,0);l=0;Z16(hb)}int k=n<64-l?n:64-l;memcpy((u8*)hb+l,p,k);p=(u8*)p+k;l+=k;n-=k;}z->hl=l;}
static NI void bg(Z*z,const char*r,const void*hd,const void*p,int n){T0(r,hd,z->hk,hb);Z16(hb)z->hl=0;up_(z,p,n);}
#define fz(o,a) cmp(z->hk,hb,o,z->hl|10<<8,a)
#define fz64(o,a) cmp(z->hk,hb,o,z->hl|138<<8,a)
static NI void put(Z*z,const void*p,int n){u8*d=z->sp;F(i,n)*d=((u8*)p)[i],d+=z->inc;z->sp=d;}static void sink(Z*z,void*b){z->inc=!!b;z->sp=b?b:(u8*)z->al;} // no buffer: same code, writes fall on one dead byte
static NI void ab(Z*z,const void*p,int n){z->he+=1<<26;
#ifdef FIXC
 n=0;
#endif
 if(n>928)bg(z,"abs\0",0,h,32),up_(z,p,928),fz(h,z->he>>26),p=(u8*)p+928,n-=928;bg(z,"round",0,h,32);up_(z,p,n);}
static CO void coin(Z*z,L*o,int n,int b){u32 t[16],x=0,g=0;if(b){F(y,b>1?208:40){fz(t,z->he+4*y);u32 k=-(u32)!(t[6]&(1<<b)-1)&~g;g|=k;x|=y&k;}z->bad|=~g;put(z,&x,b>1?2:1);} // least nonce, fixed tries
 for(int q=0,p=0;p<n;q++){fz64(t,z->he+4*x+q);if(!q)memcpy(h,t,32);for(int i=0;i<4&&p<n;i++)if(q||i!=1)memcpy(o+p++,t+4*i,16);}}
static void msg(Z*z,L*m,int n){put(z,m,16*n);ab(z,m,16*n);}
static NI void ids(Z*z,const In*I){u32 k[12]={7,0,1,0,I->n|K<<16,LL_|8<<16,I->g<<16,I->cap|5<<16,HT,0,JW|TB<<16,RM};bg(z,"gid\0",0,I->net,32);up_(z,k,48);fz(z->gid,0);}
static NI void keys(Z*z,const In*I){u32 m[16];bg(z,"sid\0",z->gid,z->pk,32);up_(z,I->m,32);fz(h,0);T0("leaf",h,z->key,m);T0("node",h,z->key+8,m);T0("root",h,z->hk,m);} // tree states
static NI void r0(Z*z,const In*I,const u32*rt_){z->he=0;bg(z,"round",0,rt_,32);
#ifndef FIXC
 up_(z,z->gid,32);up_(z,z->pk,32);up_(z,I->m,32);
#else
 clr(hb,64);
#endif
}
#define R32(x,n) ((x)>>(n)|(x)<<(32-(n)))
static CO void fwd(Z*z,u32*w){u32*v=pi,*x=xs,rc=1,q[8];clr(v,496);clr(x,480);F(i,4)v[120+i]=w[4+i];for(int i=8;i<60;i++){u32 t=w[i-1];if(i%4==0){if(i%8==0)t=R32(t,8);x[102+i/4]=t;t=(v[102+i/4]=sb4(t))^0x63636363;if(i%8==0)t^=rc,rc*=2;}w[i]=t^w[i-8];}
 F(b,2){u32*s=q+4*b,o[4];F(i,4)s[i]=w[i];s[0]^=b;for(int r=1;r<15;r++){F(i,4){o[i]=sb4(s[i]);if(!b||r>2)x[4*r+i+48*b-4]=s[i],v[4*r+i+48*b-4]=o[i];else if(!i)x[119-r]=s[0]&(r>1?~0u:255),v[119-r]=o[0]&(r>1?~0u:255);o[i]^=0x63636363;}
  F(i,4){u32 t=o[i]&255|o[(i+1)&3]&0xff00|o[(i+2)&3]&0xff0000|o[(i+3)&3]&0xff000000,y=R32(t,8);s[i]=w[4*r+i]^(r<14?xt4(t^y)^y^R32(t,16)^R32(t,24):t);}}L t=ck(PK,s);memcpy(z->pk+4*b,&t,16);}memcpy(z->ce,q,32);}
static NI u32 get(const u32*p,int r){u32 x=0;UR F(b,16)x|=(p[b]>>r&1)<<b;return x;}
static NI void tw(u32*o,u32 x){F(i,12)if(x>>i&1)x^=BS[i]<<12;F(r,8){u32 a=0;for(u32 y=x>>12;y;y&=y-1)a^=TS[__builtin_ctz(y)][r];F(k,2){u32 b=a&255|(a&0xff00)<<8;o[r+8*k]=((b|b<<4)&0xf0f0f0f)<<4;a>>=16;}}} // matrix of om(x mod 2^12) + symbol(x >> 12), public
static void tz(u32*T){F(i,4)T[16*i]=0;}
enum{QW=Q>2?4:2,KW=8*QW};static L trc(const L*e){L r={{e->w[2],e->w[3]}};return r;}static void fix(L*e){F(a,Q-1){L b=trc(e+a+1);mad(e+a+1,&b,TZ+3+a);}}
#define IX(w,t) (2*QW*(t&3)+2*w+t/4)
static CO void evr(L*e,u32(*R)[16],int r){F(w,QW){u16 t[8]__attribute__((aligned(4)));F(i,8)t[i]=get(R[IX(w,i)],r);e[w]=ck(DI,t);}if(Q>2)F(i,2)mad(e+i,e+2+i,TZ+2),ad(e+2+i,e+i);F(i,QW/2)mad(e+2*i,e+2*i+1,TZ+i),ad(e+2*i+1,e+2*i);fix(e);} // row r at the places, from KW residues
static NI void itp(u32(*R)[16],L*e,int r){fix(e);F(i,QW/2)ad(e+2*i+1,e+2*i),mad(e+2*i,e+2*i+1,TZ+i);if(Q>2)F(i,2)ad(e+2+i,e+i),mad(e+i,e+2+i,TZ+2);F(w,QW){L x=ck(DC,e+w);F(i,8){u32*p=R[IX(w,i)],s=((u16*)&x)[i];UR F(b,16)p[b]^=(s>>b&1)<<r;}}}
static NI void rdc(Z*z,u32(*R)[16],int i,int m,int n){u32*t=z->ce->w,o=0;tz(R[32]);for(;i<m;i++){int a=RH[i][0]>>8;if(RH[i][1]!=o)tw(t,(o=RH[i][1])<<12);if(a<n)bf1(R[RH[i][0]&255],i<NR1?c[a]:R[a],t,R[32]);}}
static NI u64 mw(u64 s,int b){static const u32 B[5]={0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000};u64 r=0;for(;s&&b<6;b++){u64 k=b<5?s&((u64)B[b]<<32|B[b]):s>>32<<32;r^=(s^k)<<(1<<b)^k;s=k>>(1<<b);}return r;} // index set times W_b
static u64 nm(int i,int t){u64 s=1ull<<i;F(b,3)if(t>>b&1)s=mw(s,b);return s;}static u64 kp(u64 s,int m,int b){u64 t=mw(s,b);return m>1?t:m?t^mw(t,b):s^t;}
static NI void fill(Z*z,int i,int n){for(;i<n;i++){fz64(c[i],4*i);u32 m=(1ull<<NR)-1&(i<DL?~0ull:i<D0?~0ull<<ROWS:~0ull<<NC);F(b,16)c[i][b]&=m;}}
// table: tape, residues mod f (sliced), wires put in. T, O: the trace sits in rows >= DL, filled last; W != 0: also pads and ev(S) (25 values)
static CO void table(Z*z,const In*I,const u32*sd,L*W,int tr){u32(*R)[16]=(void*)Ul,*T=R[32],*k=T;int n=W?D0:DL;bg(z,0,sd,I->net,32);k[0]=7;k[1]=0;up_(z,k,8);up_(z,I->idx,8);fz64(k,0);memcpy(z->seed,k+8,32);ids(z,I);if(tr)fwd(z,k);bg(z,"tape",z->seed,I->bid,32);up_(z,z->gid,32);up_(z,z->pk,32);up_(z,I->m,96);up_(z,k,32);fill(z,0,n);memcpy(z->seed,z->ce,32);
 F(i,KW)memcpy(R[i],c[i],64);rdc(z,R,0,NR1,n);L*e=(L*)T,x;if(W)W[24]=Z0;for(int r=W?NC-1:30/Q;r>=30/Q;r--){evr(e,R,r);if(W)F(a,Q){u32 u=Q*r+a-31;if(r>=ROWS)mad(W+24,e+a,SW+u+31-Q*ROWS);else if(u<24)W[u]=e[a];}}x=*e;F(i,16*KW)R[0][i]&=(1<<30/Q)-1;
 F(r,30/Q+1){F(a,QW)e[a]=a<Q&&Q*r+a<31?ck(PK,pi+4*(Q*r+a)):Z0;if(r==30/Q)ad(e,&x);itp(R,e,r);}rdc(z,R,NR1,NRH,32);F(i,K)x16(c[i],R[i]);fill(z,n,tr?DT:D0);if(MX&&tr){clr(mk,64*DM);F(i,D1){fz64(T,4*i+1);F(b,16)mk[i/4][b]|=(T[b]&255)<<i%4*8;}}}
static NI void toc2(u32*p,int n){for(;n--;p+=8){u32 t[8];UR F(r,8){u32 s=0,m=TW[28][r];UR F(b,8)s^=p[b]&-(m>>(b/4*8+4+b%4)&1);t[r]=s;}memcpy(p,t,32);}}
#ifndef ARM
static void bfy(u32*x,u32*y,u32*t){bf1(x,y,t,0);vx(y,x);}static void kx(u32*x,u32*y,int q){u32 t[16],*e=y;tw(t,q);for(;x<e;x+=16,y+=16)bfy(x,y,t);}static void fft2(u32*w){u32 t[16];for(int i=4;i>=0;i--)F(j,16>>i){tw(t,2*j+(32>>i));F(e,1<<i)bfy(w+CW*((j<<(i+1))+e),w+CW*((j<<(i+1))+e+(1<<i)),t);}}
static void fft(u32*w){u32 t[16];for(int i=3;i>=0;i--)F(j,16>>i){tw(t,2*j);F(e,1<<i)bfy(w+CW*((j<<(i+1))+e),w+CW*((j<<(i+1))+e+(1<<i)),t);}}
#endif
#ifndef ARM
static void ax(u32*x,u32*y,u32*e,int u){for(;x<e;x+=16,y+=16)bf1(x,y,TW[u],0);}
#endif
static NI void bt(u32*x,u32*y,int n,u32 q,u32*t){if(t)F(e,n)bf1(x+16*e,y+16*e,t,t+16);else for(;q;q&=q-1)ax(x,y,x+16*n,__builtin_ctz(q));} // x += om(q) y
static NI void lay(u32(*a)[16],int d,int i,u32 q,u32*t){for(int b=0;b+(1<<i)<d;b+=2<<i){int n=d-b-(1<<i);bt(a[b],a[b+(1<<i)],n>1<<i?1<<i:n,q,t);}}
static void shift(Z*z,int q){u32*y=Uw[5],k=q&q-1;tz(Uw[1]);F(i,6){u32 x=32*q>>i,*t=x>255||k&k-1?Uw[0]:0;if(t)tw(t,x);if(MX){if(i<2){F(u,DM)UR F(b,16)y[16*u+b]=i?mk[u][b]>>16:mk[u][b]>>8&0xff00ff;bt(mk[0],y,DM,x,t);}else lay(mk,DM,i-2,x,t);}lay(c,DT,i,x,t);}} // c(Y) -> c(Y + om(32 q))
static CO void cos_(Z*z,int cs){u32(*w)[CW]=Uw;if((cs^z->pv)>1)shift(z,cs&~1^z->pv),z->pv=cs&~1;if(cs&1){cpy(w[0],c[0],32);F(e,DT-32)vx(w[e],c[32+e]);fft2(w[0]);}else{cpy(w[0],c[0],16);cpy(w[16],c[0],16);F(e,16)vx(w[16+e],c[16+e]);fft(w[0]);}if(MX){cpy(mb[0],mk[0],8);if(cs&1)F(e,DM-8)vx(mb[e],mk[8+e]);for(int i=2;i>=0;i--)F(j,4>>i)kx(mb[2*j<<i],mb[2*j+1<<i],2*j+(cs%2*8>>i));}}
static NI u32*ex(Z*z,int p){u32*a=mb[8],*s=mb[p/4%8];if(!(p&3)){UR F(b,16)a[b]=s[b]&65535,a[16+b]=s[b]>>16;kx(a,a+16,p/2&31);}if(!(p&1)){s=a+(p&2)*8;UR F(b,16)a[32+b]=s[b]&255,a[48+b]=s[b]>>8;kx(a+32,a+48,p&63);}return mb[10+(p&1)];} // block 1 of leaf p, p ascending
static NI void col(Z*z,const u32*w,const u32*x,u8*d){u16 o[NR];F(r,NR)o[r]=get(r>31?x:w,r&31);u8*s=z->sp;u32 i=z->inc;sink(z,d);put(z,o,2*NR);z->sp=s;z->inc=i;}
static inline void leaf(Z*z,u32*w,u32*x,int p,u32*o){if(MX)cmp(z->key,w,o,64,0),cmp(o,x,o,64|10<<8,p);else cmp(z->key,w,o,64|10<<8,p);}
#define node(b,o,v,p) cmp(z->key+8,b,o,64|10<<8,(v)<<24|(p))
static NI int hit(const u16*J,int n,int v,int p){int r=0;
#pragma nounroll
 F(i,n)r|=J[i]>>v==p;return r;}
// climb from leaf p on top of the stack; tops pair up into the root call
static int climb(Z*z,int sp,int p,int nt){u32(*s)[8]=st_;for(int v=0;;p>>=1,v++){if(v==HT){if(p&1)cmp(z->hk,s[0],z->hk,p==nt-1?64|10<<8:64,0),sp=0;return sp;}if(!(p&1))return sp;sp--;node(s[sp-1],s[sp-1],v+1,p>>1);}}
#define CL (z->m+SO)
#define W (CL+128)
#define f (W+25)
#define f2 (z->m+400)
static NI void sc(L*o,const L*x,u64 m){for(;m;m&=m-1)ad(o+((u32)m?__builtin_ctz(m):32+__builtin_ctz(m>>32)),x);}
static CO void degree(Z*z){static const u8 C9[9]={1,2,3,4,8,12,5,10,15};L*p=Ul,*u=p+(9+RM/4)*DQ,*q=u+16,*o=q+10,x;u32 y[16];coin(z,q,2*RM+2,0);toc2(c[0],CE/2);F(i,D1)F(e,8)((u16*)(o+i))[e]=MX?get(mk[i/4],i%4*8+e):get(c[i],NC+e);
 F(s,NZ){clr(p,16*(9+RM/4)*DQ);F(r,NC/NZ)F(j,RS){x=Z0;F(t,RM+1){if(j<=RM)ad(&x,q+2*t);if(j<5)mul(q+2*t,q+2*t,j<4?q+2*t+1:f+t);else if(!r&&j<7)mul(f+t,j<6?q+2*t+1:f+t,j<6?q+2*t+1:f+t);}if(!r&&!j&&RM>3)F(t,RM+1)mul(f+t,q+2*t+1,q+2*t+1),mul(f+t,f+t,f+t);if(j>RM)continue;x=ck(FC,&x);if(j>3)p[9*DQ+r]=x;else F(m,9)if(C9[m]>>j&1)ad(p+m*DQ+r,&x);}
  F(A,(D0+3)/4)F(m,9+RM/4*4){if(m>8&&4*A+m-9>=D0)break;clr(u,256);clr(y,64);F(b,4)if((m<9?C9[m]>>b&1:b==m-9)&&4*A+b<D0)x16(y,c[4*A+b]);F(b,16)gath(u+b,p+(m<9?m:9)*DQ,y[b]>>16*s,DQ);x=fs(u);sc(o,&x,(m<9?kp(kp(1ull<<4*A,m%3,0),m/3,1):nm(4*A+m-9,4))&(1ull<<D1)-1);}}
 F(i,D1)o[i]=ck(C2W,o+i);put(z,o,16*D1);ab(z,o,16*D1);}
static void lam(L*la,L*g){F(i,4)la[i]=g[i];F(i,5)F(j,4<<i){mul(la+j+(4<<i),la+j,g+4+i);ad(la+j,la+j+(4<<i));}}
static CO void mc1(const L*g,L*o){L s=sm(g,g+1);ad(&s,g+2);ad(&s,g+3);L y=Z0;F(j,4){L x=y;if(j<3)x=sm(g+j,g+(j+3)%4),muk(&x,&x,TE+1),ad(&y,&x);ad(&x,&s);o[j]=sm(&x,g+j);}}
static L lv(Z*z,int u){L x,*t=(L*)xs;mul(&x,t+(u&15),t+16+(u>>4&7));return cv(CL,&x);}
static void lag(Z*z){L r,r2,r3,o=em(OMG),*pw=W+11;coin(z,&r,1,3);mul(&r2,&r,&r);mul(&r3,&r2,&r);mul(pw,&r2,&r2);ad(pw,&r);mul(pw+1,pw,&r);mul(pw+2,pw,&r2);ad(&r2,&r);f[0]=sm(&r3,&ONE);f[1]=sm(&r3,&r2);mul(&o,&o,&r2);ad(&o,&r);f[2]=sm(&r3,&o);f[3]=sm(f+2,&r2);}
static CO void zero(Z*z,L*A4,L*E4,L*chi){enum{AS=122,ST=0,TP=4,NQ=119};L*A=z->m,*B=A+AS,*C=B+AS,*E=C+AS,*T=A+SO,*tu=f+9,*m=tu+8,*pw=W+11;coin(z,tu,7,3);E[0]=ONE;F(v,7+ST)for(int j=(v<3?1<<v:TP<<(v-2-ST))-1;j>=0;j--){L p=E[j];mul(E+2*j+1,&p,tu+6+ST-v);E[2*j]=sm(E+2*j+1,&p);}
 clr(T,768);F(p,NQ){u32 x=xs[p],y=ainv(pi[p]),v[3]={x,fr4(y,7),fr4(y,1)},k[3];F(q,3){u32 a=v[q],b=a^a>>8,w=m4(b>>16&255,OMG),u=(a>>8^a>>24)&255;k[q]=((b^b>>16)&255)|(u^w)<<8|((u^w^b>>16)&255)<<16;} // k3,k2,k1
  u32 o[2];F(q,2)o[q]=m4(k[q+1],(k[0]&255)*0x10101)^m4(k[q+1]<<8,(k[0]>>8&255)*0x10100)^m4(k[q+1]<<16,k[0]&0xff0000);F(q,3)macc(T+16*q,E+p,(o[0]>>(16-8*q)&255)|(o[1]>>(16-8*q)&255)<<8,16);}
 F(q,3){m[q]=fin(T+16*q,16);ad(m+q,pw+q);}msg(z,m,3);lag(z);
 F(q,4)F(i,8){L*t=T+32*q+i,x=em(FR[7][i]|FR[1][i]<<8),y=em(FR[7][i]);muk(t,f+q,TE+i);muk(t+8,f+q,&x);muk(t+16,f+q,&y);muk(t+24,f+q,TE+8+i);}
 clr(A,48*AS);F(p,NQ){u32 x=xs[p],y=ainv(pi[p]);F(q,4){gath(A+p,T+32*q,x,8);gath(B+p,T+32*q+8,y,8);gath(C+p,T+32*q+16,(x&255)|y<<8,16);x>>=8;y>>=8;}}
 F(i,5){int q=(NQ+(2<<i)-1)>>(i+1);m[0]=pw[3+2*i];m[1]=pw[4+2*i];L s=Z0;F(j,16*TP>>i)E[j]=sm(E+2*j,E+2*j+1);F(j,q){L x,y=sm(C+2*j,C+2*j+1);mad(&y,A+2*j,B+2*j);mad(&y,A+2*j+1,B+2*j+1);mad(m,E+j,&y);ad(A+2*j+1,A+2*j);ad(B+2*j+1,B+2*j);ad(C+2*j+1,C+2*j);mul(&x,A+2*j+1,B+2*j+1);mad(&s,E+j,&x);}
  ad(m,&s);ad(m+1,&s);msg(z,m,2);L*cc=f+4+i;coin(z,cc,1,1);pw[3+2*i]=sm(tu+i,cc);mul(&s,cc,cc);pw[4+2*i]=sm(tu+i,&s);F(y,3){L*a=A+AS*y;F(j,q){mul(&s,cc,a+2*j+1);a[j]=sm(&s,a+2*j);}a[q]=Z0;}}
 m[0]=Z0;for(int q=6;q>=0;q--){ad(m,W+4+q);F(j,q?1<<(q-1):1)mul(m,m,m);}F(q,4)mad(m,W+q,B+q),A4[q]=A[q],E4[q]=E[q];ad(m,W+24);msg(z,m,1);coin(z,chi,1,0);F(j,13)mul(pw+j,pw+j,chi);}
#define SR(i) (((i)+4*((i)&3))&15)
static void rkw(L*B,const L*S,int r){F(i,16){ad(B+i,S+16*r+i);if(r>1)ad(B+i,S+192+16*r+i);else if(i<1+3*r)ad(B+i,S+472-4*r+i);}if(r)F(j,4)ad(B+12+(j+(r&1)&3),S+412+4*r+j);} // direct weight on rk_r
// adjoint of the input forms: S[u] weight on x_u in, on v_u out; S[496..511] on q_0..15, S[512] on 1; W[24] = claim coin
static CO void back(Z*z){L*S=z->m,*B=CL,*k=B+16,*g=k+24,*E=S+496,*t=g+16,x;*t=Z0;S[512]=S[472];for(int u=16;u<472;u++)if(u<416||u>467)ad(t,S+u);clr(B,256);for(int r=13;;r-=2){rkw(B,S,r);if(r<2)break;for(int i=15;i>3;i--)ad(B+i-4,B+i);F(i,4)k[2*r-6+i]=B[i],ad(t,B+i);}memcpy(S+480,B,256);
 clr(E,256);for(int r=2;r<15;r+=2){rkw(E,S,r-2);F(i,4)S[408+4*r+i]=E[i],ad(t,E+i);mad(S+512,E,TE+r/2-1);F(i,12)ad(E+i,E+i+4);}F(i,24)S[420+i/4*8+i%4]=k[i];
 for(int r=2;r<15;r++)F(b,2){int n=b&&r<3?1:4;F(q,n)mc1(S+(b?r<3?468:176+16*r:16*r-16)+4*q,g+4*q);F(i,4*n){int j=SR(i);if(!b||r>3)S[16*r-32+192*b+j]=g[i];else if(j<3*r-5)S[480-4*r+j]=g[i];else ad(S+16*r-32+j,g+i);}}
 F(i,16){ad(t,E+i);mun(&x,W+24,i);ad(E+i,&x);S[208+SR(i)]=E[i];S[400+SR(i)]=x;}clr(S+473,112);x=em(99);mad(S+512,t,&x);}
static const L*gw(Z*z,int u,L*x){return u<512?z->m+u:u<528?(mun(x,W+24,u-512),x):z->m+512;}
static CO void middle(Z*z){L*m=f2+24,*ce=z->ce,chi,*n7=(L*)xs+24,*tau=f2+10,(*nu)[8]=(void*)f,*cc=tau+8,*S=z->m,*la=S+256,*T=CL,x;zero(z,m,ce,&chi),lam(la,f);memcpy(f2,f,144);clr(tau,128);
#ifdef FIXC
#define EP &chi
#else
#define EP m+s
#endif
 F(s,4){mul(ce+s,ce+s,&chi);mul(m+s,m+s,ce+s);ad(m+s,W+s);mul(&x,ce+s,TE+8);F(j,8){L a=em(DD[2*j+1]),b=em(DD[2*j]);muk(nu[s]+j,EP,&a);mak(nu[s]+j,&x,&b);}clr(T,256);for(int u=128*s;u<128*s+128&&u<476;u++)macc(T,la+(u&127),((u8*)pi)[u]|((u8*)xs)[u]<<8,16);
  for(int j=1;j<9;j++){clr(S,128);F(i,8)macc(S,T+i+(j&8),FR[j-j/8][i],8);L p=fin(S,8);mad(tau+j-j/8,j<8?nu[s]+j:ce+s,&p);}}
 F(s,4)n7[s]=ce[s];F(q,3){int b=1<<q;m[4]=W[4+q];for(int j=b;j<8;j+=2*b)rt(tau+j,b),ad(m+4,tau+j);if(q)msg(z,m+4,1);else msg(z,m,5);coin(z,cc,q<2?1:6,0);W[4+q]=cc[0];for(int j=3*b;j<8;j+=2*b)mad(tau+j-b,cc,tau+j);F(s,4){F(j,8)if(j&b)rt(nu[s]+j,b),mul(nu[s]+j,nu[s]+j,cc);rt(n7+s,b);mul(n7+s,n7+s,cc);}}
 clr(T,384);F(i,128)ad(T+(i&15),la+i),ad(T+16+i/16,la+i);F(i,9)rt(f2+i,7);lam(la,f2);F(s,4)W[s]=cc[1+s];W[24]=cc[5];{L*t=(L*)xs;clr(t,384);F(i,128)ad(t+(i&15),la+i),ad(t+16+i/16,la+i);}
 F(s,4){mul(ce+s,ce+s,W+s);for(int u=128*s;u<128*s+128&&u<473;u++){if(u%16==0)mul(T+24,ce+s,T+16+(u>>4&7)),mul(T+25,n7+s,(L*)xs+16+(u>>4&7));mul(S+u,T+24,T+u%16);mad(S+u,T+25,(L*)xs+u%16);}}back(z);
 F(s,4){clr(T,2048);F(j,8)tabs(T,nu[s][j],128>>j);for(int u=128*s;u<128*s+128&&u<480;u++)x=lv(z,u),ad(S+u,&x);}
 clr(T,1024);F(w,67){u32 t[8][2];const u32*p=w<62?pi+2*w:w<66?z->seed+2*w-124:ONE.w;t[0][0]=p[0];t[0][1]=p[1];F(j,7){u32 a=t[j][0]<<8,b=t[j][1]<<8|t[j][0]>>24;UR F(i,8){u32 k=-(t[j][1]>>24+i&1);a^=MU[i][0]&k;b^=MU[i][1]&k;}t[j+1][0]=a;t[j+1][1]=b;} // bytes of t X^j
  F(b,w<66?8:1){const L*g=gw(z,8*w+b,&x);u8*y=(u8*)t+b;F(a,2)macc(T+32*a,g,y[32*a]|y[32*a+8]<<8|y[32*a+16]<<16|y[32*a+24]<<24,32);}}
 tau=f;cc=tau+8;m=ce;clr(tau,128);F(j,8){x=fin(T+8*j,8);F(i,7)mak(tau+i+1,&x,DU+8*i+8+j);}cc[0]=ONE;
 F(q,3){int b=1<<q;m[0]=W[7+q];for(int j=b;j<8;j+=2*b)rt(tau+j,8*b),ad(m,tau+j);msg(z,m,1);coin(z,W+7+q,1,0);for(int j=3*b;j<8;j+=2*b)mad(tau+j-b,W+7+q,tau+j);F(j,b){cc[b+j]=cc[j];if(j)rt(cc+b+j,8*b);mul(cc+b+j,cc+b+j,W+7+q);}}
 F(i,128){T[i]=Z0;T[i].w[i/32]=1u<<i%32;F(j,7)ad(T+i,cc+j+1),i-63?muk(cc+j+1,cc+j+1,XB+j+1):mul(cc+j+1,cc+j+1,XB+j+9);}F(w,67){m[0]=Z0;F(b,w<66?8:1)x=cv(T,gw(z,8*w+b,&x)),mak(m,&x,DU+b);S[w]=m[0];}S[67]=Z0;
 m[0]=W[10];F(e,34){mad(S+2*e+1,S+2*e,&ZZ);ad(S+2*e,S+2*e+1);x=trc(S+2*e+1);ad(S+2*e+1,&x);x=ck(PK,e<31?pi+4*e:e<33?z->seed+4*e-124:ONE.w);mad(m,S+2*e+1,&x);}msg(z,m,1);coin(z,W+10,1,0);F(e,31)mad(S+2*e,S+2*e+1,W+10),S[e]=S[2*e];}
static CO void cols(Z*z,const In*I,const u32*sd,u32*sl){L*A=Ul+192,*u=Ul,d[Q];u16(*o)[4]=(void*)(u+16),*a=(u16*)d;memcpy(z->m+31,W,384);clr(z->m+55,32);clr(A,512*Q);u32(*R)[16]=(void*)u;clr(R,64*KW);F(r,ROWS){L*e=u+128;e[3]=Z0;F(i,Q)mul(e+i,z->m+Q*r+i,KI+i);itp(R,e,r);}rdc(z,R,NR1,NRH,32);if(Q>2)for(int i=K-1;i>5;i--)for(u32 m=nm(i/E1*E1,i%E1)^1<<i;m;m&=m-1)x16(R[__builtin_ctz(m)],R[i]);toc2(R[0],2*K);F(r,ROWS)F(i,K)((u16*)(A+i/8*32+r))[i%8]=get(R[i],r);
 clr(z->ce,64);table(z,I,sd,0,0);clr(pi,976);toc2(c[0],2*D0);clr(o,512);F(i,D0){if(i<DL){F(b,Q){clr(u,256);F(t,16)gath(u+t,A+32*b,c[i][t],ROWS+1&~1);d[b]=fs(u);}F(t,E1)for(u64 m=nm(i,t);m;m&=m-1){u16*p=o[(u32)m?__builtin_ctz(m):32+__builtin_ctz(m>>32)];F(j,4)p[j]^=a[E1*j+t];}}F(j,4)o[i][j]^=get(c[i],ROWS+j);}
 F(i,(WL+1)/2)u[16+i]=ck(C2W,u+16+i);put(z,o,VB);bg(z,"cmp\0",0,h,32);up_(z,o,VB);fz(z->seed,0);z->seed[0]^=z->bad;sink(z,sl);put(z,h,32);put(z,z->seed,32);}
// ---- cells. Secret: T, M, O (seed, request). Public: S, G, K (request, pk). Slot or buffer may be 0.
#define CELL void NI
static void lane(Z*z,const In*I,const u32*sd){clr(z,OB);pi=c[DL];xs=Uw[0];table(z,I,sd,0,1);keys(z,I);}static void pub(Z*z,const In*I,const u32*pk){clr(z,OB);memcpy(z->pk,pk,32);ids(z,I);keys(z,I);}
CELL cT(const In*I,const u32*sd,u32*sl,Z*z){lane(z,I,sd);int sp=0;F(cs,I->n/32){cos_(z,cs);F(e,32){int p=32*cs+e;leaf(z,Uw[e],MX?ex(z,p):0,p,st_[sp++]);if(e&1)sp=climb(z,sp,p,I->n>>HT);}}sink(z,sl);put(z,z->pk,32);put(z,z->hk,32);} // slot (pk, root)
u32 NI cM(const In*I,const u32*sd,const u32*rt_,u32*sl,u8*bf,Z*z){clr(z,sizeof*z);pi=(u32*)(z->m+AL-61);xs=pi+124;table(z,I,sd,W,1);sink(z,bf);put(z,rt_,32);r0(z,I,rt_);degree(z);middle(z);cols(z,I,sd,sl);return z->bad;} // returns ~0 if a short search ran out; slot (st, cmp(st, W)); buffer MB bytes, W whole
// stage = whole columns in draw order, then Sib in signature order
static NI int offs(const In*I,const u16*J,u16*o){int n=2*NR*LL_;F(v,HT+1){o[v]=n;F(i,LL_)if(!hit(J,i,v,J[i]>>v))n+=v<HT?32*!hit(J,LL_,v,J[i]>>v^1):-32;}return n+32*(I->n>>HT);}
static void sbl(Z*z,u8*bf,int v,u32*x){u16*o=(u16*)z->ce;sink(z,bf?bf+o[v]:0);o[v]+=32;if(o[v]<=SB)put(z,x,32);}
CELL cO(const In*I,const u32*sd,const u16*J,u8*bf,Z*z){lane(z,I,sd);offs(I,J,(u16*)z->ce);u32(*s)[8]=st_;int sp=0;F(cs,I->n/32){cos_(z,cs);u32 hm=0;F(j,LL_)if(J[j]>>5==cs)hm|=1u<<(J[j]&31);
  F(e,32){int p=32*cs+e;u32*x=MX?ex(z,p):0;if(hm>>e&1)F(j,LL_)if(J[j]==p)col(z,Uw[e],x,bf?bf+2*NR*j:0);leaf(z,Uw[e],x,p,s[sp++]);for(int v=0;;p>>=1,v++){if(v==HT){if(!hit(J,LL_,v,p))sbl(z,bf,v,s[0]);sp=0;break;}if(!(p&1))break;sp--;int a,b;if(v<5){u32 t=hm>>((p^1)<<v&31),k=(1<<(1<<v))-1;b=!!(t&k);a=!!(t>>(1<<v)&k);}else a=hit(J,LL_,v,p),b=hit(J,LL_,v,p^1);if(a!=b)sbl(z,bf,v,s[sp-a]);node(s[sp-1],s[sp-1],v+1,p>>1);}}}}
static void pln(Z*z,const u8*s,int p,u32*o){u32*w=c[0];clr(w,128);F(r,NR){u32 y=s[2*r]|s[2*r+1]<<8,*t=w+r/32*16;UR F(q,16)t[q]|=(y>>q&1)<<r%32;}leaf(z,w,w+16,p,o);}
static void walk(Z*z,const u16*J,const u8*bf,int v,int p,u32*o){u16*of=(u16*)z->ce;if(!hit(J,LL_,v,p)){memcpy(o,bf+of[v],32);of[v]+=32;}else if(v){u32*b=Uw[v];walk(z,J,bf,v-1,2*p,b);walk(z,J,bf,v-1,2*p+1,b+8);node(b,o,v,p);}else F(j,LL_)if(J[j]==p)pln(z,bf+2*NR*j,p,o);}
u32 NI cK(const In*I,const u32*pr,const u16*J,const u8*bf,Z*z){pub(z,I,pr);int n=offs(I,J,(u16*)z->ce);if(n>SB)return ~0u;u32 x=0;for(;n<SB;n++)x|=bf[n];n=I->n>>HT;F(p,n){walk(z,J,bf,HT,p,st_[p&1]);if(p&1)cmp(z->hk,st_[0],z->hk,p==n-1?64|10<<8:64,0);}F(i,8)x|=z->hk[i]^pr[8+i];return -((x|-x)>>31);} // 0 if the stage is true
static u32 ne(const u32*a,const u32*b,int n){u32 x=0;F(i,n)x|=a[i]^b[i];return -((x|-x)>>31);}
CELL cS(const In*I,const u32*pr,const u8*bf,u32*sl,Z*z){static const u16 T[]={16*D1+2,50,33,33,33,33,33,16,80,16,16,16,16,16,16};pub(z,I,pr);u32 x=0,k=0,b=ne(pr+8,(u32*)bf,8);r0(z,I,pr+8);bf+=32;F(i,16){fz(h,z->he+4*x);b|=h[6]&(1<<k*k-k/2)-1;if(i>14)break;k=T[i]&3;ab(z,bf,T[i]-k);bf+=T[i];x=0;memcpy(&x,bf-k,k);}bg(z,"cmp\0",0,h,32);up_(z,bf,VB);fz(sl+8,0);sl[8]^=b;memcpy(sl,h,32);} // pr = (pk, root)
u32 NI cG(const In*I,const u32*s,const u8*bf,u32*sl,u32 x,u32 x1,Z*z){u32 t[16];u16*J=(u16*)(sl+1),*y=(u16*)z->m;clr(sl,4+(LL_+1)/2*4);bg(z,"round",0,s,32);up_(z,bf+MB-VB,VB);int hh=32-__builtin_clz(I->n-1);for(;x<x1;x++){if(GB>2){fz(t,(16<<26)+4*x);if(t[6]&(1<<I->g)-1)continue;}fz64(t,(16<<26)+4*x);if(t[6]&(1<<I->g)-1)continue;int n=(I->n>>HT)-LL_,i=0; // least good nonce in [x, x1); slot (nonce, J); 0 if found
  for(;i<LL_;i++){int w=i/(64/HB),p=((u64*)t)[w+2*(w>1)]>>HB*(i%(64/HB))&(1<<HB)-1,j=i;p=(p^p>>hh)&(1<<hh)-1;J[i]=p;for(;j&&y[j-1]>p;j--)y[j]=y[j-1];y[j]=p;if(p>=I->n||j&&y[j-1]==p)break;}if(i<LL_)continue;n+=HT;F(i,LL_-1){int v=31-__builtin_clz(y[i]^y[i+1]);n+=v<HT?v:HT;}if(4*n<=I->cap){*sl=x;return 0;}}return ~0u;}
