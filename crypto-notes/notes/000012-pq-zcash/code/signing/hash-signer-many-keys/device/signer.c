// signer.c: Cortex-M4 image of format.txt, two passes; built by signer_run.py. -DNP NS LEN KK AA HH NL FORM(0, 3, 4 plain, 1 R13, 2 A18) LS B1 B4. in: mode,0,K1,K2,P,root,m (32 B cells). Counters leave LAST (the caller moves them). Test keys only.
typedef unsigned u32;typedef unsigned char u8;typedef unsigned long long u64;
#define NI __attribute__((noinline)) static
#define IN ((u32*)0x50030000)
#define OUT ((u8*)0x50000000)
#define MARK(x) (*(volatile u32*)0x40000000=x)
#define CNT(x) (*(volatile u32*)0x40000004=x)
#define KR 12
#include "keccak_asm.h"
#define PW ((NP+7)/8*2)
#define SW ((NS+7)/8*2)
#define MK(n) ((n)%8?(1u<<(n)%8*4)-1:~0u)
#define SR (FORM==1||FORM==2)
#define XO (FORM%4?10:0)
#define AO (FORM>3?8:FORM?0:6)
#define TO (FORM>3?24:AO+8)
#define HI(ty,l,k) ((ty)<<12|(l)<<LS-32|(k))
static inline void cp(u32*o,const u32*p,int n){while(n--)*o++=*p++;}
NI void zr(u32*o,int n){while(n--){*o++=0;__asm__ volatile("");}}
NI void cb(u8*o,const u8*p,int n){while(n--){*o++=*p++;__asm__ volatile("");}}
NI u32 neq(const u32*a,const u32*b,int n){u32 d=0;while(n--)d|=*a++^*b++;return d;}
static inline void cut(u32*x,int w,u32 m){x[w-2]&=m;x[w-1]&=m;}
typedef struct{u32 s[50],n,b;
#if NP%8
u32 q[42];
#endif
}St;
static u32 k1[8],cF[50],cH[50],sq[50],sn,ly,pass,mode,bad,nd[2*PW],au[PW*8],stk[PW*8],pr[2*PW],dg[32],nout;static St s0,s1;static u64 tr;static u8 g[LEN],*op,ct[48];
static inline void sw(u32*s,u32 hi,u32 lo){is(s+32,(u32[]){lo,hi|0x9f000000},1);}
NI void settr(u64 t){tr=t;is(cF+TO,(u32[]){t,t>>32},1);cp(cH+TO,cF+TO,2);if(FORM<4)cp(cF+AO+24,cF+TO,2),cp(cH+AO+24,cF+TO,2);}
NI void tb(St*s,u32 hi){cp(s->s,cF+AO,8);cp(s->s+8,cF+TO,2);zr(s->s+12,38);is(s->s+10,(u32[]){0,hi},1);s->n=12;s->b=1;
#if NP%8
 zr(s->q,42);s->n=48;
#endif
}
#if NP%8
NI void ta(St*s,const u32*v,u32 r){u32 b[6];ul(b,v,3);unsigned short*o=(unsigned short*)s->q+s->n/2,*p=(unsigned short*)b;for(int i=0;i<NP/2;i++)o[i]=p[i];if((s->n+=NP)>=136){il(s->s,s->q,17);kfa(s->s);s->b++;s->n-=136;cp(s->q,s->q+34,6);zr(s->q+6,36);}}
#else
NI void ta(St*s,const u32*v,u32 r){for(int n=PW;n;n-=2,v+=2){if(s->n>=r)kfa(s->s),s->n=0,s->b++;s->s[s->n]^=*v;s->s[s->n+1]^=v[1];s->n+=2;}}
#endif
NI void tz(St*s,u32*o,u32 nb,u32 ty){u32 x[8];
#if NP%8
 il(s->s,s->q,17);
#endif
 for(;s->b<nb;s->b++)kfa(s->s);il(s->s+32,(u32[]){0,ty<<12|0x9f000000},1);kfo(x,s->s,4);cut(x,PW,MK(NP));cp(o,x,PW);}
#define GG (32/SW)
static u32 sh,si;
NI void sec(u32*o){if(sn>=GG){cp(sq,k1,8);cp(sq+8,cF+TO,2);zr(sq+10,40);sw(sq,sh,si/GG);kfa(sq);sn=si%GG;}cp(o,sq+SW*sn++,SW);si++;cut(o,SW,MK(NS));}
static void sqb(u32 hi,u32 lo){sh=hi;si=lo;sn=GG;}
// signer's steps a..b-1
NI void chain(u32*x,u32 lf,u32 j,u32 a,u32 b){if(a==b)return;sw(cF,HI(0,ly,lf),FORM==1?j<<2:j/10<<6|j%10<<2);u32 e=cF[32],o=cF[33];for(;a<b;a++){u32 p=FORM==1?2-a:a;cp(cF+XO,x,SW);cF[32]=e|p&1;cF[33]=o|p>>1;kfo(x,cF,4);cut(x,SW,MK(NS));}}
NI void hh(u32*o,const u32*m,u32 hi,u32 lo){u32 t[8];sw(cH,hi,lo);cp(cH+XO,m,PW);cp(cH+XO+16,m+PW,PW);kfo(t,cH,4);cut(t,PW,MK(NP));cp(o,t,PW);}
NI void init(void){is(k1,IN+2,4);zr(cF,50);is(cF+AO,IN+18,4);if(FORM<4)cp(cF+AO+16,cF+AO,8);cp(cH,cF,50);}
static u32 bf[136],bn,tg[MAXB/544+1][4],tk,ts[50];
NI void flush(void){const u32*b=bf;for(int i=0;i<4;i++){for(int j=0;j<34;j++)ts[j]^=*b++;kfa(ts);}if(!pass)cp(tg[tk],ts,4);else if(!(bad|=neq(tg[tk],ts,4)))cp((u32*)op,bf,136),op+=544;tk++;bn=0;}
NI void raw(const u8*b,int n){nout+=n;if(mode){while(n--)if(((u8*)bf)[bn]=*b++,++bn==544)flush();return;}while(n--)*op++=*b++;}
NI void emit(const u32*v,int n){u32 b[8];ul(b,v,(n+7)/8);raw((u8*)b,n);}
NI void tre(u32 fo,u32 h,u32 lf,u32 kp,u32 ti){u32 x[8],*v=nd+PW;if(fo)sqb(HI(6,0,kp),ti<<AA);for(u32 i=0;;i++){
  if(fo){sec(x);if(i==lf)emit(x,NS);sw(cF,HI(3,0,kp),ti<<AA|i);cp(cF+XO,x,SW);kfo(x,cF,4);cut(x,PW,MK(NP));cp(v,x,PW);}
  else{sqb(HI(5,ly,i),0);tb(&s0,HI(1,ly,i));if(FORM==1)s0.n=32;for(u32 j=0;j<LEN;j++){u32 e=0;sec(x);if(i==lf){chain(x,i,j,0,e=g[j]);emit(x,e<3?NS:NP);}chain(x,i,j,e,3);cut(x,PW,MK(NP));ta(&s0,x,FORM==1?32:34);}tz(&s0,v,B1,1);}
  for(u32 z=0;;z++){if(z==h){cp(pr,v,PW);goto e;}if((i>>z^lf>>z)==1)cp(au+PW*z,v,PW);if(~i>>z&1){cp(stk+PW*z,v,PW);break;}cp(nd,stk+PW*z,PW);if(SR&&!fo&&z==h-1){cp(pr,nd,2*PW);goto e;}if(fo)hh(v,nd,HI(3,0,kp),z+1<<24|(ti<<AA|i)>>z+1);else hh(v,nd,HI(2,ly,0),z+1<<24|i>>z+1);}}
 e:if(lf>>h==0)for(u32 z=0;z<h;z++)emit(au+PW*z,NP);}
static inline u32 pc(u32 x){x-=x>>1&0x55555555;x=(x&0x33333333)+(x>>2&0x33333333);return(x+(x>>4)&0xf0f0f0f)*0x1010101>>24;}
#define DG(j) ((y[j/32*2]>>j%32&1)+2*(y[j/32*2+1]>>j%32&1))
NI u32 win(const u32*y){for(u32 i=0,s=8;i<64;s+=DG(i),i++)if(s-9*i/8>16)return 0;return 1;}
NI void dig(u32 l,u32 hi,u32 lo){u32 y[8],x=0,j;
#if SR
 u32 c=0;cp(cH+XO,pr,PW);cp(cH+XO+16,pr+PW,PW);for(;;c++){if(c>>24){bad=1;break;}sw(cH,hi,lo|c);kfo(y,cH,4);x=pc(y[0])+pc(y[2])+2*(pc(y[1])+pc(y[3]));if(FORM==1?x==72&&win(y):!((y[4]|y[5])&192)&&x+pc(y[4]&63)+2*pc(y[5]&63)==105)break;}cb(ct+3*l,(u8*)&c,3);
 for(j=0;j<LEN;j++)g[j]=FORM==1?3-DG(j):DG(j);
#else
 if(FORM>3)sw(cF,hi,lo),cp(cF,pr,PW),kfo(y,cF,4);else cp(y,pr,PW);for(j=0;j<LEN-4;j++)x+=3-(g[j]=DG(j));for(j=0;j<4;j++)g[LEN-4+j]=x>>2*j&3;
#endif
}
NI void top(void){if(SR)hh(pr,pr,HI(2,NL-1,0),HH<<24);}
NI void one(u32 ty){zr(sq,50);is(sq,dg,16);sw(sq,ty<<12,0);kfa(sq);ul(dg,sq,8);}
NI void sign(void){u32 i,lf,R[8];u8*d=(u8*)dg,*in=(u8*)IN;init();zr(dg,32);cb(d,in+40,32);cb(d+32,in+104,NP);cb(d+32+NP,in+136,32);one(8);cp(R,dg,8);raw(d,32);
 zr(dg,32);cb(d+(FORM>1?64:FORM?48:0),(u8*)R,32);cb(d+(FORM?0:32),in+72,32+NP);cb(d+(FORM>1?96:80),in+136,32);one(7);
 lf=dg[8]&(1<<HH)-1;settr((*(u64*)(dg+8)>>HH|(u64)dg[10]<<64-HH)&(1ull<<HH*(NL-1))-1);MARK(1);tb(&s1,HI(4,0,lf));
 for(i=0;i<KK;i++){tre(1,AA,(d[AA*i/8]|d[AA*i/8+1]<<8)>>AA*i%8&(1<<AA)-1,lf,i);ta(&s1,pr,34);}tz(&s1,pr,B4,4);zr(pr+PW,PW);MARK(2);
 for(ly=0;ly<NL;ly++){if(ly){if(FORM<4)dig(ly,HI(2,ly-1,0),HH<<24);lf=tr&(1<<HH)-1;settr(tr>>HH);}if(!ly||FORM>3)dig(ly,HI(9,ly,lf),0);tre(0,HH,lf,0,0);}top();if(SR)raw(ct,48);ul(R,pr,PW/2);bad|=neq(R,IN+26,PW);MARK(3);}
void _start(void){mode=*IN;op=OUT;MARK(0);if(!mode){init();ly=NL-1;settr(0);tre(0,HH,1<<HH,0,0);top();emit(pr,NP);}
 else for(;pass<2;pass++){zr(ts,50);cp(ts,IN+10,8);tk=nout=0;sign();while(bn)nout--,raw((u8*)"",1);}
 CNT(bad);CNT(nout);MARK(99);}
