/* Portable C kernels for a Cortex-M4 cycle estimate. */
typedef unsigned u32; typedef unsigned long long u64; typedef unsigned char u8;
#define ROR(x,n) ((x)>>(n)|(x)<<(32-(n)))
#define G(a,b,c,d,x,y) a+=b+x;d=ROR(d^a,16);c+=d;b=ROR(b^c,12);a+=b+y;d=ROR(d^a,8);c+=d;b=ROR(b^c,7);
#define R(a,b,c,d,e,f,g,h,i,j,k,l,M,n,o,p) G(v0,v4,v8,v12,m[a],m[b])G(v1,v5,v9,v13,m[c],m[d])G(v2,v6,v10,v14,m[e],m[f])G(v3,v7,v11,v15,m[g],m[h])G(v0,v5,v10,v15,m[i],m[j])G(v1,v6,v11,v12,m[k],m[l])G(v2,v7,v8,v13,m[M],m[n])G(v3,v4,v9,v14,m[o],m[p])
#define INIT u32 v0=k[0],v1=k[1],v2=k[2],v3=k[3],v4=k[4],v5=k[5],v6=k[6],v7=k[7],v8=0x6A09E667,v9=0xBB67AE85,v10=0x3C6EF372,v11=0xA54FF53A
__attribute__((noinline)) void b3(u32*o,const u32*k,const u32*m,const u32*t){INIT,v12=t[0],v13=t[1],v14=64,v15=27;
R(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)R(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)R(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1)R(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)
R(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4)R(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7)R(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
o[0]=v0^v8;o[1]=v1^v9;o[2]=v2^v10;o[3]=v3^v11;o[4]=v4^v12;o[5]=v5^v13;o[6]=v6^v14;o[7]=v7^v15;
o[8]=v8^k[0];o[9]=v9^k[1];o[10]=v10^k[2];o[11]=v11^k[3];o[12]=v12^k[4];o[13]=v13^k[5];o[14]=v14^k[6];o[15]=v15^k[7];}
/* 128-bit output only (labels) */
__attribute__((noinline)) void b3l(u32*o,const u32*k,const u32*m,const u32*t){INIT,v12=t[0],v13=t[1],v14=64,v15=27;
R(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)R(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)R(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1)R(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)
R(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4)R(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7)R(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
o[0]=v0^v8;o[1]=v1^v9;o[2]=v2^v10;o[3]=v3^v11;}
/* the fixed block */
static inline void setc(u32*c){volatile u32*v=c;v[0]=0xf3bcc908;v[1]=0x6a09e667;v[2]=0x84caa73b;v[3]=0xbb67ae85;v[4]=0xfe94f82b;v[5]=0x3c6ef372;v[6]=0x5f1d36f1;v[7]=0xa54ff53a;v[8]=0xade682d1;v[9]=0x510e527f;v[10]=0x2b3e6c1f;v[11]=0x9b05688c;v[12]=0xfb41bd6b;v[13]=0x1f83d9ab;v[14]=0x137e2179;v[15]=0x5be0cd19;}
typedef struct{u32 k[8],c,at,cb[16],buf[21];}prf;
/* next 17 bytes into k[0..4]; hi = index low 24 bits << 8 */
static inline void nextx(prf*p,u32*k,u32 hi){if(p->at>63){u32 t[2]={p->c++,10u<<22};for(int i=0;i<4;i++)p->buf[i]=p->buf[16+i];b3(p->buf+4,p->k,p->cb,t);p->at-=64;}
 const u8*s=(u8*)p->buf+p->at;for(int j=0;j<4;j++)__builtin_memcpy(k+j,s+4*j,4);k[4]=s[16]|hi;p->at+=17;}
static inline __attribute__((always_inline)) u64 mc(u64 a,const u32 c){u64 r=c&1?a:0;u32 h=0;
#pragma unroll
for(int n=1;n<8;n++)if(c>>n&1){r^=a<<n;h^=a>>(64-n);}return r^(h^h<<1^h<<3^h<<4);}
/* all blocks of a layer, word by word. s(z)/s(2) is the polynomial 1, 6, 28, 120 at z = 2, 4, 8, 16: no division */
__attribute__((noinline)) void enc2(u64(*E)[8],const u64*l){for(int w=0;w<8;w++){u64 d=l[w]^l[8+w],e=mc(d,2),f=mc(d,4),b=l[w]^mc(d,16);
 E[0][w]=b;b^=d;E[1][w]=b;b^=e;E[3][w]=b;b^=d;E[2][w]=b;b^=f;E[6][w]=b;b^=d;E[7][w]=b;b^=e;E[5][w]=b;b^=d;E[4][w]=b;}}
#define P(t) b=A^mc(C,16+2*t);E[2*t][w]=b;E[2*t+1][w]=b^C;
__attribute__((noinline)) void enc4(u64(*E)[8],const u64*l){for(int w=0;w<8;w++){u64 C=l[w]^l[8+w],c3=l[24+w]^l[16+w]^C,c2=l[16+w]^l[w]^mc(C^c3,2),A=l[w]^mc(c2,120),b,p=mc(c2,6),q=mc(c3,6);C^=mc(c3,120);
 P(0)A^=c2;C^=c3;P(1)A^=p;C^=q;P(3)A^=c2;C^=c3;P(2)A^=mc(c2,28);C^=mc(c3,28);P(6)A^=c2;C^=c3;P(7)A^=p;C^=q;P(5)A^=c2;C^=c3;P(4)}}
/* One ladder instance: out = label. a = {seg,n,at,pid lo,pid hi,T,b_1..b_T}; at < 2^24 here */
void ladder(u32*out,const u32*tk,const u32*a){prf p;u32 k[8],t[2]={a[2],12u<<22|3u<<12},T=a[5];const u32*b=a+5;u64 l[32],B[8],E[16][8];
 setc(p.cb);b3((u32*)B,tk,p.cb,t);for(int i=0;i<8;i++)p.k[i]=((u32*)B)[i];p.c=0;p.at=80;k[5]=0;k[6]=a[3];k[7]=a[4];u32 hi=a[2]<<8;
 for(u32 j=T;j;j--){u32 W=j>1?4*b[j-1]:4,c=j<T?b[j]:0,tw=8u<<22|a[0]<<17|(a[1]+j)<<9;
#define N(i,Z) {nextx(&p,k,hi);t[0]=(i)<<31;t[1]=tw|(i)>>1;b3l((u32*)(l+2*(i)),k,(u32*)(Z),t);}
  if(c<2){if(c)for(int w=0;w<8;w++)((volatile u64*)B)[w]=l[w];else setc((u32*)B);for(u32 i=0;i<W;i++)N(i,B)}
  else{if(c==2)enc2(E,l);else enc4(E,l);for(u32 i=0;i<W;i++)N(i,E[i])}} /* c=2 needs W<=8 */
 k[0]=k[1]=k[2]=k[3]=0;k[4]=hi;t[0]=0;t[1]=8u<<22|a[0]<<17|a[1]<<9;b3l(out,k,(u32*)l,t);}
/* One full-width bottom layer in place. a = {seg,w,i,idx,pid lo,pid hi} */
void layer(u32*ram,const u32*key,const u32*a){prf p;u32 w=a[1],i=a[2],W=1u<<2*w,sh=2*(i%w),b[16],k[8],t[2]={i,12u<<22|4u<<12};setc(p.cb);b3(b,key,p.cb,t);for(int j=0;j<8;j++)p.k[j]=b[j];p.c=0;p.at=80;k[5]=0;k[6]=a[4];k[7]=a[5];
for(u32 g=0;g<W/4;g++){u32 base=0,q=i%w;for(u32 d=0;d+1<w;d++){q=q?q-1:w-1;base|=(g>>2*d&3)<<2*q;}
 for(u32 c=0;c<4;c++){u32*r=ram+4*(base|c<<sh);b[4*c]=r[0];b[4*c+1]=r[1];b[4*c+2]=r[2];b[4*c+3]=r[3];}
 for(u32 y=0;y<4;y++){nextx(&p,k,a[3]<<8);u32 v=g|y<<2*(w-1);t[0]=v<<31;t[1]=8u<<22|a[0]<<17|i<<9|v>>1;b3l(ram+4*(base|y<<sh),k,b,t);}}}
/* One skip ladder, for the cycle estimate only: its secrets come from a simpler stream than the reference signer's (counter in the tweak). a={seg,at,pid lo,pid mid,pid hi24,N}; sliding window in a 16-label buffer */
void skl(u32*out,const u32*tk,const u32*a){u32 cb[16],pk[16],buf[21],w[64],k[8],t[2]={a[1],12u<<22|3u<<12},u[2]={0,10u<<22},at=80,*q=w+48;setc(cb);setc(q);b3(pk,tk,cb,t);k[5]=a[1]>>24|a[4]<<8;k[6]=a[2];k[7]=a[3];t[0]=0;
for(u32 p=a[5];p;p--){if(at>63){for(int i=0;i<4;i++)buf[i]=buf[16+i];b3(buf+4,pk,cb,u);u[0]++;at-=64;}const u8*s=(u8*)buf+at;for(int j=0;j<4;j++)__builtin_memcpy(k+j,s+4*j,4);k[4]=s[16]|a[1]<<8;at+=17;
 if(q==w){for(int i=0;i<16;i++)((volatile u32*)w)[48+i]=w[i];q=w+48;}t[1]=8u<<22|a[0]<<17|p<<8;b3l(q-4,k,q,t);q-=4;}
k[0]=k[1]=k[2]=k[3]=0;k[4]=a[1]<<8;t[1]=8u<<22|a[0]<<17;b3l(out,k,q,t);}
