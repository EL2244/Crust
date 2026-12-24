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
#define S(a,b,c,d,e,f,g,h,w,k) {u32 t=h+(ROR(e,6)^ROR(e,11)^ROR(e,25))+(g^(e&(f^g)))+k+w;d+=t;h=t+(ROR(a,2)^ROR(a,13)^ROR(a,22))+((a&b)|(c&(a|b)));}
void sha(u32*o,const u32*s,const u32*m,const u32*K){u32 w[64];for(int i=0;i<16;i++)w[i]=__builtin_bswap32(m[i]);
for(int i=16;i<64;i++){u32 x=w[i-15],y=w[i-2];w[i]=w[i-16]+(ROR(x,7)^ROR(x,18)^x>>3)+w[i-7]+(ROR(y,17)^ROR(y,19)^y>>10);}
u32 a=s[0],b=s[1],c=s[2],d=s[3],e=s[4],f=s[5],g=s[6],h=s[7];
for(int i=0;i<64;i+=8){S(a,b,c,d,e,f,g,h,w[i],K[i])S(h,a,b,c,d,e,f,g,w[i+1],K[i+1])S(g,h,a,b,c,d,e,f,w[i+2],K[i+2])S(f,g,h,a,b,c,d,e,w[i+3],K[i+3])S(e,f,g,h,a,b,c,d,w[i+4],K[i+4])S(d,e,f,g,h,a,b,c,w[i+5],K[i+5])S(c,d,e,f,g,h,a,b,w[i+6],K[i+6])S(b,c,d,e,f,g,h,a,w[i+7],K[i+7])}
o[0]=s[0]+a;o[1]=s[1]+b;o[2]=s[2]+c;o[3]=s[3]+d;o[4]=s[4]+e;o[5]=s[5]+f;o[6]=s[6]+g;o[7]=s[7]+h;}
/* One full-width layer, same function as walk::step. a = {w, h, i, inst, pid lo, pid hi} */
void layer(u32*ram,const u32*seed,const u32*a){u32 w=a[0],i=a[2],W=1u<<2*w,sh=2*(i%w),pb[17],z[16],b[16],k[8],o[16],t[2],n=0,q=0;for(int j=0;j<16;j++)((volatile u32*)z)[j]=0;k[6]=a[4];k[7]=a[5];
for(u32 g=0;g<W/4;g++){u32 base=0,p=i%w;for(u32 d=0;d+1<w;d++){p=p?p-1:w-1;base|=(g>>2*d&3)<<2*p;}
 for(u32 c=0;c<4;c++){u32*r=ram+4*(base|c<<sh);b[4*c]=r[0];b[4*c+1]=r[1];b[4*c+2]=r[2];b[4*c+3]=r[3];}
 for(u32 y=0;y<4;y++){if(!n){t[0]=a[3]<<20|q++;t[1]=10u<<22|i<<12|a[3]>>12;b3(pb,seed,z,t);}
  const u8*s=(u8*)pb+21*n;n=n==2?0:n+1;for(int j=0;j<5;j++)__builtin_memcpy(k+j,s+4*j,4);k[5]=s[20];
  t[0]=a[3]<<20|g|y<<2*(w-1);t[1]=8u<<22|(a[1]+i)<<12|a[3]>>12;b3(o,k,b,t);u32*r=ram+4*(base|y<<sh);r[0]=o[0];r[1]=o[1];r[2]=o[2];r[3]=o[3];}}}
/* o = a*b + c mod 2^256-38 */
void fma255(u32*o,const u32*a,const u32*b,const u32*c){u32 t[16];
#pragma unroll
for(int j=0;j<8;j++)t[j]=c[j];
#pragma unroll
for(int i=0;i<8;i++){u32 y=0;
#pragma unroll
for(int j=0;j<8;j++){u64 x=(u64)a[i]*b[j]+t[i+j]+y;t[i+j]=x;y=x>>32;}t[i+8]=y;}
u32 y=0;
#pragma unroll
for(int j=0;j<8;j++){u64 x=(u64)t[j+8]*38+t[j]+y;t[j]=x;y=x>>32;}
u64 x=(u64)y*38;
#pragma unroll
for(int j=0;j<8;j++){x+=t[j];o[j]=x;x>>=32;}o[0]+=38*(u32)x;}
