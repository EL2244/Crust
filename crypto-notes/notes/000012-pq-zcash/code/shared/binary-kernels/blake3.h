// blake3.h: BLAKE3 compression, scalar and 16-way (include after field.h)
static const u32 B3IV[8]={0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19};
enum{B3S=1,B3E=2,B3P=4,B3R=8,B3K=16};
#define B3RD(a,b,c,d,e,f,g,h,i,j,k,l,n,o,p,q) B3G(0,4,8,12,m[a],m[b])B3G(1,5,9,13,m[c],m[d])B3G(2,6,10,14,m[e],m[f])B3G(3,7,11,15,m[g],m[h])B3G(0,5,10,15,m[i],m[j])B3G(1,6,11,12,m[k],m[l])B3G(2,7,8,13,m[n],m[o])B3G(3,4,9,14,m[p],m[q])
#define B3ALL B3RD(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) B3RD(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8) B3RD(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1) B3RD(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6) B3RD(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4) B3RD(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7) B3RD(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
#define RR(x,k) (((x)>>(k))|((x)<<(32-(k))))
#define B3G(a,b,c,d,x,y) v[a]+=v[b]+x;v[d]=RR(v[d]^v[a],16);v[c]+=v[d];v[b]=RR(v[b]^v[c],12);v[a]+=v[b]+y;v[d]=RR(v[d]^v[a],8);v[c]+=v[d];v[b]=RR(v[b]^v[c],7);
// out: 16 words (first 8 = chaining value)
static inline void b3c(const u32*cv,const u32*m,u64 ctr,u32 len,u32 fl,u32*out){u32 v[16],h[8]; for(int i=0;i<8;i++)h[i]=v[i]=cv[i]; for(int i=0;i<4;i++)v[8+i]=B3IV[i]; v[12]=ctr;v[13]=ctr>>32;v[14]=len;v[15]=fl; B3ALL for(int i=0;i<8;i++)out[i]=v[i]^v[8+i],out[8+i]=v[8+i]^h[i];}
#undef B3G
#define A3(a,b,c) _mm512_add_epi32(_mm512_add_epi32(a,c),b)
#define B3G(a,b,c,d,x,y) v[a]=A3(v[a],v[b],x);v[d]=_mm512_ror_epi32(vx(v[d],v[a]),16);v[c]=_mm512_add_epi32(v[c],v[d]);v[b]=_mm512_ror_epi32(vx(v[b],v[c]),12);v[a]=A3(v[a],v[b],y);v[d]=_mm512_ror_epi32(vx(v[d],v[a]),8);v[c]=_mm512_add_epi32(v[c],v[d]);v[b]=_mm512_ror_epi32(vx(v[b],v[c]),7);
// 16 lanes; word i of lane l at ((u32*)&m[i])[l]; counter = ctr (32-bit per lane, high word 0); out 8 words, hi (may be 0) the other 8
static __attribute__((noinline,unused)) void b3c16(const V*cv,const V*m,V ctr,u32 len,u32 fl,V*out,V*hi){V v[16]; _Pragma("GCC unroll 8") for(int i=0;i<8;i++)v[i]=cv[i]; _Pragma("GCC unroll 4") for(int i=0;i<4;i++)v[8+i]=_mm512_set1_epi32(B3IV[i]); v[12]=ctr;v[13]=_mm512_setzero_si512();v[14]=_mm512_set1_epi32(len);v[15]=_mm512_set1_epi32(fl); B3ALL
 if(hi){_Pragma("GCC unroll 8") for(int i=0;i<8;i++)hi[i]=vx(v[8+i],cv[i]);} _Pragma("GCC unroll 8") for(int i=0;i<8;i++)out[i]=vx(v[i],v[8+i]);}
// 16x16 u32 transpose: row i read at s+i*st bytes
AI void b3t16(const u8*s,size_t st,V*o){V a[16],b[16]; _Pragma("GCC unroll 8") for(int i=0;i<8;i++){V x=VL(s+2*i*st),y=VL(s+(2*i+1)*st); a[2*i]=_mm512_unpacklo_epi32(x,y);a[2*i+1]=_mm512_unpackhi_epi32(x,y);}
 _Pragma("GCC unroll 4") for(int i=0;i<4;i++)_Pragma("GCC unroll 2") for(int j=0;j<2;j++)b[4*i+2*j]=_mm512_unpacklo_epi64(a[4*i+j],a[4*i+2+j]),b[4*i+2*j+1]=_mm512_unpackhi_epi64(a[4*i+j],a[4*i+2+j]);
 _Pragma("GCC unroll 4") for(int j=0;j<4;j++){V p=_mm512_shuffle_i32x4(b[j],b[4+j],0x88),q=_mm512_shuffle_i32x4(b[j],b[4+j],0xdd),r=_mm512_shuffle_i32x4(b[8+j],b[12+j],0x88),u=_mm512_shuffle_i32x4(b[8+j],b[12+j],0xdd);o[j]=_mm512_shuffle_i32x4(p,r,0x88);o[4+j]=_mm512_shuffle_i32x4(q,u,0x88);o[8+j]=_mm512_shuffle_i32x4(p,r,0xdd);o[12+j]=_mm512_shuffle_i32x4(q,u,0xdd);}}
#define IOTA16 _mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15)
