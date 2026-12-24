#pragma once
#include "field.h"
#include "inverse.h"
#include <initializer_list>
#define TL _mm512_ternarylogic_epi64
#define U5 _Pragma("unroll")for(int x=0;x<5;x++)
static Z TB,TR,M[16][2];
IN void mkm(K8 u,Z*m){Z I=BQ(0x0102040810204080ULL);m[0]=GA(I,_mm512_permutexvar_epi8(TR,u.l));m[1]=GA(I,_mm512_permutexvar_epi8(TR,u.h));}
IN void al3(K t,K*a){a[0]=t^_mm_set_epi64x(0,1);a[1]=t;a[2]=t^mul(t,t);}
static void kinit(){alignas(64) uint8_t a[64],b[64];for(int i=0;i<64;i++){a[i]=(i%8)*8+i/8;b[i]=(7-i%8)*8+i/8;}TB=*(Z*)a;TR=*(Z*)b;initinv();}
#define PB _mm512_permutexvar_epi8
IN K8 ld8(const K*p){Z a=_mm512_loadu_si512(p),b=_mm512_loadu_si512(p+4);return {_mm512_permutex2var_epi64(a,_mm512_set_epi64(14,12,10,8,6,4,2,0),b),_mm512_permutex2var_epi64(a,_mm512_set_epi64(15,13,11,9,7,5,3,1),b)};}
IN void st8(K*p,K8 x){_mm512_storeu_si512(p,_mm512_permutex2var_epi64(x.l,_mm512_set_epi64(11,3,10,2,9,1,8,0),x.h));_mm512_storeu_si512(p+4,_mm512_permutex2var_epi64(x.l,_mm512_set_epi64(15,7,14,6,13,5,12,4),x.h));}
IN K8 mf(K8 a,K8 r,K8 c){return mul8(a,r)^c;} IN K8 mz(__mmask8 k,K8 a){return {_mm512_maskz_mov_epi64(k,a.l),_mm512_maskz_mov_epi64(k,a.h)};}
IN K8 x8(K8 a){Z t=SR(a.h,56);return {X3(X3(SL(a.l,8),t,SL(t,1)),SL(t,2),SL(t,7)),_mm512_shldi_epi64(a.h,a.l,8)};}
IN K hs(K8 t){K a=hx(t.l),b=hx(t.h);return _mm_unpacklo_epi64(a,b)^_mm_unpackhi_epi64(a,b);}
static void pass(K8*o,const u64*x,const Z(*m)[2]){for(int p=0;p<8;p+=4){Z a[8]={};for(int i=0;i<16;i+=2){const u64*y=x+i*8+p;Z m0=m[i][0],m1=m[i][1],m2=m[i+1][0],m3=m[i+1][1];
 for(int t=0;t<4;t++){Z u=BQ(y[t]),v=BQ(y[8+t]);a[2*t]=X3(a[2*t],GA(u,m0),GA(v,m2));a[2*t+1]=X3(a[2*t+1],GA(u,m1),GA(v,m3));}}for(int t=0;t<4;t++)o[p+t]={PB(TB,a[2*t]),PB(TB,a[2*t+1])};}}
IN void q88(Z*a){Z b[8];for(int i=0;i<8;i+=2)b[i]=_mm512_unpacklo_epi64(a[i],a[i+1]),b[i+1]=_mm512_unpackhi_epi64(a[i],a[i+1]);
 for(int i=0;i<8;i+=4)for(int j=0;j<2;j++)a[i+j]=_mm512_shuffle_i64x2(b[i+j],b[i+j+2],0x88),a[i+j+2]=_mm512_shuffle_i64x2(b[i+j],b[i+j+2],0xdd);
 for(int j=0;j<4;j++)b[j]=_mm512_shuffle_i64x2(a[j],a[j+4],0x88),b[j+4]=_mm512_shuffle_i64x2(a[j],a[j+4],0xdd);for(int i=0;i<8;i++)a[i]=b[i];}
IN void t64(const Z*x,int st,Z*o){for(int i=0;i<8;i++)o[i]=GA(BQ(0x8040201008040201ULL),PB(TR,x[i*st]));q88(o);for(int b=0;b<8;b++)o[b]=PB(TB,o[b]);}
static void t128(const K8*x,K8*o){Z a[8],b[8];for(int h=0;h<2;h++){t64((Z*)x+h,2,a);t64((Z*)(x+8)+h,2,b);for(int i=0;i<8;i++)o[8*h+i]={a[i],b[i]};}}
static void e3(const K*t,K*e){K a[3],b[3],c[3];al3(t[1],a);al3(t[2],b);al3(t[3],c);for(int o=0;o<9;o++){K x=mul(b[o%3],c[o/3]);for(int i=0;i<3;i++)e[3*o+i]=mul(x,a[i]);}for(int i=27;i<32;i++)e[i]=K{};}
