// widths.h: widths of the payment tree. Children of a call at level l have tnw(l) bytes: TNB up to level TNH, TNT above; subroots TNR, salts TSB bytes.
// TNI: calls take their place; TNK: and a key (1 nx, 2 zid) in lanes 6, 7, 14, 15 of nodes, lanes 12-15 of column block 0 (mu 8; else lane 16 of blocks 0-3), the end of each message. In memory a body keeps 64 B and 32 B slots, zero-filled; the wire form drops the fill
#pragma once
#define KB0 1
#define PZ0 (2*((SB_+15)/16*8+9+X32+(2159+16*MU8)/(16*MU8-16)))
#define PZ1 (PN?PZ0+7&-8:32) // PN: bytes PZ0..PZ1 of a column are fill
#define TNN (TNK&&TNB<49&&TNT<49)
#define XB_ (TNK&&!KB0?4:1)
#define XSL(k) (!SC&&XSW(k))
#define XSW(k) ((k)>=XB_&&(k)<XB_+XS)
#define NFL ((uint64_t)(64-TNB)|(64-TNT)<<7|TNH<<14|(64-TNR)<<19|(uint64_t)(32-TSB)<<26|(uint64_t)(TNI|TNK<<1|(TNZ-4)<<3|(12-CAPB)<<4|DIAL<<5)<<32)
#define NST (STS?64:TQ)
// mask of the t opened strata from words t..63
static inline uint64_t sdraw(const uint32_t*r,int t){uint8_t p[64]; uint64_t m=~0ULL; for(int i=0;i<64;i++)p[i]=i; for(int i=0;STS&&i<64-t;i++){int j=i+((uint64_t)r[t+i]*(64-i)>>32); m^=1ULL<<p[j]; p[j]=p[i];} return m;}
static inline int tnw(int l){return l>TNH?TNT:TNB;} static inline uint64_t nmk(int w,int i){return w>=8*i+8?~0ULL:w<=8*i?0:(1ULL<<8*(w-8*i))-1;}
static inline int twd(int i,int w){uint64_t x=TWD; while(++i<7)x/=100; return TWD&&x%100<w?x%100:w;}
static inline uint64_t npw_(int l,uint64_t x){return l|(TNI?x>>l<<8:0)|(uint64_t)(l?64-tnw(l):0)<<40;} // the number in PAD; x = place of a leaf below
// p: a column of cs bytes that ends in lv slots. m 0: fill not zero; 1: clears it; 2: packs to w; 3: unpacks from w (both return the wire length)
static inline long ncol(uint8_t*p,long cs,int lv,int m,uint8_t*w){long n=0,t=cs-64*lv; for(long i=0;i<cs;i++){int f=i<32?i>=TSB:i<PZ1?i>=PZ0:i>=t&&(i-t)%64>=tnw((i-t)/64+1); if(!f&&m<2&&i==PZ1)i=t-1; else if(!m)n|=f&&p[i]; else if(f){if(m&1)p[i]=0;} else if(m==2)w[n++]=p[i]; else if(m==3)p[i]=w[n++];} return n;}
