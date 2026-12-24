// parameters and interfaces of the batch prover; field.h statics are per file, so each part calls f_init().
#include "field.h"   // CB[32] Cantor basis, WF[65536]=omega_d; F type = element of K=GF(2^128)
typedef uint16_t u16; typedef uint32_t u32;
#define HR 24      // rounds of a Keccak call; NCALL (slots) and CHL (tiles of calls) come from build.sh
#define CH ((NCALL+63)/64)
#define LCP (CH<=8?3:CH<=16?4:CH<=32?5:6)
// ---- oracle G = BLAKE3
void b3(void*out,size_t ol,const void*in,size_t n);
typedef struct{u8 st[32]; u8*pf; size_t n,len; u8*buf; size_t nb; int ver,bad; long calls; u32 rd;}Tr;
void kb_init(int,int,int,int,const char*,const u8*,const char*,const char*),kb_commit(Tr*,const V*),kb_open(Tr*,const void*,const void*,int),g_dig(const F*,long,u32,u8*); extern F kb_u[2][2048],kb_s[2][2048]; extern int kb_ch;
void tr_init(Tr*t,u8*pf,size_t len,int ver); void tr_pub(Tr*t,const void*p,size_t n); void tr_sendb(Tr*t,void*p,size_t n); void tr_raw(Tr*t,void*p,size_t n);
void tr_xof(Tr*t,int g,F*o,size_t n); static inline void tr_send(Tr*t,F*a,int n){tr_sendb(t,a,16*(size_t)n);} static inline F tr_ch(Tr*t,int g){F o; tr_xof(t,g,&o,1); return o;}
// ---- node. n=2^LN clients; IN,OUT: V[((cl>>3)*CH*64+c)*25+lane], u64 slot cl&7. tile e=((cl>>3)<<LCP)+(c>>6), in-tile index (c&63)*8+(cl&7); tiles with c>>6>=CH are dummy (In=0)
typedef struct{F r[24],in[512];}Wt;                      // weight eq(r,e)*in[.], r[0]=top bit of e, NE=LN-3+LCP
void sb_init(int LN); void sb_fold(const V*IN,const V*OUT,const F*rcl,F*Sin,F*Sout); // S[c*1600+64*lane+z]=sum_cl eq(rcl,cl) bit, rcl[0]=top bit
void sb_prove(Tr*t,const V*IN,const F*rcl,F*Sin,F*Sout,F*Uin,F*Uout,F v,Wt*w1,Wt*w2); // claim <Uin,Sin>+<Uout,Sout>=v
