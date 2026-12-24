// The short proof after the layers: inner opening and outer proof, under the interface of the long proof's commitment.
#include "params.h"
#include "outer.h"
#ifndef G1ST
#define G1ST 20 // b_0
#endif
extern int pc_par[16],ob_calls[2]; extern size_t ob_sz[8]; extern double ob_tm[8]; void pp_params(u32*),pp_info(void);
static int first; static size_t at;
void short_init(int ln){pc_init(ln); ob_init(OLJ,OLK,ONS,ONN); pp_info();}
// all parameters of both proofs, for the first input of the chain
void short_params(u32*o){u32 p[9]={OLJ,OLK,ONS,ONN,DG,G1ST,GMIN,END,TRI}; memcpy(o,p,36); memcpy(o+9,pc_par,64); pp_params(o+25);}
void short_commit(Tr*t,const V*in){ob_reset(0); pc_commit(t,in); first=1;}
void short_vroot(Tr*t){ob_reset(1); pc_vroot(t); first=1;}
void short_xof(Tr*t,int g,F*o,size_t n){tr_xof(t,first?G1ST:g,o,n); first=0;}
void short_open(Tr*t,const V*in,const Wt*w1,const Wt*w2){at=t->n; pc_open(t,in,w1,w2,sb_U[0],sb_U[1],sb_S[0],sb_S[1]); ob_prove(t);}
int short_verify(Tr*t,const Wt*w1,const F*s1,const Wt*w2,const F*s2){return pc_verify(t,w1,w2,sb_U[0],sb_U[1],sb_v[0],sb_v[1])&&ob_verify(t);}
void short_report(void){printf("bytes: inner opening %zu, outer root and pin %zu, inner product %zu, plain layers %zu, outer opening %zu; outer calls %d+%d | ms: commit %.1f, inner product %.1f, layers %.1f, opening %.1f\n",
 ob_sz[0]-at,ob_sz[1],ob_sz[2],ob_sz[3],ob_sz[4],ob_calls[0],ob_calls[1],ob_tm[0],ob_tm[1],ob_tm[2],ob_tm[3]);}
