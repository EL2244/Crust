// aggregate: the aggregator and validator for row proofs of ../../../recursion/cross-prover-batching/row/node.c, which gives the commands.
// Admission, the front end and the tests are that program's. Its commitment and opening are replaced by those of back_end.c.
// -DLONG keeps them, which gives the long proof.
#ifndef LONG
#define pc_init short_init
#define pc_params short_params
#define pc_commit short_commit
#define pc_vroot short_vroot
#define pc_open short_open
#define pc_verify short_verify
#define tr_xof short_xof
void short_open(void*,const void*,const void*,const void*); int short_verify(void*,const void*,const void*,const void*,const void*);
#endif
#define main node_main
#include "node.c"
#undef main
extern double g_t,g_n,g_e; void short_report(void);
int main(int c,char**v){if(v[1][0]=='t'){node_main(c,v); return 0;} // the tests end without a return value
 int r=node_main(c,v); if(v[1][0]!='p')return r;
#ifndef LONG
 short_report();
#endif
 int k=atoi(v[5]); printf("grinding | ms per batch %.1f, at the mean number of tries %.1f\n",g_t/k,g_t*g_e/g_n/k); return r;}
