// compiles the verifier of a batch format into a slot program. compile format.kf out
#include "builder.h"
#include "node_verifier.h"
#include "leaf_batch_verifier.h"
static Fm f1;
int main(int c,char**v){if(c<3)return fputs("compile format.kf out\n",stderr),2; dsl_init(); vf_init(); fm_load(&f1,v[1]); TY.k='m'; ty_of(TY.c+TY.n++,&f1); TY.z[0]=DEL+1; ty_set(&TY); Vf&a=*new Vk(f1,f1.sh); a.run(); out(a.D[0]); out(a.D[1]);
 R(i,TMAX)if(f1.low[i])LOW[i]=f1.low[i]; memcpy(CFD,f1.fd,32); {Pg q={}; q.ty=&TY; memcpy(q.pad+4,CFD,32); ty_walk(&q,LOW);} finish(v[2],9,f1.rank+1);}
