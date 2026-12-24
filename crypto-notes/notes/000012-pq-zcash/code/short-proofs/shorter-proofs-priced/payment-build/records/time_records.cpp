// time_records DIR : a validator's work on the releases in DIR, apart from the block proof itself. Medians: the tops, rehashed and folded once a block; the record and the folds of its public words, for each payment
#include "common.h"
#include "derive.h"
#include <time.h>
#include <string>
#include <algorithm>
static double now(){timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec*1e6+t.tv_nsec/1e3;}
template<class G> static double med(int n,G g){std::vector<double> v; R(i,n){double t=now(); g(i); v.push_back(now()-t);} std::sort(v.begin(),v.end()); return v[n/2];}
int main(int c,char**a){std::string d=a[1]; if(rec_open((d+"/tables").c_str()))return 2; int K=64,bad=0; while(!rec_params(K))K*=2; long w=SH+2504,z=8L*RL*K; u8*in=(u8*)malloc(64*w),*tp=(u8*)malloc(z); int N=fread(in,w,64,fopen((d+"/records.in").c_str(),"rb")); fread(tp,z,1,fopen((d+"/records.tops").c_str(),"rb"));
 static F fb[32],fq[128],fs[64],o[16384],v; static Rec r; static Ent T[2048]; R(i,128)fq[i]=F{(u64)random(),(u64)random()}; R(i,32)fb[i]=fq[i],fs[32+i]=i<31?fb[i]:F{1,0}; R(i,32)fs[i]=pw_mul(fq[5],fs[32+i]);
 Tops*t=0; F*uf=0; R(i,16384)o[i]=fq[i%127]; double t0=med(21,[&](int){if(t)rec_tops_free(t); t=rec_tops(K,tp,K); free(uf); uf=rec_fold(t,o);}),t1=med(401,[&](int i){u8*p=in+w*(i%N); bad|=rec_lean(p,t,p+SH+8,*(long*)(p+SH),p+SH+2056,&r);}),t2=med(401,[&](int){F m; bad|=pw_mods_lean(&r,fb,fq,fs,&m); v^=m^pw_cols(&r,fb,fq,fs)^pw_msg(&r,fq,fs)^pw_dot(&r,o)^rec_dot(&r,t,uf);}),t3=med(41,[&](int){bad|=rec_make(in,t,in+SH+8,*(long*)(in+SH),in+SH+2056,&r); pw_big(&r,T);});
 printf("tops %.2f ms a block; record %.0f us, folds %.0f us a payment; the block prover's record and table of weights %.2f ms a payment%s\n",t0/1e3,t1,t2,t3/1e3,bad||!nz(v)?" REFUSED":"");}
