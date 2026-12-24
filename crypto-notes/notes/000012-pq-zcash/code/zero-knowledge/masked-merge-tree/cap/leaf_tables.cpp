// leaf_tables.cpp: the chain's library for groups, with one more call: the weights of a record's opened columns
#include "leaf_lib.cpp"
extern "C" __attribute__((visibility("default"))) int leaf_tables(const void*statement,const u8*stub,LW*w,void*W,void*R){int ok=r__(statement,stub,w); rwhole(&LA,Lb,Lc,SW,XH,xq); nwhole(xq,0); return ok&b_(w,W,R);}
