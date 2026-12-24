// released view of the commitment as field elements: replaces commit.c under -DZKT; HB a multiple of 16
#include "commit.c"
int zk_view(u128*o){int n=0,k=kd+E_;u128 t;for(int i=oU;i<oS;i+=16)memcpy(&t,buf+i,16),o[n++]=i<oH?app(FW,t):t;for(int i=0;i<ts+th;i++)for(int b=0;b<R+hs;b++)memcpy(&t,i<ts?(u8*)S[0][qi[i]]+16*b:buf+oC+cB*(i-ts)+16*(sl+b),16),o[n++]=app(FW,t);return n;}
