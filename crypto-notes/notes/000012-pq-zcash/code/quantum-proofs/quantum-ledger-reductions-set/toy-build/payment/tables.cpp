// PID=file tables file : the payment proof's tables (length, ser of abi.h)
#include "prover.cpp"
int main(int c,char**a){u8 pid[32]; FILE*g=fopen(getenv("PID"),"rb"); if(fread(pid,1,32,g)!=32)return 1; pay_init(pid); std::vector<u32>o; u64 n=ser(o)/8; FILE*f=fopen(a[1],"wb"); fwrite(&n,8,1,f); fwrite(o.data(),8,n,f); u8 d[32]; pay_params(d); for(u8 x:d)printf("%02x",x); return !puts("");}
