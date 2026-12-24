// tables out: the tables of the payment proof as one file (ser of abi.h, R*, the byte map of pubs)
#include "prover.cpp"
int main(int c,char**a){pay_init(); Stm*s=(Stm*)big(sizeof(Stm)); std::vector<u32>o; u64 n=ser(o)/8,np=CI.npub,z[512][2],y[512][2]; FILE*f=fopen(a[1],"wb"); fwrite(&n,8,1,f); fwrite(o.data(),8,n,f); fwrite(CI.Rs,8,8,f); fwrite(&np,8,1,f); pubs(s,z); fwrite(z,16,np,f); std::vector<u64>m(16*np,~0ULL); for(int j=0;j<sizeof*s;j++){((u8*)s)[j]=64; pubs(s,y); ((u8*)s)[j]=0; for(int i=0;i<16*np;i++)if(((u8*)y)[i]!=((u8*)z)[i])m[i]=j;} fwrite(m.data(),8,16*np,f); fclose(f);}
