// ML-KEM-1024 for the tests (plain, not constant time), its inner decryption on cached keys, and the padding of cSHAKE256.
#include "../../delivery/trial-decapsulation/mlkem_plain.c"
void cshake(const u8*m,long n,u8*o,long k){sp(136,4,m,n,o,k);}
void decrypt(const u8*a,const u8*b,u8*m){ini();P u,w={0};int q=a[0]&127;if(!Y[q].d[32]||memcmp(Y[q].d,a,32))gen(memcpy(Y[q].d,a,32),Y[q].ek,Y[q].s),Y[q].d[32]=1;
 for(int i=0;i<KK;i++)de(u,b+32*DU*i,DU),ntt(u),mac(w,Y[q].s[i],u);inv(w);de(u,b+32*DU*KK,DV);for(int j=0;j<256;j++)u[j]=(u[j]+Q-w[j])%Q;en(m,u,1);}
