// the challenge of a record: four primes, roots and power tables, and the table for fingerprints; needs keccak.h and M
typedef unsigned __int128 U;
static u ell[4],pw[4][256],g[4][64*M];
static u mul(u x,u y,u n){return (U)x*y%n;}
static u pm(u x,u k,u n){u r=1;for(;k;k>>=1,x=mul(x,x,n))if(k&1)r=mul(r,x,n);return r;}
static int prime(u n){static const u w[7]={2,3,5,7,11,13,17};for(int i=1;i<7;i++)if(n%w[i]==0)return 0;int k=__builtin_ctzll(n-1);
 for(int i=0;i<7;i++){u x=pm(w[i],(n-1)>>k,n);int ok=x==1||x==n-1;for(int j=1;j<k&&!ok;j++)x=mul(x,x,n),ok=x==n-1;if(!ok)return 0;}return 1;}
// draws wrap around a 2,048-byte stream and are reduced without rejection, which is enough for timing
static void challenge(const uint8_t*seed,uint8_t*digest){static uint8_t b[2176];shake(b,2176,seed,33);int at=0;
 for(int t=0;t<4;t++){u l,c,v;uint32_t m;do{memcpy(&m,b+at,4);at=(at+4)%2048;l=(1ULL<<41)+512ULL*m+1;}while(!prime(l));
  do{memcpy(&v,b+at,8);at=(at+8)%2048;c=pm(v%l,(l-1)/512,l);}while(pm(c,256,l)!=l-1);
  ell[t]=l;pw[t][0]=1;for(int i=1;i<256;i++)pw[t][i]=mul(pw[t][i-1],c,l);
  for(int j=0;j<M;j++){memcpy(&v,b+at,8);at=(at+8)%2048;v%=l;for(int i=0;i<64;i++)g[t][64*j+i]=mul(v,pw[t][4*i],l);}}
 // two hashes with the lengths of the fingerprint vectors and of the power table with their digest, on stand-in bytes
 shake(digest,32,b,1+M*21);shake(digest,32,b,33+33*21);}
