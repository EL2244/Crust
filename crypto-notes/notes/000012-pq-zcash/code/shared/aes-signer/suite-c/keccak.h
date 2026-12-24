// h() over Keccak-p[1600,12], for cost counts only (the suite number stays 1); build with -DSIGNER_HASH='"keccak.h"'
static D h(u64 a,const D&key,const K*blk,K*hi=0){nH++;static const u64 RC[12]={0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
 static const int R[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};u64 s[25]={0},b[25],c[5];memcpy(s,key.w,32);s[4]=a;memcpy(s+8,blk,64);s[16]=0x1full<<56|0x80ull<<56;
 auto ro=[](u64 x,int n){return n?x<<n|x>>(64-n):x;};for(int r=0;r<12;r++){for(int x=0;x<5;x++)c[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];for(int i=0;i<25;i++)s[i]^=c[(i+4)%5]^ro(c[(i+1)%5],1);
 for(int x=0;x<5;x++)for(int y=0;y<5;y++)b[y+5*((2*x+3*y)%5)]=ro(s[x+5*y],R[x+5*y]);for(int i=0;i<25;i++)s[i]=b[i]^(~b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);s[0]^=RC[r];}
 D o;memcpy(o.w,s,32);if(hi)memcpy(hi,s+4,32);return o;}
