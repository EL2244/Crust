// approval_lib.h: what a slot reads of the approval (tower bytes)
struct AS{int S,lv,l,k,eta,d,A,n,n1,nb,bo,nw,pc,ru,rq,rows,nr,dw,port,ncl,len,ng,nf,nk; const int*o,*t,*ko,*kt,*id,*fq,*cl,*mi; unsigned short a2[16],a1[16],ci; unsigned char iD[128],ty[32]; __m128i mu[16];};
struct AR{unsigned g; unsigned char x[32],d[192],lk[32]; alignas(16) unsigned char c1[832],c0[512]; __m128i r[4]; unsigned short pos[64];}; // c1: th 4, ep 34, ze 12, xi
struct AB{alignas(64) unsigned char col[64][448],sib[64][512],s[4][8192];}; // hashed strings: 0 key | m; 1, 2 m | message from byte 32; 3 ports | tops
struct AW{__m128i w[64][192],de[136],c0,rho[4][8],zr[12][16],l4[4],l7[7],Y[16],E,F;};
struct AF{void(*init)(AS*,const unsigned char*,const unsigned char*); int(*derive)(AR*); int(*fill)(const AR*,const unsigned char*,AB*,AW*);};
