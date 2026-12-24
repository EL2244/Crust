// adaptive cheater hooks: toy coins thi*X^64+i (i<toyN) in step toyR, for P and V alike
static long long thi=1;static int toyR=-1,toyN=64,toyK=3,pr_,vr_,advon;static K cn[32][24];static void adv(int,K*,int);
static void toy(int r,void*c,int n){K*k=(K*)c;if(r==toyR)for(int i=0;i<n&&i<toyK;i++)k[i]=K{k[i][0]&(toyN-1),thi};}
static void FSL(u8*s,const void*m,int n,int d,void*c,int k){fs_long(s,m,n,d,c,k);toy(pr_=d-16,c,k);memcpy(cn[pr_],c,16*(k<3?k:3));}static void FSK(u8*s,const void*m,int n,void*c,int k){fs_kept(s,m,n,c,k);toy(++pr_,c,k);memcpy(cn[pr_],c,16);}
static void VSL(u8*s,const void*m,int n,int d,void*c,int k){fsv_long(s,m,n,d,c,k);toy(vr_=d-16,c,k);}static void VSK(u8*s,const void*m,int n,void*c,int k){fsv_kept(s,m,n,c,k);toy(++vr_,c,k);}
static void LCC(u8*s,const void*p,int l,void*c,int n){lc_commit(s,p,l,c,n);toy(2,c,n);memcpy(cn[2],c,16*n);}static int LVC(const u8*b,u8*s,const void*p,int l,void*c,int n){int r=lcv_commit(b,s,p,l,c,n);toy(2,c,n);return r;}
#define fs_long FSL
#define fs_kept FSK
#define fsv_long VSL
#define fsv_kept VSK
#define lc_commit LCC
#define lcv_commit LVC
#define HK(r,p,n) if(advon)adv(r,(K*)(p),n)
