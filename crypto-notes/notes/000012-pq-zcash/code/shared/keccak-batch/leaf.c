// state leaf (wallet prover, coins, scalar reference verifier)
#include "params.h"
#define D_2 (O_2+PX)
#define D_3 (O_3+PX)
#define D_4 (O_4+PX)
#define NB_ (32*AR)
#if MR&&(AR!=4||16*NL>168||2*DEP*TQ>256)
#error "MR needs AR=4, NL<=10, 2*DEP*TQ<=256"
#endif
#define AF(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define GMU(a,b) _mm512_gf2p8mul_epi8(a,b)
#define B8(c) _mm512_set1_epi8(c)
#define B64(c) _mm512_set1_epi64(c)
#define BK(c) _mm512_broadcast_i32x4(c)
#define VZ _mm512_setzero_si512()
#define WP ((WW+63)/64)
#define NQ (1<<LA)
#define LS (NBK(LL)*168)
#define NCS ((MM_+127)/128)
#define A64 __attribute__((aligned(64)))
F lf_cj[K1]; u8 lf_id[32]; double lf_tm[10];
static LM FW,IVc,IVt; static u64 TWm[2][256][4]; static u16 TWR[2][256],LG[65536],EX[131072]; static F IO2[256],ZQ[NQ]; static V CS[K1][2],PE,PO,PI0,PI1; static u8 NU;
static int NG,*gs; static F (*ind)[256];
AI F xp(int i){return uf((u128)1<<i);} AI F wf(u16 c){return fx(WF[c&255],WF[c&0xff00]);} AI F ld(const void*p){return _mm_loadu_si128(p);} AI void sto(void*p,F a){_mm_storeu_si128(p,a);}
static u16 toF(F a){return (u16)fu(lm_ap(&IVc,a));} static u16 toT(F a){return (u16)fu(lm_ap(&IVt,a));}
static u16 m16(u16 a,u16 b){return a&&b?EX[LG[a]+LG[b]]:0;}
static void hs(const u8*m,size_t n,int tag,u8*o,int ol){u64 s[25]={0},w[21]; for(;n>=168;m+=168,n-=168){memcpy(w,m,168); for(int i=0;i<21;i++)s[i]^=w[i]; kp(s,HR);}
 u8*b=(u8*)s; for(size_t i=0;i<n;i++)b[i]^=m[i]; if(tag>=0){b[n++]^=tag; if(n==168){kp(s,HR);n=0;}} b[n]^=0x1f; b[167]^=0x80; kp(s,HR); memcpy(o,s,ol);}
void lf_init(void){f_init(); F c[128],iv[128]; for(int v=0;v<8;v++)for(int u=0;u<16;u++)c[16*v+u]=fm(CB[u],xp(v)); lm_make(&FW,c); if(!lm_inv(c,iv))abort(); lm_make(&IVc,iv);
 for(int v=0;v<8;v++)for(int u=0;u<16;u++)c[16*v+u]=fm(fm(IO[1<<(u&7)],u>7?CB[8]:F1),xp(v)); if(!lm_inv(c,iv))abort(); lm_make(&IVt,iv); NU=W8[128];
 for(int h=0;h<2;h++)for(int a=0;a<256;a++){F t=WF[a<<8*h]; TWR[h][a]=toT(t); IO2[a]=fm(IO[a],CB[8]); for(int q=0;q<4;q++){u8 cl[8]; for(int k=0;k<8;k++)cl[k]=toF(fm(t,CB[8*(q&1)+k]))>>8*(q>>1); TWm[h][a][q]=mat_cols(cl);}}
 for(int g=256;;g++){F x=F1; int i=0; do{u16 e=toF(x); EX[i]=EX[i+65535]=e; LG[e]=i++; x=fm(x,WF[g]);}while(!fe(x,F1)); if(i==65535)break;}
 for(int j=0;j<K1;j++){u32 s=0; for(int i=0;i<K1;i++)if(i!=j)s+=LG[i^j]; lf_cj[j]=WF[EX[65535-s%65535]]; u8 A64 b[2][64]; for(int u=0;u<16;u++){u16 e=toT(fm(lf_cj[j],fsn(CB[u],15))); for(int k=0;k<4;k++)b[0][16*k+u]=e,b[1][16*k+u]=e>>8;} CS[j][0]=VL(b[0]);CS[j][1]=VL(b[1]);}
 for(int e=0;e<NQ;e++){u32 s=0; for(int i=0;i<K1;i++)s+=LG[i^(NQ+e)]; ZQ[e]=WF[EX[s%65535]];}
 u8 p[4][64]; for(int i=0;i<64;i++)p[0][i]=2*i,p[1][i]=2*i+1,p[2][i]=i/2+64*(i&1),p[3][i]=32+i/2+64*(i&1); PE=VL(p[0]);PO=VL(p[1]);PI0=VL(p[2]);PI1=VL(p[3]);
 gs=malloc(4*(st_nrow+2)); NG=0; for(int r=0;r<st_nrow;r++)if(!r||st_row[r].steps!=st_row[r-1].steps||st_row[r].coin!=st_row[r-1].coin)gs[NG++]=r; gs[NG]=st_nrow;
 ind=big(4096L*(NG+1)); for(int g=0;g<NG;g++)for(int e=0;e<256;e++){u16 a=0; for(int s=0;s<128;s++)if(st_row[gs[g]].steps>>s&1)a^=EX[65535-LG[e^(BOFF+s)]]; ind[g][e]=WF[a];}
 u8*b=malloc(4096+(size_t)st_nrow*sizeof(Row)),*q=b; int pr[]={0x6661656c,MR,AR,YK,SR,HR,NC,NA,TQ,DEP,SZ,NL,G2,G3,G4,NX,KC,st_nrow}; memcpy(q,pr,sizeof pr);q+=sizeof pr; memcpy(q,st_pi,1024);q+=1024;
 for(int r=0;r<st_nrow;r++){Row*w=st_row+r; memcpy(q,&w->steps,16);memcpy(q+16,&w->coin,4);q+=20; Lin*l[3]={&w->a,&w->b,&w->c}; for(int k=0;k<3;k++){memcpy(q,&l[k]->n,4);q+=4; for(int i=0;i<l[k]->n;i++){memcpy(q,&l[k]->t[i].v,4);sto(q+4,l[k]->t[i].c);q+=20;}}} b3(lf_id,32,b,q-b); free(b);
 {int rd=0,pt=0; for(int r=0;r<st_nrow;r++){Lin*l[3]={&st_row[r].a,&st_row[r].b,&st_row[r].c}; for(int k=0;k<3;k++)for(int i=0;i<l[k]->n;i++){int v=l[k]->t[i].v; if(v<216&&v%108>99)rd|=1<<v/108;}} for(int i=0;i<256;i++)if(st_pi[i/128][i%128]>=0&&st_pi[i/128][i%128]<K1)pt|=1<<i/128; if(rd&pt){puts("ZK condition fails: a row reads pad cells");abort();}}
 {u32 f=1<<NL|1<<YK|1; for(u32 d=2;d<2u<<NL/2;d++){u32 r=f; int e=31-__builtin_clz(d); for(int k=NL;k>=e;k--)if(r>>k&1)r^=d<<(k-e); if(!r||!(NL&1)){puts("test modulus reducible over K");abort();}}}
 u8 o[32]; hs(0,0,-1,o,32); if(memcmp(o,HR==12?"\x1e\x41\x5f\x1c\x59\x83\xaf\xf2\x16\x92\x17\x27\x7d\x17\xbb\x53":"\x7f\x9c\x2b\xa4\xe8\x8f\x82\x7d\x61\x60\x45\x50\x76\x05\x85\x3e",16)){puts("KAT h fails");abort();}
 b3(o,32,"",0); if(memcmp(o,"\xaf\x13\x49\xb9\xf5\xf9\xa1\xa6",8)){puts("KAT G fails");abort();}}
static int coin(int i,const u8*in,Coins*c){u8 o[16+16*NL+8*TQ+16]; u64 g; static const int gb[5]={0,0,G2,G3,G4}; b3(o,16+(i==1?16*NL:i==4?8*TQ:16),in,32*(i+1)); memcpy(&g,o,8); int ok=!(g&((1ULL<<gb[i])-1));
 if(i==1)memcpy(c->a,o+16,16*NL); if(i==2)c->tau=ld(o+16); if(i==3){c->z=ld(o+16); ok&=!fe(fsn(c->z,16),c->z);} if(i==4)for(int q=0;q<TQ;q++){memcpy(&g,o+16+8*q,8); c->pos[q]=q*SZ+g%SZ;} return ok;}
// MR: coins from the 168 B output of h on message i
int lf_coinr(int i,const u8*o,Coins*c){u64 g; static const int gb[5]={0,0,G2,G3,G4}; memcpy(&g,o+32,8); int ok=!(g&((1ULL<<gb[i])-1)); if(i==1)memcpy(c->a,o,16*NL); if(i==2)c->tau=ld(o); if(i==3){c->z=ld(o); ok&=!fe(fsn(c->z,16),c->z);}
 if(i==4)for(int q=0;q<TQ;q++){memcpy(&g,o+2*DEP*q/8,8); c->pos[q]=q*SZ+(g>>2*DEP*q%8&(SZ-1));} return ok;}
int hm,hs_,hl; F hk; // tests: adaptive false hints (mode, two indices, solved factor)
enum{N4=(NL*NS2+3)&~3};
static void rmat(const F*a,F(*R)[N4]){F p[NL],t[NL],n[NL]; memcpy(p,a,16*NL); memset(R,0,16*NL*N4); for(int s=0;s<NS2;s++){memcpy(t,p,16*NL); memset(n,0,16*NL); for(int i=0;i<NL;i++){for(int l=0;l<NL;l++){if(NL*s+i<NS)R[l][NL*s+i]=t[l]; n[l]=fx(n[l],fm(a[i],t[l]));} F h=t[NL-1]; memmove(t+1,t,16*(NL-1)); t[0]=h; t[YK]=fx(t[YK],h);} memcpy(p,n,16*NL); if(hm==2&&s+1==hs_)p[hl]=fx(p[hl],F1);}}
void lf_xh(const u8*x,u8*o){u8 b[32+16*NX]; memcpy(b,lf_id,32); memcpy(b+32,x,16*NX); b3(o,32,b,sizeof b);}
int lf_coins(const u8*x,const u8*stub,Coins*c){u8 in[160]; lf_xh(x,in); memcpy(in+32,stub,128); return coin(1,in,c)&coin(2,in,c)&coin(3,in,c)&coin(4,in,c);}
// ---------- scalar reference verifier
static int nxt(int j){return j%SR==SR-1?WO+j/SR:j+1;}
typedef struct{F za,zb,L[K1],LB[128],ib[128];}Zs;
static void zs(F z,Zs*s){s->za=F1; for(int j=0;j<K1;j++){s->L[j]=fx(z,WF[j]); s->za=fm(s->za,s->L[j]);} finvn(s->L,K1); for(int j=0;j<K1;j++)s->L[j]=fm(fm(s->L[j],lf_cj[j]),s->za);
 s->zb=sk(7,fx(z,WF[BOFF])); for(int i=0;i<128;i++)s->ib[i]=fx(z,WF[BOFF+i]); finvn(s->ib,128); for(int i=0;i<128;i++)s->LB[i]=fm(s->ib[i],s->zb);}
static void wts(const Zs*s,F(*w)[WP*64]){memset(w,0,4*16*WP*64); for(int j=0;j<K1;j++)w[0][j]=w[1][nxt(j)]=s->L[j]; for(int c=0;c<128;c++)w[0][WM+c]=fm(s->za,xp(c));
 for(int k=0;k<2;k++)for(int i=0;i<128;i++)if(st_pi[k][i]>=0)w[2+k][st_pi[k][i]]=fx(w[2+k][st_pi[k][i]],s->LB[i]); for(int k=0;k<3;k++)for(int v=0;v<8;v++)w[1+k][WM+128+8*k+v]=fm(k?s->zb:s->za,xp(v));}
static void Lk(const F*a,F*b){static F c[5][64]; memset(c,0,sizeof c); for(int i=0;i<1600;i++)c[i/64%5][i%64]=fx(c[i/64%5][i%64],a[i]);
 for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++)b[64*PIx(x,y)+((z+RHO[x+5*y])&63)]=fx(a[64*(x+5*y)+z],fx(c[(x+4)%5][z],c[(x+1)%5][(z+63)&63]));}
static F lin(const Lin*l,const F*v){F a=F0; for(int i=0;i<l->n;i++)a=fx(a,fm(l->t[i].c,v[l->t[i].v])); return a;}
static F resid(const u8*w,const Coins*c,const Zs*s){static F a[1600],B[1600]; F tp[128],v[NV],r=F0; const u8*m=w+D_4; tp[0]=F1; for(int i=1;i<128;i++)tp[i]=fm(tp[i-1],c->tau);
 memcpy(a,m+256*TQ,25600); Lk(a,B); for(int i=0;i<100;i++){F t=ld(m+16*(16*DD+TQ+i)); for(int u=0;u<16;u++){int l=i/4,z=16*(i%4)+u,y=l/5*5; t=fx(t,fm(CB[u],fx(B[64*l+z],fm(fx(F1,B[64*(y+(l+1)%5)+z]),B[64*(y+(l+2)%5)+z]))));}
  if(i<4)for(int j=0;j<K1;j++)t=fx(t,fm(s->L[j],WF[(u16)(RC[24-SR+j%SR]>>16*i)])); r=fx(r,fm(t,tp[i]));} r=fm(r,finv(s->za));
 for(int i=0;i<128;i++)r=fx(r,fm(fm(xp(i/16),CB[i%16]),ld(m+16*(16*(TQ+100)+i))));
 memcpy(v,m+16*(17*DD+TQ),16*108); memcpy(v+108,m+16*(18*DD+TQ),16*108); memcpy(v+216,w+O_X,16*NX); v[NV-1]=F1;
 for(int k=0;k<st_nrow;k++){Row*o=st_row+k; F d=F0; for(int i=0;i<128;i++)if(o->steps>>i&1)d=fx(d,s->ib[i]); r=fx(r,fm(fm(d,tp[o->coin]),fx(fm(lin(&o->a,v),lin(&o->b,v)),lin(&o->c,v))));}
 for(int j=0;j<=K1;j++)r=fx(r,fm(j<K1?s->L[j]:s->za,ld(w+D_3+16*j))); return r;}
int lf_why,lf_skip; // lf_skip: bit mask of checks removed (ablation)
#define REJ(k) {if(!(lf_skip>>(k)&1)){lf_why=k;return 0;}}
int lf_check(const u8*w){Coins c; u8 d[168],sr[32+32*TQ],nd[160]; static Zs s; static F wt[4][WP*64],R[NL][N4]; if(!MR&&!lf_coins(w+O_X,w+O_S,&c))REJ(1)
 {const int O[4]={O_2,O_3,O_4,0},L[3]={L2,L3,L4}; for(int i=0;i<3;i++){hs(w+O[i],L[i],T_M2+i,d,168); if(MR&&!lf_coinr(i+2,d,&c))REJ(1) if((!MR||i<2)&&memcmp(d,MR?w+O[i+1]:w+O_S+32*i+32,32))REJ(2)}}
 lf_xh(w,sr); for(int q=0;q<TQ;q++){hs(w+O_L+q*LL,LL,T_LEAF,d,32); int p=c.pos[q]%SZ; for(int l=0;l<DEP;l++,p/=AR){const u8*sb=w+O_P+(NB_-32)*(q*DEP+l); int k=p%AR; memcpy(nd,sb,32*k); memcpy(nd+32*k,d,32); memcpy(nd+32*k+32,sb+32*k,NB_-32-32*k); hs(nd,NB_,T_NODE,d,32);} memcpy(sr+PX+32*q,d,32);}
 hs(sr,L1,T_ROOT,d,168); if(memcmp(d,w+O_S,32))REJ(3) if(MR)lf_coinr(1,d,&c); rmat(c.a,R);
 zs(c.z,&s); if(!fz(resid(w,&c,&s)))REJ(4) wts(&s,wt);
 for(int q=0;q<TQ;q++){u16 col[WW],X[128]; F ks[NS+NL],ac[16]; memcpy(col,w+O_L+q*LL+32,2*WW); X[0]=1; for(int k=0;k<7;k++)for(int i=0;i<1<<k;i++)X[(1<<k)+i]=m16(X[i],c.pos[q]>>k);
  for(int i=0;i<NS+NL;i++){ks[i]=F0; for(int v=0;v<8;v++)ks[i]=fx(ks[i],fm(xp(v),WF[col[8*i+v]]));}
  for(int l=0;l<NL;l++){F t=ks[NS+l]; for(int i=0;i<NS;i++)t=fx(t,fm(ks[i],R[l][i])); for(int i=0;i<DD;i++)t=fx(t,fm(WF[X[i]],ld(w+D_2+16*(l*DD+i)))); if(!fz(t))REJ(5)}
  for(int k=1;k<4;k++){F t=F0; for(int j=0;j<WW;j++)t=fx(t,fm(wt[k][j],WF[col[j]])); for(int i=0;i<DD;i++)t=fx(t,fm(WF[X[i]],ld(w+D_4+16*((15+k)*DD+i)))); if(!fz(t))REJ(5+k)}
  memset(ac,0,256); for(int j=0;j<WW;j++)for(u32 e=col[j];e;e&=e-1)ac[__builtin_ctz(e)]=fx(ac[__builtin_ctz(e)],wt[0][j]);
  for(int i=0;i<16*DD;i++)for(u32 e=m16(X[i/16],1<<i%16);e;e&=e-1)ac[__builtin_ctz(e)]=fx(ac[__builtin_ctz(e)],ld(w+D_4+16*i)); for(int u=0;u<16;u++)if(!fz(ac[u]))REJ(9)}
 lf_why=0; return 1;}
// ---------- wallet prover
#include "blake3.h"
static u16 A64 cf[128][WP*64]; static V PL[128][2*WP],W_[128][2*WP]; static u8 A64 lb[128*LS+64],*salt,*dg[DEP+1],*rnd; static int ch_;
#define RO(a,n) _mm512_rol_epi64(a,n)
#define CHI(o,y,a,b,c,d,e) {V p=a,q=b,r=c,s=d,t=e; o[y]=_mm512_ternarylogic_epi64(p,q,r,0xd2);o[y+1]=_mm512_ternarylogic_epi64(q,r,s,0xd2);o[y+2]=_mm512_ternarylogic_epi64(r,s,t,0xd2);o[y+3]=_mm512_ternarylogic_epi64(s,t,p,0xd2);o[y+4]=_mm512_ternarylogic_epi64(t,p,q,0xd2);}
#define RND(A,E,rc) {V c0=vx3(vx3(A[0],A[5],A[10]),A[15],A[20]),c1=vx3(vx3(A[1],A[6],A[11]),A[16],A[21]),c2=vx3(vx3(A[2],A[7],A[12]),A[17],A[22]),c3=vx3(vx3(A[3],A[8],A[13]),A[18],A[23]),c4=vx3(vx3(A[4],A[9],A[14]),A[19],A[24]);\
 V d0=vx(c4,RO(c1,1)),d1=vx(c0,RO(c2,1)),d2=vx(c1,RO(c3,1)),d3=vx(c2,RO(c4,1)),d4=vx(c3,RO(c0,1));\
 CHI(E,0,vx(A[0],d0),RO(vx(A[6],d1),44),RO(vx(A[12],d2),43),RO(vx(A[18],d3),21),RO(vx(A[24],d4),14)) E[0]=vx(E[0],B64(rc));\
 CHI(E,5,RO(vx(A[3],d3),28),RO(vx(A[9],d4),20),RO(vx(A[10],d0),3),RO(vx(A[16],d1),45),RO(vx(A[22],d2),61))\
 CHI(E,10,RO(vx(A[1],d1),1),RO(vx(A[7],d2),6),RO(vx(A[13],d3),25),RO(vx(A[19],d4),8),RO(vx(A[20],d0),18))\
 CHI(E,15,RO(vx(A[4],d4),27),RO(vx(A[5],d0),36),RO(vx(A[11],d1),10),RO(vx(A[17],d2),15),RO(vx(A[23],d3),56))\
 CHI(E,20,RO(vx(A[2],d2),62),RO(vx(A[8],d3),55),RO(vx(A[14],d4),39),RO(vx(A[15],d0),41),RO(vx(A[21],d1),2))}
AI void kq(V*A){V E[25]; for(int r=24-HR;r<24;r+=2){RND(A,E,RC[r]) RND(E,A,RC[r+1])}}
AI void kq4(V*A){V E[25]; for(int r=24-HR;r<22;r+=2){RND(A,E,RC[r]) RND(E,A,RC[r+1])} RND(A,E,RC[22]) V G[25]; RND(E,G,RC[23]) A[0]=G[0];A[1]=G[1];A[2]=G[2];A[3]=G[3];A[4]=G[4];}
static const long long I8[8]={0,1,2,3,4,5,6,7};
static void prg(const u8*key,u8*o,size_t nb){u64 k[4]; memcpy(k,key,32); V ix=_mm512_mullo_epi64(VL(I8),B64(168)); for(size_t b=0;b<nb;b+=8){V A[25]; for(int i=0;i<25;i++)A[i]=i<4?B64(k[i]):VZ; A[4]=_mm512_add_epi64(B64(b),VL(I8)); A[5]=B64(0x1f50); A[20]=B64(1ULL<<63); kp8(A,HR); for(int i=0;i<21;i++)_mm512_i64scatter_epi64(o+168*b+8*i,ix,A[i],1);}}
AI void tr8(V*a){V b[8]; for(int i=0;i<4;i++)b[2*i]=_mm512_unpacklo_epi64(a[2*i],a[2*i+1]),b[2*i+1]=_mm512_unpackhi_epi64(a[2*i],a[2*i+1]);
 for(int j=0;j<2;j++){V p=_mm512_shuffle_i64x2(b[j],b[2+j],0x88),q=_mm512_shuffle_i64x2(b[j],b[2+j],0xdd),r=_mm512_shuffle_i64x2(b[4+j],b[6+j],0x88),u=_mm512_shuffle_i64x2(b[4+j],b[6+j],0xdd); a[j]=_mm512_shuffle_i64x2(p,r,0x88);a[2+j]=_mm512_shuffle_i64x2(q,u,0x88);a[4+j]=_mm512_shuffle_i64x2(p,r,0xdd);a[6+j]=_mm512_shuffle_i64x2(q,u,0xdd);}}
static void h8(const u8*p,int st,int nb,int nl,u64 l20,u8*o){V A[25]; for(int i=0;i<25;i++)A[i]=VZ; if(nl<21)A[nl]=B64(l20),A[20]=vx(A[20],B64(1ULL<<63)); __mmask8 mk=(1<<(nl-16))-1;
 for(int b=0;b<nb;b++,p+=168){_Pragma("GCC unroll 3") for(int q=0;q<3;q++){V t[8]; _Pragma("GCC unroll 8") for(int i=0;i<8;i++)t[i]=_mm512_maskz_loadu_epi64(q<2?255:mk,p+i*st+64*q); tr8(t); _Pragma("GCC unroll 8") for(int i=0;i<8;i++)if(8*q+i<21)A[8*q+i]=vx(A[8*q+i],t[i]);} kq(A);}
 tr8(A); for(int i=0;i<8;i++)_mm256_storeu_si256((void*)(o+32*i),_mm512_castsi512_si256(A[i]));}
static void enc(int cs){for(int k=6;k>=0;k--)for(int s=0;s<128;s+=2<<k){int d=(128*cs+s)>>k; const u64*a=TWm[0][d&255],*b=TWm[1][d>>8]; V t0=B64(a[0]^b[0]),t1=B64(a[1]^b[1]),t2=B64(a[2]^b[2]),t3=B64(a[3]^b[3]);
  for(int i=s;i<s+(1<<k);i++){const V*x=k==6?PL[i]:W_[i],*y=k==6?PL[i+64]:W_[i+(1<<k)]; V*o=W_[i],*p=W_[i+(1<<k)]; for(int j=0;j<2*WP;j+=2){V l=y[j],h=y[j+1],u=vx3(x[j],AF(l,t0),AF(h,t1)),v=vx3(x[j+1],AF(l,t2),AF(h,t3)); l=vx(l,u);h=vx(h,v);
   if(k){o[j]=u;o[j+1]=v;p[j]=l;p[j+1]=h;} else{u8*q=lb+i*LS+32+64*j; int r=2*WW-64*j; __mmask64 m0=r>=64?~0ULL:(1ULL<<r)-1,m1=r>=128?~0ULL:r<=64?0:(1ULL<<(r-64))-1;
    _mm512_mask_storeu_epi8(q,m0,_mm512_permutex2var_epi8(u,PI0,v));_mm512_mask_storeu_epi8(q+64,m1,_mm512_permutex2var_epi8(u,PI1,v));_mm512_mask_storeu_epi8(q+LS,m0,_mm512_permutex2var_epi8(l,PI0,h));_mm512_mask_storeu_epi8(q+LS+64,m1,_mm512_permutex2var_epi8(l,PI1,h));}}}}
 for(int i=0;i<128;i++){memcpy(lb+i*LS,salt+32*(128*cs+i),32); if(ch_==3&&(i&1))lb[i*LS+32+2*((cs*131+i*7)%WW)]^=1+cs%255;}}
// least nonce for message m (length L, nonce in the last 8 bytes); in = xh|d1..; writes d_i
static int grind(u8*m,size_t L,int tag,int i,int g,u8*in,int bad,Coins*c){if(MR)memcpy(m,in+32*(i-1),32); u64 s[25]={0},w[42]={0}; size_t k=(L-8)/168; for(size_t b=0;b<k;b++){memcpy(w,m+168*b,168); for(int j=0;j<21;j++)s[j]^=w[j]; kp(s,HR);}
 int r=L-168*k,nb=NBK(L)-k; memset(w,0,sizeof w); memcpy(w,m+168*k,r-8); ((u8*)w)[r]=tag; ((u8*)w)[r+1]=0x1f; ((u8*)w)[168*nb-1]|=0x80;
 u32 cv[16],mm[16]; memcpy(cv,B3IV,32); for(int b=0;b<i/2;b++){memcpy(mm,in+64*b,64); b3c(cv,mm,0,64,b?0:B3S,cv);} V C[8],M[16],o[8]; int od=i&1; memcpy(mm,in+32*(i-1),32); for(int j=0;j<8;j++)C[j]=_mm512_set1_epi32(cv[j]),M[j]=_mm512_set1_epi32(mm[j]),M[8+j]=VZ;
 V ev=_mm512_slli_epi32(IOTA16,1),odd=_mm512_add_epi32(ev,_mm512_set1_epi32(1)); V S0[25]; for(int j=0;j<25;j++)S0[j]=B64(j<21?s[j]^w[j]:s[j]); u64 n; for(n=0;;n+=16){V D[2][4]; u32 q=0; for(int h=0;h<2;h++){V A[25]; S0[r/8-1]=vx(B64(s[r/8-1]),_mm512_add_epi64(B64(n+8*h),VL(I8))); _Pragma("GCC unroll 25") for(int j=0;j<25;j++)A[j]=S0[j]; if(nb>1){kp8(A,HR); for(int j=0;j<21;j++)A[j]=vx(A[j],B64(w[21+j]));} kq4(A); for(int j=0;j<4;j++)D[h][j]=A[j]; if(MR)q|=_mm512_testn_epi64_mask(A[4],B64((1ULL<<g)-1))<<8*h;}
  if(!MR){for(int j=0;j<4;j++)M[8*od+2*j]=_mm512_permutex2var_epi32(D[0][j],ev,D[1][j]),M[8*od+2*j+1]=_mm512_permutex2var_epi32(D[0][j],odd,D[1][j]);
  b3c16(C,M,VZ,32+32*od,B3E|B3R,o,0); q=_mm512_testn_epi32_mask(o[0],_mm512_set1_epi32((1u<<g)-1));} if(bad)q=~q&0xffff; if(q){n+=__builtin_ctz(q);break;}}
 memcpy(m+L-8,&n,8); u8 ou[168]; hs(m,L,tag,ou,168); memcpy(in+32*i,ou,32); return MR?lf_coinr(i,ou,c):coin(i,in,c);}
#define TWQ(d) u16 t_=TWR[0][(d)&255]^TWR[1][(d)>>8]; V t0=B8(t_),t1=B8(t_>>8),t2=B8(GM[NU][t_>>8]),t3=vx(t0,t1);
static void quot(const F*x,F tau,u8*m3){static V Qb[NQ][10],E[NQ],pe[256]; static F A64 acc[NQ],mu[1600],mb[1600],nu[1600],Wg[1600],nt[400][16],var[NV][256],gl[256],tp[128]; static u64 Bj[K1][25];
 tp[0]=F1; for(int i=1;i<128;i++)tp[i]=fm(tp[i-1],tau); for(int g=0;g<1600;g++)Wg[g]=fm(tp[g/16],CB[g%16]);
 F cz=F0,c1=F0; for(int i=0;i<108;i++)for(int u=0;u<16;u++){u32 b[4]; for(int k=0;k<4;k++)b[k]=_mm512_test_epi16_mask(VL(&cf[TQ+i][WM+32*k]),_mm512_set1_epi16(1<<u)); if(i<100)mu[16*i+u]=ld(b); else cz=fx(cz,fm(ld(b),fm(xp(i-100),CB[u])));}
 Lk(mu,mb); for(int g=0;g<1600;g++){int l=g/64,y=l/5*320+g%64,X[5]; for(int k=0;k<5;k++)X[k]=y+64*((l+k)%5); nu[g]=fx(fm(Wg[X[4]],mb[X[1]]),fm(Wg[X[3]],mb[X[4]])); cz=fx(cz,fm(Wg[g],fm(mb[X[1]],mb[X[2]]))); c1=fx(c1,fm(Wg[g],fx(mb[g],mb[X[2]])));}
 for(int i=0;i<100;i++)c1=fx(c1,fm(tp[i],lm_ap(&FW,ld(&cf[TQ+i][WM+128])))); for(int b=0;b<400;b++){nt[b][0]=F0; for(int i=1;i<16;i++)nt[b][i]=fx(nt[b][i&(i-1)],nu[4*b+__builtin_ctz(i)]);}
 memset(E,0,sizeof E); for(int j=0;j<K1;j++){u64 a[27],o[25],C[5],*B=Bj[j]; F A64 t[100],e[4]={F0,F0,F0,F0}; int n=nxt(j); for(int i=0;i<108;i++)((u16*)a)[i]=cf[TQ+i][j]; for(int i=0;i<100;i++)((u16*)o)[i]=cf[TQ+i][n];
  for(int k=0;k<5;k++)C[k]=a[k]^a[k+5]^a[k+10]^a[k+15]^a[k+20]; for(int k=0;k<5;k++)for(int y=0;y<5;y++)B[PIx(k,y)]=rol(a[k+5*y]^C[(k+4)%5]^rol(C[(k+1)%5],1),RHO[k+5*y]);
  o[0]^=RC[24-SR+j%SR]; for(int l=0;l<25;l++)o[l]^=B[l]^B[l/5*5+(l+2)%5]; for(int i=0;i<100;i++)t[i]=wf(((u16*)o)[i]); e[0]=fdot(t,tp,100);
  F p=lm_ap(&FW,ld(a+25)),q=F0; for(int i=0;i<200;i++){u8 c=((u8*)B)[i]; p=fx(p,nt[2*i][c&15]); q=fx(q,nt[2*i+1][c>>4]);} e[1]=fx(p,q); E[j]=vm(VL(e),BK(lf_cj[j]));}
 ifft4(E,LA,0); fft4(E,LA,NQ); memset(acc,0,sizeof acc);
 for(int y=0;y<5;y++){for(int j=0;j<NQ;j++)for(int k=0;k<5;k++){u64 b=j<K1?Bj[j][5*y+k]:0; Qb[j][2*k]=_mm512_maskz_mov_epi8(b,CS[j<K1?j:0][0]); Qb[j][2*k+1]=_mm512_maskz_mov_epi8(b,CS[j<K1?j:0][1]);}
  for(int k=0;k<LA;k++)for(int s=0;s<K1;s+=2<<k){TWQ(s>>k) for(int i=s;i<s+(1<<k);i++){V*a=Qb[i],*b=Qb[i+(1<<k)]; for(int j=0;j<10;j+=2){V l=b[j]=vx(b[j],a[j]),h=b[j+1]=vx(b[j+1],a[j+1]); a[j]=vx3(a[j],GMU(l,t0),GMU(h,t2)); a[j+1]=vx3(a[j+1],GMU(l,t1),GMU(h,t3));}}}
  for(int k=LA-1;k>=0;k--)for(int s=0;s<NQ;s+=2<<k){TWQ((NQ+s)>>k) for(int i=s;i<s+(1<<k);i++){V*a=Qb[i],*b=Qb[i+(1<<k)]; for(int j=0;j<10;j+=2){V l=b[j],h=b[j+1],u=a[j]=vx3(a[j],GMU(l,t0),GMU(h,t2)),v=a[j+1]=vx3(a[j+1],GMU(l,t1),GMU(h,t3)); b[j]=vx(l,u);b[j+1]=vx(h,v);}}}
  for(int e=0;e<NQ;e++){F A64 t[20]; for(int k=0;k<5;k++){V*a=Qb[e]+2*((k+1)%5),*b=Qb[e]+2*((k+2)%5),p=GMU(a[0],b[0]),l=vx(p,GMU(GMU(a[1],b[1]),B8(NU))),h=vx(p,GMU(vx(a[0],a[1]),vx(b[0],b[1])));
    l=vx(_mm512_unpacklo_epi64(l,h),_mm512_unpackhi_epi64(l,h)); l=vx(l,_mm512_srli_epi64(l,32)); l=vx(l,_mm512_srli_epi64(l,16)); l=vx(l,_mm512_srli_epi64(l,8)); u64 r=_mm_cvtsi128_si64(_mm512_cvtepi64_epi8(l)); for(int q=0;q<4;q++)t[4*k+q]=fx(IO[r>>16*q&255],IO2[r>>(16*q+8)&255]);}
   acc[e]=fx(acc[e],fdot(t,tp+20*y,20));}}
 for(int e=0;e<NQ;e++){F*p=(F*)(E+e); acc[e]=fx(fm(ZQ[e],fx(fx(acc[e],p[1]),cz)),fx(p[0],c1));} ifft(acc,LA,NQ);
 for(int k=0;k<2;k++)for(int i=0;i<108;i+=4){F A64 m[4]; for(int s=0;s<128;s++){int j=st_pi[k][s]; for(int q=0;q<4;q++)m[q]=j<0?F0:wf(cf[TQ+i+q][j]); pe[s]=VL(m);} ifft4(pe,7,BOFF); memcpy(pe+128,pe,8192); fft4(pe,7,0); fft4(pe+128,7,128);
  for(int q=0;q<4;q++)m[q]=lm_ap(&FW,ld(&cf[TQ+i+q][WM+136+8*k])); V z[2]={vm(VL(m),BK(WF[BOFF>>7])),vm(VL(m),BK(WF[BOFF>>7^1]))}; for(int e=0;e<256;e++){VS(m,vx(pe[e],z[e>>7])); for(int q=0;q<4;q++)var[108*k+i+q][e]=m[q];}}
 for(int i=216;i<NV;i++)for(int e=0;e<256;e++)var[i][e]=i<NV-1?x[i-216]:F1; memset(gl,0,sizeof gl);
 for(int g=0;g<NG;g++){static V s[64],t[2][64]; memset(s,0,4096); for(int r=gs[g];r<gs[g+1];r++){Row*o=st_row+r; int qd=o->a.n&&o->b.n; for(int k=qd?0:2;k<3;k++){Lin*l=k?k>1?&o->c:&o->b:&o->a; V*d=k>1?s:t[k]; if(k<2)memset(d,0,4096);
    for(int i=0;i<l->n;i++){V*p=(V*)var[l->t[i].v],c=BK(l->t[i].c); if(fe(l->t[i].c,F1))for(int e=0;e<64;e++)d[e]=vx(d[e],p[e]); else if(l->t[i].v>=216){c=vm(c,p[0]); for(int e=0;e<64;e++)d[e]=vx(d[e],c);} else for(int e=0;e<64;e++)d[e]=vx(d[e],vm(c,p[e]));}}
   if(qd)for(int e=0;e<64;e++)s[e]=vx(s[e],vm(t[0][e],t[1][e]));} V c=BK(tp[st_row[gs[g]].coin]); for(int e=0;e<64;e++)VS(gl+4*e,vx(VL(gl+4*e),vm(vm(s[e],c),VL(ind[g]+4*e))));}
 ifft(gl,8,0); for(int e=0;e<256;e++)acc[e]=fx(acc[e],gl[e]); F top=acc[K1]; memset(acc+K1+1,0,16*(NQ-K1-1)); fft(acc,LA,0); acc[K1]=top; memcpy(m3,acc,16*(K1+1));}
static Zs s; static F A64 wt[4][WP*64];
static void mkpl(){ for(int i=0;i<128;i++)for(int j=0;j<WP;j++){V a=VL(cf[i]+64*j),b=VL(cf[i]+64*j+32); PL[i][2*j]=_mm512_permutex2var_epi8(a,PE,b); PL[i][2*j+1]=_mm512_permutex2var_epi8(a,PO,b);}}
static void mk2(Coins c,u8*w) {static F A64 pw[NL][N4],ks[N4+NL+4]; rmat(c.a,pw);
  for(int i=0;i<DD;i++){for(int s=0;s<NS+NL;s++)ks[s]=lm_ap(&FW,ld(cf[i]+8*s)); for(int l=0;l<NL;l++)sto(w+D_2+16*(l*DD+i),fx(ks[NS+l],fdot(ks,pw[l],N4)));}}
static void mk4(Coins c,u8*w){ static F A64 T[WP*8][256],f[WP*64]; static int lv[WP*8]; int nl=0; zs(c.z,&s); if(hm==1){for(int j=0;j<K1;j++)s.L[j]=fm(s.L[j],hk); s.za=fm(s.za,hk);} if(hm==4){s.L[hs_]=fx(s.L[hs_],hk); s.L[hl]=fx(s.L[hl],hk);} wts(&s,wt); u8*m=w+D_4;
 for(int g=0;g<WP*8;g++)if(8*g<K1||(8*g+7>=WM&&8*g<WM+128)){lv[nl++]=g; for(int i=1;i<256;i++)T[g][i]=fx(T[g][i&(i-1)],wt[0][8*g+__builtin_ctz(i)]);}
 for(int i=0;i<DD;i++){for(int u=0;u<16;u++){u64 k[WP]; for(int j=0;j<WP;j++)k[j]=_mm512_test_epi8_mask(PL[i][2*j+(u>>3)],B8(1<<(u&7))); F a=F0; for(int q=0;q<nl;q++)a=fx(a,T[lv[q]][((u8*)k)[lv[q]]]); sto(m+16*(16*i+u),a);}
  for(int j=0;j<WT;j++)f[j]=wf(cf[i][j]); for(int k=1;k<4;k++)sto(m+16*((15+k)*DD+i),fdot(f,wt[k],WT));}
}
#define LP(i) {double t_=now(); lf_tm[i]+=t_-t0; t0=t_;}
void lf_prove(const F*x,u16 (*cell)[KC],const u8*coins32,u8*w,int cheat){enum{NR_=((32*128*NCS+2*DD*WP*64)/168+8)&~7}; double t0=now(); ch_=cheat;
 if(!rnd){rnd=big(168L*NR_+64); long n=128*NCS; for(int l=0;l<=DEP;l++,n/=AR)dg[l]=big(32*n+4096); for(int i=0;i<128;i++)lb[i*LS+LL]=T_LEAF,lb[i*LS+LL+1]=0x1f,lb[i*LS+LS-1]|=0x80;}
 u8 in[160],key[32]; Coins c; memcpy(w+O_X,x,16*NX); lf_xh(w,in); memcpy(rnd,coins32,32); memcpy(rnd+32,in,32); memcpy(rnd+64,cell,2*KC*WM); for(int j=0;j<K1;j++)memset(rnd+64+2*KC*j+200,0,16); b3(key,32,rnd,64+2*KC*WM);
 prg(key,rnd,NR_); salt=rnd+2*DD*WP*64; memcpy(cf,rnd,2*DD*WP*64); for(int i=0;i<KC;i++){u16*p=cf[TQ+i]; for(int j=i<100?0:K1;j<WM;j++)p[j]=cell[j][i]; for(int j=WM+152;j<WT;j++)p[j]=0;}
 mkpl(); LP(0)
 for(int s=0;s<NCS;s++){if(hm==3){enc(s/(SZ/128)*(SZ/128)); for(int i=1;i<128;i++)memcpy(lb+i*LS,lb,LL);} else enc(s); for(int i=0;i<128&&128*s+i<MM_;i+=8)h8(lb+i*LS,LS,NBK(LL),21,0,dg[0]+32*(128*s+i));}
 {long n=MM_/AR; for(int l=1;l<=DEP;l++,n/=AR)for(int i=0;i<n;i+=8)h8(dg[l-1]+NB_*i,NB_,1,4*AR,T_NODE|0x1f00,dg[l]+32*i);}
 {u8 rm[32+32*TQ],o[168]; memcpy(rm,in,32); memcpy(rm+PX,dg[DEP],32*TQ); hs(rm,L1,T_ROOT,o,168); memcpy(in+32,o,32); if(MR)lf_coinr(1,o,&c); else coin(1,in,&c);} LP(1)
 mk2(c,w); if(cheat==4)w[D_2+16*(DD+30)]^=1; grind(w+O_2,L2,T_M2,2,G2,in,0,&c); LP(2)
 quot(x,c.tau,w+D_3); if(hm==5){F cz=F0; for(int j=0;j<K1;j++){u16 a[8]; for(int i=0;i<8;i++)a[i]=cf[TQ+100+i][j]; sto(w+D_3+16*j,lm_ap(&FW,ld(a)));} for(int i=100;i<108;i++)for(int u=0;u<16;u++){u32 b[4]; for(int k=0;k<4;k++)b[k]=_mm512_test_epi16_mask(VL(&cf[TQ+i][WM+32*k]),_mm512_set1_epi16(1<<u)); cz=fx(cz,fm(ld(b),fm(xp(i-100),CB[u])));} sto(w+D_3+16*K1,cz);} if(!grind(w+O_3,L3,T_M3,3,G3,in,0,&c))abort(); LP(3)
 if(hm==1||hm==4){hk=F1; mk4(c,w); F r1=resid(w,&c,&s); hk=xp(1); mk4(c,w); F r2=resid(w,&c,&s); if(hm==4)r2=fm(r2,finv(hk)); F al=fm(fx(r1,r2),finv(fx(F1,hk))); hk=fm(fx(r1,al),finv(al));}
 mk4(c,w); if((hm==1||hm==4)&&!fz(resid(w,&c,&s)))puts("unsolved"); u8*m=w+D_4;
 if(cheat==2){u8*p=m+256*(TQ+100); sto(p,fx(ld(p),resid(w,&c,&s)));} if(cheat==5)m[16*(16*DD+3)]^=1; if(cheat==6)m[16*(17*DD+2)]^=1; if(cheat==9)m[16*19]^=1;
 if(cheat==8){F P[128],d=F0,t=F1; for(int e=0;e<128;e++){u16 v=1; for(int k=0;k<DD-1;k++)v=m16(v,e^(k%TQ*SZ+k/TQ)); P[e]=WF[v];} ifft(P,7,0); for(int i=0;i<100;i++)d=fx(d,fm(t,P[TQ+i])),t=fm(t,c.tau);
  d=fm(fm(resid(w,&c,&s),s.za),finv(d)); for(int i=0;i<DD;i++){u8*p=m+16*(16*DD+i); sto(p,fx(ld(p),fm(d,P[i])));}} LP(4)
 grind(w+O_4,L4,T_M4,4,G4,in,cheat==7,&c); if(!MR)memcpy(w+O_S,in+32,128); LP(5)
 for(int q=0;q<TQ;q++){int p=c.pos[q]; enc((hm==3?q*SZ:p)/128); memcpy(w+O_L+q*LL,lb+(hm==3?0:p%128)*LS,LL); for(int l=0;l<DEP;l++,p/=AR){u8*o=w+O_P+(NB_-32)*(q*DEP+l),*n=dg[l]+32*(p-p%AR); int k=p%AR; memcpy(o,n,32*k); memcpy(o+32*k,n+32*k+32,NB_-32-32*k);}} LP(6)}
