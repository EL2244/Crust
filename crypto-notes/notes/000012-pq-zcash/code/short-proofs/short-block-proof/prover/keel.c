// The keel (Section A.1), on the inner commitment of the short batch proof.
// A symbol is 17 or 16 lanes. Entry r<32 has byte r%8 of lanes 4(r/8)..4(r/8)+3 as its coordinates; entries 32 and 33 are the halves of lane 16.
// Column 4I+a of B_1 is call a of the leaf coefficient I. Level 2 stacks the four a; level i>2 stacks bits 3 and 4 of the index of level i-1.
#include "inner_commit.c"
#include "blake3.h"
#include "block.h"
extern size_t ob_sz[8]; extern int ob_calls[2];
Shape ks; long kl_k[9],kl_N[9]; u8 kl_id[9][32]; u32 kl_u[9][8][34]; int kl_word,kl_drop,kb_calls,kb_why; size_t kb_sz[8]; double kb_tm[8];
void(*kl_log)(int,u32,const u64*); int(*kl_skip)(int,u32); void(*kl_hook)(int,void*);
static int kx[9],kd[9],top[9]; static V*KB[10][2],*KE[9][2],*TN[9],O2[4],O4[4],RP; static u8*TG[9]; static u64 TR[9][8]; static F EK[4][256],UK[9][8][34],*KA[10],*KD_[10],*KW; static u32 KG[8]; static LM co;
AI F e32(u32 x){return fx(fx(EK[0][x&255],EK[1][x>>8&255]),fx(EK[2][x>>16&255],EK[3][x>>24]));}
AI F ent(const u64*s,int r){const u8*p=(const u8*)s; if(r>31)return e32(((const u32*)s)[r]); p+=r/8*32+r%8; return e32(p[0]|p[8]<<8|p[16]<<16|(u32)p[24]<<24);}
static void*lazy(size_t n){void*p=mmap(0,n+65536,3,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0); madvise(p,n,MADV_HUGEPAGE); return p;}
void kb_init(int ln){pc_g0=ks.g;pc_b=ks.b;ob_bh=ks.bh; sb_init(ln); pc_init(ln); ob_init(ks.lay[0],ks.lay[1],ks.lay[2],ks.lay[3]); b3(KG,32,"short block tag",15); lm_make(&co,inv);
 for(int k=0;k<4;k++)for(int a=1;a<256;a++)EK[k][a]=fx(EK[k][a&(a-1)],TF[8*k+__builtin_ctz(a)]);
 for(int j=0;j<4;j++)for(int r=0;r<8;r++)((u64*)(O2+j))[r]=TW[0][16*r][j],((u64*)(O4+j))[r]=TW[0][32*r][j]; for(int i=0;i<64;i++)((u8*)&RP)[i]=(i&8)+i%4*2+(i>>2&1);
 int l=ks.l; if(l==1||ks.J>8)abort(); ks.cp[1]=tq[0]; for(int i=1;i<=l;i++){kx[i]=LN+8-2*i; kl_k[i]=(long)PCH<<kx[i]; kl_N[i]=i>1?kl_k[i]<<ks.lr[i]:4L*nco[0]<<lk[0]; long n=kl_N[i]/128; kd[i]=__builtin_ctzl(n/ks.cp[i]); if((long)ks.cp[i]<<kd[i]!=n||kx[i]<5)abort();
  TG[i]=lazy(kl_N[i]+1024); TN[i]=lazy(128*n+4096); if(i>1)for(int h=0;h<2;h++)KB[i][h]=lazy(64*kl_k[i]),KE[i][h]=lazy(64*kl_N[i]+(64L<<(PLC+kx[i]))); if(i>1)KA[i]=lazy(16*kl_k[i]),KD_[i]=lazy(16*kl_k[i]);}
 if(l){KB[l+1][0]=lazy(32*kl_k[l]); KA[l+1]=lazy(16*kl_k[l]); KD_[l+1]=lazy(16*kl_k[l]); KW=lazy(32*kl_k[l]+1024*l+16384);}}
void kb_header(Tr*t){int p[4]={0x6b62,LN,HR,NCO0}; ob_reset(t->ver); tr_pub(t,p,16); tr_pub(t,pc_par,64); tr_pub(t,&ks,sizeof ks);}
void kb_commit(Tr*t,const V*IN){double t0=now(); if(t->ver)pc_vroot(t); else pc_commit(t,IN); if(!t->ver)kb_tm[0]=now()-t0;}
// ---- tags: the first byte of G(id, y, level, symbol)
u8 kl_tag(int i,u32 y,const u64*s){u32 m[48]={0},c[16]; int n=i>1?128:136; memcpy(m,kl_id[i-1],32); m[8]=y;m[9]=i; memcpy(m+10,s,n); b3c(KG,m,0,64,B3K|B3S,c); b3c(c,m+16,0,64,B3K,c); b3c(c,m+32,0,n-88,B3K|B3E|B3R,c); return c[0];}
static u64 gs=0x9E3779B97F4A7C15ULL;
// symbols x (lanes 0..7) and z (8..15) at the positions y
static void tag16(int i,const V*x,const V*z,V y){const int nl=i>1?16:17; V m[48],c[8],ev=_mm512_slli_epi32(IOTA16,1),od=_mm512_add_epi32(ev,_mm512_set1_epi32(1)); for(int k=0;k<8;k++)m[k]=_mm512_set1_epi32(((u32*)kl_id[i-1])[k]),c[k]=_mm512_set1_epi32(KG[k]); m[8]=y;m[9]=_mm512_set1_epi32(i);
 for(int k=0;k<nl;k++)m[10+2*k]=_mm512_permutex2var_epi32(x[k],ev,z[k]),m[11+2*k]=_mm512_permutex2var_epi32(x[k],od,z[k]); for(int k=10+2*nl;k<48;k++)m[k]=ZV;
 b3c16(c,m,ZV,64,B3K|B3S,c,0); b3c16(c,m+16,ZV,64,B3K,c,0); b3c16(c,m+32,ZV,8*nl-88,B3K|B3E|B3R,c,0); for(int k=0;k<16;k++)TG[i][((u32*)&y)[k]]=((u32*)c)[k];
 if(kl_log||kl_skip)for(int k=0;k<16;k++){u32 p=((u32*)&y)[k]; u64 s[17]; for(int l=0;l<nl;l++)s[l]=((u64*)((k<8?x:z)+l))[k&7]; if(kl_skip&&kl_skip(i,p)){gs^=gs<<13;gs^=gs>>7;gs^=gs<<17; TG[i][p]=gs>>32;} else if(kl_log)kl_log(i,p,s);}}
// c[u] = symbols 4p+u of level 1, for the leaves p=8(R+r)+j in qwords r
static void sym1(long R,int j,V(*c)[20]){V t[4],m[3][4]; u32 x=16*R+2*j; tw(x,t); UN for(int k=0;k<4;k++)m[0][k]=vx(t[k],O2[k]); tw(2*x,t); UN for(int k=0;k<4;k++)m[1][k]=vx(t[k],O4[k]); tw(2*x+2,t); UN for(int k=0;k<4;k++)m[2][k]=vx(t[k],O4[k]);
 for(int a=0;a<4;a++){memcpy(c[a],EP(R,3*a)+8*j,512); memcpy(c[a]+8,EP(R,3*a+1)+8*j,512); UN for(int k=0;k<4;k++)c[a][16+k]=_mm512_and_si512(_mm512_srli_epi64(EP(R,SL)[8*j+k],16*a),BQ(65535));}
 for(int v=0;v<20;v+=4){b4(c[0]+v,c[2]+v,m[0],x>>16);b4(c[1]+v,c[3]+v,m[0],x>>16);b4(c[0]+v,c[1]+v,m[1],x>>15);b4(c[2]+v,c[3]+v,m[2],x>>15);}
 for(int a=0;a<4;a++)c[a][16]=_mm512_shuffle_epi8(vx(vx3(c[a][16],_mm512_slli_epi64(c[a][17],16),_mm512_slli_epi64(c[a][18],32)),_mm512_slli_epi64(c[a][19],48)),RP);}
static void sym(int i,long y,u64*s){if(i==1){V c[4][20]; sym1(y>>5&~7L,y>>2&7,c); for(int l=0;l<17;l++)s[l]=((u64*)(c[y&3]+l))[y>>5&7];} else for(int l=0;l<16;l++)s[l]=((u64*)(KE[i][l/8]+(y>>6)*64+8*(y&7)+l%8))[y>>3&7];}
// rows 0..no-1 of a transform on 2^k rows of which nz are not zero
static void pf(V*p,int k,u32 a,long nz,long no){if(no<=0||!k)return; long h=1L<<(k-1); if(nz>h&&no>=2*h){rec(p,k,a,8,0);return;} if(nz>h)r2(p,h,a>>(k-1),8); else if(no>h)memcpy(p+8*h,p,512*nz); if(nz>h)nz=h; pf(p,k-1,a,nz,no); pf(p+8*h,k-1,a+h,nz,no-h);}
static void tags(int i){V r8=_mm512_setr_epi32(0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,7),hi=_mm512_setr_epi32(0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1); long nr=kl_N[i]/8;
 if(i==1){for(long R=0;R<nr/4;R+=8)for(int j=0;j<8;j++){V c[4][20],y=_mm512_add_epi32(_mm512_add_epi32(_mm512_slli_epi32(r8,5),hi),_mm512_set1_epi32(32*R+4*j)); sym1(R,j,c); tag16(1,c[0],c[1],y); tag16(1,c[2],c[3],_mm512_add_epi32(y,_mm512_set1_epi32(2)));} return;}
 int K=PLC+kx[i]-3; long nz=kl_k[i]/8; for(long b=0;b<nr;b+=1L<<K){for(int h=0;h<2;h++){V*p=KE[i][h]+8*b; memcpy(p,KB[i][h],512*nz); memset(p+8*nz,0,512*((1L<<K)-nz)); pf(p,K,b,nz,nr-b);}
  for(long R=b;R<b+(1L<<K)&&R<nr;R+=8){for(int h=0;h<2;h++)low8(KE[i][h]+8*R,0,8,0),last3(KE[i][h]+8*R,R,8);
   for(int j=0;j<8;j+=2){V x[32]; for(int u=0;u<2;u++)for(int h=0;h<2;h++)memcpy(x+16*u+8*h,KE[i][h]+8*(R+j+u),512); tag16(i,x,x+16,_mm512_add_epi32(_mm512_add_epi32(_mm512_slli_epi32(r8,3),hi),_mm512_set1_epi32(8*R+j)));}}}}
static V*tlev(int i,int v){V*p=TN[i]; for(long n=kl_N[i]/128;v>0;v--,n/=2)p+=n; return p;}
static void ttree(int i){long n=kl_N[i]/128; for(long x=0;x<n;x+=8){V m[16]; UN for(int j=0;j<8;j++)m[j]=VL(TG[i]+128*(x+j)),m[8+j]=VL(TG[i]+128*(x+j)+64); t8(m);t8(m+8); sp8(m,16,D_TAG+i,m); t8(m); memcpy(TN[i]+x,m,512);} up(TN[i],n,kd[i]); ob_hash((u64*)tlev(i,kd[i]),8*ks.cp[i],D_TAGTOP+i,TR[i],-1);}
// the outer proof opens the tag tree at y and checks the byte
static void otag(Tr*t,int i,long y,u8 tg){int P=!t->ver; u64 d[8]; long x=y>>7; if(top[i]<0){top[i]=ob_msg(P?(u64*)tlev(i,kd[i]):0,8*ks.cp[i],D_TAGTOP+i,0); ob_pub(top[i],TR[i]); kb_calls+=8*ks.cp[i]/17+1;}
 int id=ob_msg(P?(u64*)(TG[i]+128*x):0,16,D_TAG+i,d),c=ob_last(id); for(int v=0;v<kd[i];v++,x>>=1){u64*s=(u64*)(tlev(i,v)+(x^1)); c=ob_node(!P?0:x&1?s:d,x&1?d:s,c,x&1,d);} ob_link(c,top[i],8*x); if(!(kl_drop&1))ob_tag(id,y&127),ob_close(IO[tg]); kb_calls+=1+kd[i];}
// ---- fingerprints: four planes of u_i times eight columns
static V MU[2][272];
static void mku(int i){static F w[2][1088]; for(int b=0;b<(i>1?1024:1088);b++){int s=sgb(b),r=s/32>47?s/32-16:s/32; u8 o[32]={0}; for(int j=0;j<ks.J;j++){u32 c=fu(lm_ap(&co,fm(UK[i][j][r],TF[s%32]))); for(int k=0;k<4;k++)o[8*k+j]=c>>8*k;} memcpy(w[0]+b,o,16);memcpy(w[1]+b,o+16,16);} mkm(MU[0],w[0],17);mkm(MU[1],w[1],17);}
AI void fp(const V*x,const int nl,V*o){V p[17]; UN for(int l=0;l<nl;l++)p[l]=_mm512_permutexvar_epi8(PM,x[l]); UN for(int h=0;h<2;h++){V a[16]; const V*M=MU[h]; UN for(int i=0;i<16;i++)a[i]=nl&1?AF(p[16],M[256+i]):ZV; for(int l=0;l<16;l+=2){UN for(int i=0;i<16;i++)a[i]=vx3(a[i],AF(p[l],M[16*l+i]),AF(p[l+1],M[16*l+16+i]));} o[2*h]=h8(a);o[2*h+1]=h8(a+8);}}
static void rowof(int i,long r,V*x){memcpy(x,KB[i][0]+8*r,512);memcpy(x+8,KB[i][1]+8*r,512);}
static void print_(int i,const V*IN){mku(i); if(i==1){for(long ti=0;ti<(long)PCH<<(LN-3);ti++)for(int g=0;g<64;g++)fp(IN+(ti*64+g)*25,17,KB[2][g>>1&1]+8*(((ti%PCH<<(LN-3))+ti/PCH)*16+g/4)+4*(g&1)); return;}
 for(long r=0;r<kl_k[i]/8;r++){V x[16]; rowof(i,r,x); fp(x,16,i<ks.l?KB[i+1][r>>1&1]+8*(r>>2)+4*(r&1):KB[i+1][0]+4*r);}}
AI F last(int j,long I){const u8*p=(u8*)(KB[ks.l+1][0]+4*(I>>3))+8*(I&7)+j; return e32(p[0]|p[64]<<8|p[128]<<16|(u32)p[192]<<24);}
// ---- the tie to the table
static u32 KP[9][128]; static u64 KS[9][128][16]; static F *PS_,*LA_,*ps[9],*pi[9];
static F kr(Tr*t,F*c,F*v){tr_send(t,c,2); F r=tr_ch(t,1); *v=fx(c[0],fm(r,fx(fx(*v,c[1]),fm(r,c[1])))); return r;}
static void scm(const F*a,const F*d,long n,long st,F*c){for(long i=0;i<n;i+=2)for(long q=0;q<st;q++){F x=a[i*st+q],y=d[i*st+q]; c[0]=fx(c[0],fm(x,y)); if(i+1<n)x=fx(x,a[(i+1)*st+q]),y=fx(y,d[(i+1)*st+q]); c[1]=fx(c[1],fm(x,y));}}
static void scf(F*a,long n,long st,F r){for(long i=0;i<n;i+=2)for(long q=0;q<st;q++){F x=a[i*st+q],y=i+1<n?a[(i+1)*st+q]:F0; a[i/2*st+q]=fx(x,fm(r,fx(x,y)));}}
// B[c][s] = symbol s (capacity included) of the calls whose kept bits are c, folded over the bound bits
static void infold(const V*IN,int nk,F(*B)[52]){long H=kl_k[ks.l]/8; int nh=LN+3-nk; F e[8],*eh=malloc(16L<<(nh+PLC)); u64*M=malloc(128*H); static F s[50][32]; eql(R3+2,3,e); eql(R3+nk+3,nh+PLC,eh);
 for(long x=0;x<H;x++){F w[8]; for(int i=0;i<8;i++)w[i]=fm(eh[x],e[i]); for(int h=0;h<2;h++)VS(M+16*x+8*h,AF(BQ(0x0102040810204080ULL),_mm512_permutexvar_epi8(PM,_mm512_permutex2var_epi64(VL(w),h?HI_:LO_,VL(w+4)))));}
 for(int c=0;c<1<<nk;c++){{static V ac[25][16]; memset(ac,0,sizeof ac);
#define CALL(x) (IN+((((((x)&((1<<nh)-1))<<nk|c)>>6)*PCH+((x)>>nh))*64+((((x)&((1<<nh)-1))<<nk|c)&63))*25)
   for(long x=0;x<H;x++){const V*p=CALL(x),*q=CALL(x+2<H?x+2:x); const u64*m=M+16*x;
    for(int l=0;l<25;l++){_mm_prefetch((char*)(q+l),_MM_HINT_T0); V y=AF(BQ(0x8040201008040201ULL),_mm512_permutexvar_epi8(PM,p[l])); UN for(int j=0;j<16;j++)ac[l][j]=vx(ac[l][j],AF(y,BQ(m[j])));}}
   for(int l=0;l<25;l++)for(int z=0;z<64;z++){int b=sgb(64*l+z); u8*d=(u8*)&s[b/32][b%32]; UN for(int q=0;q<16;q++)d[q]=((u8*)(ac[l]+q))[z];}}
  for(int r=0;r<50;r++)B[c][r]=fdot(s[r],TF,32);} free(eh);free(M);}
static void tie(Tr*t,const V*IN,int id){int l=ks.l,J=ks.J,P=!t->ver,nk=2*l-2; long kw=kl_k[l]/4,n=8+kw; for(int i=2;i<=l;i++)n+=32+ks.t[i]; static F*co_; if(!co_)co_=malloc(16*n); tr_xof(t,1,co_,n); PS_=co_;LA_=co_+8; F*p=LA_+kw,v=F0,c[2],X[4];
 for(int i=2;i<=l;i++){ps[i]=p;pi[i]=p+32;p+=32+ks.t[i]; for(int r=0;r<32;r++)if(r%8>=J||kl_drop&8)ps[i][r]=F0;} for(int m=0;m<4;m++)X[m]=uf(1<<m);
 F*w=malloc(16*J*kw); for(int j=0;j<J;j++)for(long I=0;I<kw;I++){w[j*kw+I]=fm(PS_[j],LA_[I]); if(P)v=fx(v,fm(w[j*kw+I],KW[j*kw+I]));} if(P&&kl_hook)kl_hook(3,&v); tr_send(t,&v,1); if(!(kl_drop&2))ob_term(id,0,w,J*kw),ob_close(v); free(w); F nu=tr_ch(t,0); v=fm(v,nu);
 for(int i=2;i<=l;i++)for(int s=0;s<ks.t[i];s++){F x=F0; for(int r=0;r<32;r++)x=fx(x,fm(ps[i][r],ent(KS[i][s],r))); v=fx(v,fm(x,pi[i][s]));}
 static F B[1024][52],W[2][8][1024],C[8][1024]; F a[10];
 if(P){static V M[256]; static F W0_[1024]; for(long I=0;I<kl_k[l];I++){F x=F0; for(int j=0;j<J;j++)x=fx(x,fm(PS_[j],last(j,I))); KD_[l+1][I]=x; KA[l+1][I]=fm(nu,fm(LA_[I>>2],X[I&3]));}
  for(int i=2;i<=l;i++){for(int b=0;b<1024;b++)W0_[b]=fm(ps[i][sgb(b)/32],TF[sgb(b)%32]); mkm(M,W0_,16); for(long r=0;r<kl_k[i]/8;r++){V x[16]; rowof(i,r,x); lin(x,16,M,(V*)(KD_[i]+8*r));}
   int kb=PLC+kx[i]; u32 q[128]; F b[128]; for(int s=0;s<ks.t[i];s++){int k=s; for(;k&&q[k-1]>KP[i][s];k--)q[k]=q[k-1],b[k]=b[k-1]; q[k]=KP[i][s];b[k]=pi[i][s];} memset(KA[i],0,16*kl_k[i]);
   for(int s=0,e;s<ks.t[i];s=e){for(e=s;e<ks.t[i]&&q[e]>>kb==q[s]>>kb;e++); tq_(SB,kb,q[s]>>kb<<kb,q+s,b+s,e-s,0); for(long x=0;x<kl_k[i];x++)KA[i][x]=fx(KA[i][x],SB[x]);}}}
 // bits 2 to 4 of the index, then those above the stacks
 for(int m=0,nc=PLC+kx[l];m<nc;m++){c[0]=c[1]=F0; for(int f=0;f<2;f++){F r; if(f)r=R3[m<3?m+2:m+nk]=kr(t,c,&v); if(P)for(int i=2;i<=l+1;i++){long st=m<3||i>l?1:1<<2*(l-i),u=kl_k[i>l?l:i]/st; u=m<3?u>>m:((u>>3)+(1L<<(m-3))-1)>>(m-3); if(f)scf(KA[i],u,st,r),scf(KD_[i],u,st,r); else scm(KA[i],KD_[i],u,st,c);}}}
 if(P){infold(IN,nk,B); for(int j=0;j<J;j++){W[0][j][0]=fm(PS_[j],KA[l+1][0]); for(int x=0;x<1<<nk;x++){F s=F0; for(int r=0;r<34;r++)s=fx(s,fm(UK[1][j][r],B[x][r<32?r:r+16])); C[j][x]=s;}}
  for(int i=l,o=0;i>1;i--,o^=1)for(int x=0;x<1<<2*(l-i);x++)for(int r=0;r<32;r++)if(r%8<J){F s=fm(ps[i][r],KA[i][x]); for(int j=0;j<J;j++)s=fx(s,fm(UK[i][j][r],W[o][j][x])); W[o^1][r%8][4*x+r/8]=s;}}
 for(int m=0;m<nk;m++){F(*Z)[1024]=W[l-1&1]; c[0]=c[1]=F0; if(P)for(int j=0;j<J;j++)scm(Z[j],C[j],1<<(nk-m),1,c); F r=R3[m<2?m:m+3]=kr(t,c,&v); if(P){for(int j=0;j<J;j++)scf(Z[j],1<<(nk-m),1,r),scf(C[j],1<<(nk-m),1,r); scf(B[0],1<<(nk-m),52,r);}}
 if(P)for(int j=0;j<J;j++)a[j]=W[l-1&1][j][0];
 else{F r[32],e[32],*q=malloc(16L<<(PLC+kx[l])),x=F0; for(int i=l;i>1;i--){memcpy(r,R3+2,48); memcpy(r+3,R3+2*i+1,16*(PLC+kx[i]-3));
   if(i==l){eql(r,PLC+kx[l],q); for(long I=0;I<kl_k[l];I++)x=fx(x,fm(q[I],fm(LA_[I>>2],X[I&3]))); for(int j=0;j<J;j++)a[j]=fm(fm(nu,x),PS_[j]);}
   eql(r+kx[i],PLC,e); x=F0; for(int s=0;s<ks.t[i];s++){F y=pi[i][s],z[32],u=F0; for(int b=0;b<kx[i];b++)y=fm(y,fx(F1,fm(r[b],fx(F1,om(KP[i][s]>>b))))); z[0]=F1; for(int b=0;b<PLC;b++)for(int k=0;k<1<<b;k++)z[k+(1<<b)]=fm(z[k],om(KP[i][s]>>(kx[i]+b))); for(int k=0;k<PCH;k++)u=fx(u,fm(z[k],e[k])); x=fx(x,fm(y,u));}
   F b[8]={F0,F0,F0,F0,F0,F0,F0,F0}; eql(R3+(i>2?2*i-1:0),2,e); for(int k=0;k<32;k++)if(k%8<J){F s=fm(ps[i][k],x); for(int j=0;j<J;j++)s=fx(s,fm(UK[i][j][k],a[j])); b[k%8]=fx(b[k%8],fm(s,e[k/8]));} memcpy(a,b,128);} free(q);}
 for(int r=0;r<34;r++){F s=F0; for(int j=0;j<J;j++)s=fx(s,fm(UK[1][j][r],a[j])); K3[r<32?r:r+16]=s;} memcpy(S3,B[0],800); v3=v; if(kl_drop&16)memset(K3,0,sizeof K3),v3=F0;}
void kb_keel(Tr*t,const V*IN){int l=ks.l,J=ks.J,P=!t->ver; size_t s0=t->n; double t0=now(); memset(K3,0,sizeof K3);memset(S3,0,sizeof S3);memset(R3,0,sizeof R3); v3=F0; kb_calls=0; kb_sz[0]=kb_sz[1]=0; if(!l)return; memcpy(kl_id[0],t->st,32);
 for(int i=1;i<=l;i++){top[i]=-1; if(P){tags(i); if(kl_hook)kl_hook(100+i,TG[i]); ttree(i);} tr_sendb(t,TR[i],64); t->mn=ks.b; F o[68]; tr_xof(t,0,o,68); memcpy(kl_u[i],o,1088); memcpy(kl_id[i],t->st,32); for(int j=0;j<J;j++)for(int r=0;r<34;r++)UK[i][j][r]=e32(kl_u[i][j][r]); if(P){print_(i,IN); if(kl_hook)kl_hook(200+i,KB[i+1][0]);}}
 long kw=kl_k[l]/4; if(P)for(int j=0;j<J;j++)for(long I=0;I<kw;I++){F x=F0; for(int m=3;m>=0;m--)x=fx(fm(x,uf(2)),last(j,4*I+m)); KW[j*kw+I]=x;} if(P&&kl_hook)kl_hook(2,KW); int id=kl_word=ob_hide(t,KW,2*J*kw); kb_calls+=2*J*kw/17+1;
 F o[512],*p=o; int n=0; for(int i=2;i<=l;i++)n+=ks.t[i]; tr_xof(t,ks.g|64,o,n);
 for(int i=2;i<=l;i++)for(int s=0;s<ks.t[i];s++){u64*q=KS[i][s]; long y=KP[i][s]=fu(*p++)%kl_N[i]; if(P)sym(i,y,q); else memset(q,0,128); if(P&&kl_hook)kl_hook(1,q); for(int k=0;k<16;k++)tr_sendb(t,q+k,J); otag(t,i,y,kl_tag(i,y,q));}
 double t1=now(); tie(t,IN,id); if(P)kb_tm[1]=t1-t0,kb_tm[2]=now()-t1; kb_sz[0]=t->n-s0;}
// step 4: a uniform set of strata, and one of the four positions above each leaf
static int keel_words(){return ks.l?ks.t[1]:0;}
static void keel_spots(Tr*t,const F*o){if(!ks.l)return; size_t s0=t->n; int n=ks.t[1],st[512]; static u64 s[128][17]; static F Y[4][6400]; u32 y[128]; F p[34]; for(int i=0;i<tq[0];i++)st[i]=i;
 for(int i=0;i<n;i++){int k=i+(fu(o[i])>>2)%(tq[0]-i),x=st[k]; st[k]=st[i];st[i]=x; y[i]=4*QP[0][x]+(fu(o[i])&3); if(!t->ver){sym(1,y[i],s[i]); if(kl_hook)kl_hook(4,s[i]);} tr_sendb(t,s[i],136);}
 tr_xof(t,0,p,34); memset(Y,0,sizeof Y); for(int a=0;a<4;a++)for(int r=0;r<34;r++)for(int b=0;b<32;b++)Y[a][r<32?64*(24*a+r/8*4+b/8)+8*(r%8)+b%8:64*(96+b/8)+8*(2*a+r-32)+b%8]=fm(p[r],TF[b]); ob_kprof(Y[0]);
 for(int i=0;i<n;i++){F w[4]={F1,om(y[i]),om(y[i]>>1)},x=F0; w[3]=fm(w[1],w[2]); for(int r=0;r<34;r++)x=fx(x,fm(p[r],ent(s[i],r))); if(!(kl_drop&4))ob_kleaf(LI[0][st[i]],w),ob_close(x); otag(t,1,y[i],kl_tag(1,y[i],s[i]));} kb_sz[1]=t->n-s0;}
int kb_finish(Tr*t,const V*IN,const F*rcl,F*Sin,F*Sout,F*Uin,F*Uout,F v){static Wt w1,w2; static F s1[1600],s2[1600]; size_t a=t->n; double t0=now();
 if(t->ver){kb_why=!sb_verify(t,rcl,Uin,Uout,v,&w1,s1,&w2,s2)?1:!pc_verify(t,&w1,&w2,sb_U[0],sb_U[1],sb_v[0],sb_v[1])?2:!ob_verify(t)?3:t->bad?4:0; return !kb_why;}
 sb_prove(t,IN,rcl,Sin,Sout,Uin,Uout,v,&w1,&w2); kb_sz[2]=t->n-a; kb_tm[3]=now()-t0; a=t->n; t0=now(); pc_open(t,IN,&w1,&w2,sb_U[0],sb_U[1],sb_S[0],sb_S[1]); kb_sz[3]=t->n-a-kb_sz[1]; kb_tm[4]=now()-t0; a=t->n; t0=now(); ob_prove(t); kb_sz[4]=t->n-a; kb_tm[5]=now()-t0; return 1;}
