// commit.h: shapes, oracle G, transcript, commitment, g, z, openings
#include "circuit.h"
#include "kernels.h"
#include <map>
#include <array>
#ifndef GS
#define GS 18,18,18,18,18,18,20
#endif
constexpr int NB=BETA+1,KK=13312,ZL=14336,MP=MD+64&-64,GL=KK+MD+1,TP=TQ+7&-8,NLF=TQ>64?131072:65536,L3=BETA>15?7:6,M3=1<<L3,NC=4*BETA,NU=M3-1,DL=94+M3-1,NP1=316,NP2=156,NP3=5*(M3-1)+1,GB[7]={GS},NPS=544;
constexpr size_t oP=32,oG=oP+16*NPW,oP1=oG+4*GL,oP2=oP1+16*NP1,oP3=oP2+16*NP2,oV=oP3+16*NP3,oV0=oV+16*1664,oZ=oV0+16*DL,oN=oZ+2*ZL,oC=oN+28,CS=80+128*BETA+640,BSZ=oC+TQ*CS;
constexpr size_t MO[8]={0,oG,oP1,oP2,oP3,oV,oZ,oN}; static_assert(MD&1&&MD>1024&&MD<2048&&SWD%8==0&&SWD>512&&SWD<=1024&&TQ*SWD<=65536&&BETA<=31&&sizeof(Ports)==16*NPW,"shape");
static double lap[40],lt_; static const char*lnm[40]; static int li;
#define LAP(n) {double t_=now(),d_=t_-lt_; if(!lnm[li]||d_<lap[li])lap[li]=d_; lnm[li++]=n; lt_=t_;}
#define S1(x) _mm512_set1_epi64(x)
#define S4(x) _mm512_set1_epi32(x)
#include "wallet_oracle.h"
// ---- transcript
struct Rec{Xof c[7]; u8 q[128+64*7];};
static void rec0(Rec*r,const Stm*s){memset(r->q,0,sizeof r->q); memcpy(r->q,s->id,96);}
static int ask(Rec*r,int i,const u8*d){u8*e=r->q+128+64*i; memcpy(e,d,WD); e[63]=i+1; gin("q",r->q,192+64*i,r->c+i); u32 o[16]; gblk(r->c+i,0,o); memcpy(r->q+96,o+8,32); return !(o[0]&((1u<<GB[i])-1));}
static int derive(const Stm*s,const u8*stub,Rec*r){rec0(r,s); int ok=1; for(int i=0;i<7;i++)ok&=ask(r,i,stub+WD*i); return ok;}
struct Sp{u64 A[25]; int n; void add(const void*p_,size_t b){const u64*p=(const u64*)p_; for(b/=8;b;){if(n==17)kp(A),n=0; if(!n&&b>=17){for(int i=0;i<17;i++)A[i]^=p[i]; p+=17;b-=17;n=17;}else A[n++]^=*p++,b--;}} void pre(){if(n==17)kp(A),n=0;}};
static void msg(Sp*s,int i,const u8*B,const u64*c,const V*top){memset(s,0,sizeof*s); if(i)s->add(c,64); s->add(B+MO[i],MO[i+1]-MO[i]); if(!i)s->add(top,64*TQ); s->pre();}
static void fin(const Sp*s,int i,u32 nn,u64*c){u64 A[25]; memcpy(A,s->A,200); A[16]^=PAD(29,nn|(u64)(i+1)<<32); kp(A); memcpy(c,A,64);}
static double tgr,ntry;
NI long grind1(const Sp*s,const Xof&x,int i,long n0){V k[8]; int wd=WD; for(int l=0;l<8;l++)k[l]=S1(wd>=8*l+8?~0ULL:wd>8*l?(1ULL<<8*(wd-8*l))-1:0); V ix=S1((u64)(i+1)<<56);
 for(long n=n0;n<n0+512;n+=16){V d[2][8]; for(int h=0;h<2;h++){V A[25]; UN for(int l=0;l<25;l++)A[l]=S1(s->A[l]); A[16]=vx(A[16],_mm512_add_epi64(S1(PAD(29,(n+8*h)|(u64)(i+1)<<32)),_mm512_setr_epi64(0,1,2,3,4,5,6,7))); for(int r=0;r<11;r++){rd8(A); A[0]=vx(A[0],S1(RCi(r)));} rd8(A); A[0]=vx(A[0],S1(RCi(11))); UN for(int l=0;l<8;l++)d[h][l]=_mm512_and_si512(A[l],k[l]); d[h][7]=vx(d[h][7],ix);}
  u32 q=gtry(x,d,GB[i]); if(q)return n+__builtin_ctz(q);} return -1;}
static long grind(const Sp*s,Rec*r,int i){Xof x; gin("q",r->q,192+64*i,&x); long cap=1L<<(GB[i]+11),nx=0,best=cap; // chunks in rising order; every chunk below the best is finished, so the least nonce wins
 _Pragma("omp parallel") for(;;){long n=__atomic_fetch_add(&nx,512,__ATOMIC_RELAXED); if(n>=__atomic_load_n(&best,__ATOMIC_RELAXED))break; long t=grind1(s,x,i,n); if(t>=0){_Pragma("omp critical") if(t<best)__atomic_store_n(&best,t,__ATOMIC_RELAXED);}} return best<cap?best:-1;}
#ifdef TEST
#define TV static
#else
#define TV constexpr
#endif
TV int FIXC=0,KM=NB; // tests: coins kept from the last run; blocks below KM only
static int step(Rec*r,int i,u8*B,u64*c,const V*top,u8*stub){if(FIXC)return 0; Sp s; msg(&s,i,B,c,top); double t=now(); long n=grind(&s,r,i); t=now()-t; tgr+=t; lt_+=t; ntry+=n; u32 w=n; memcpy(B+oN+4*i,&w,4); fin(&s,i,w,c); memcpy(stub+WD*i,c,WD); return n<0||!ask(r,i,stub+WD*i);}
static int CF_; // four words were refused
static K coinr(const Xof*x,int m,int from){for(int j=from;j<from+4;j++){K w[4]; gblk(x,1+j/4,w); u128 t; memcpy(&t,w+j%4,16); if(m>=0){if(t>>8)return w[j%4]; int in=0; for(int a=0;a<m;a++)in|=WB[a]==(int)t; if(!in)return w[j%4];}else if(t>>64)return w[j%4];} CF_=1; return kap(8);}
static void posn(const Xof*c,int*x){u32 r[TQ+16]; for(int i=0;16*i<TQ;i++)gblk(c,1+i,r+16*i); for(int q=0;q<TQ;q++)x[q]=SWD*q+((u64)r[q]*SWD>>32);}
static V IL0,IL1,DE0,DE1,AT[MP][4],AW[NB][2],*AC_; static u8 AS[NB][4][MP],MB[16]; static u32 AU[MP][4]; static u16 AA[128],UE[2][65536]; // AT: a^(m&15) b^(m>>4) by slot; AS: u b^(4(k&3)) c^(k>>2); AW: a by slot, 1 on M
static void alphas(const Xof*c){gout(c,AU,1,sizeof AU); memset(AU[MD]+4,0,16*(MP-MD-1)); for(int g=0;g<=MD;g+=64){KV y; aos2kv((K*)AU[g],&y); V*u=y.p,w[64][4]={},b[4],s[NB][4]; w[0][0]=_mm512_set1_epi8(1); for(int m=1;m<64;m++)mul<4>(w[m-(m<16?1:16)],u+(m<16?4:8),w[m]); for(int p=0;p<4;p++)t64(*w+p,4,AT[g]+p,4);
  mul<4>(w[48],u+8,b); for(int k=0;k<NB;k++){if(k)mul<4>(s[k-(k<4?1:4)],k<4?b:u+12,s[k]); else memcpy(s,u,256); for(int p=0;p<4;p++)VS(AS[k][p]+g,s[k][p]);}}}
NI void acoef(int k,V*d){__mmask64 z=k?~0ULL:(1ULL<<38)-(1<<16); for(int j=0;j<MP;j++){V s[4],o[4]; UN for(int p=0;p<4;p++)s[p]=_mm512_maskz_set1_epi8(z,AS[k][p][j]); mul<4>(AT[j],s,o); UN for(int p=0;p<4;p++)d[2*MP*(p>>1)+2*j+(p&1)]=o[p];} if(!k)((u8*)d)[38]=((u8*)(d+2*MP))[39]=1;} // coefficients of alpha_0, alpha_1 on block k
static void awords(const Xof*c){for(int i=0;i<4;i++)gblk(c,3+i,AA+32*i); memset(AW,0,sizeof AW); ((u8*)AW)[37]=1; for(size_t w=0;w<CI.O.size();w++){auto&o=CI.O[w]; u8*d=(u8*)AW[o.h+1]+o.i+16*o.s; d[0]=AA[w];d[64]=AA[w]>>8;}}
static void ev16(const u16*c,int cs,u16*o){V r[512]; u2p(c,r,16384,256); ft<0>(r,r,8,256*cs); low6<0>(r,256,16384*cs); p2u(r,o,16384);} // one polynomial on coset cs
// ---- commitment. CF[k][i<512][hi][e<26], E0[o<32][k][512][2]
static V*PL,*CF,*E0,*TR,*MC,*PW,(*XP)[NL][16]; static u64*SLT;
#define PG(g) (PL+(size_t)(g)*NL*8)
NI void coefs(){PF for(int kg=0;kg<2*KM;kg++){TH int k=kg>>1,g=kg&1; V*cb=SC_->cb; for(int e=0;e<NL;e++){int l=(e+25)%NL; V in[8][64]; for(int m=0;m<64;m++){const V*s=k?PG(GR(k-1,m&31,2*(m>>5)+g))+8*l:XP[m][e]+8*g; UN for(int j=0;j<8;j++)in[j][m]=s[j],PFT(s+(e?8:-200)+j);} for(int j=0;j<8;j++)t64(in[j],1,cb+j*NL+e,8*NL);} for(int z=0;z<64;z++){V*d=CF+((size_t)k*1024+16*z+8*g)*NL; for(int i=0;i<8*NL;i++)_mm512_stream_si512(d+i,cb[z*8*NL+i]);} _mm_sfence();}}
struct T31{V a[15],b[15],t;}; static T31 TT[4];
AI void top(const V*RS c,const T31&w,int h,V*r){UN for(int j=0;j<16;j++)r[j]=j<10?vx(c[j],GA(c[16+j],w.t)):c[j]; if(h)UN for(int j=0;j<10;j++)r[j]=vx(r[j],c[16+j]); f16(r,h?w.b:w.a);}
NI void top1(const V*RS c,const T31&w,int h,V*RS d){V r[16]; if(h)top(c,w,1,r); else top(c,w,0,r); UN for(int j=0;j<16;j++)_mm512_stream_si512(d+1024L*NB*j,r[j]);}
static V*E1; NI void topp(int cs,V*E0=::E0){constexpr long so=1024L*NB; PF for(int k=0;k<KM;k++){for(int i0=0;i0<1024;i0+=64)UN for(int h=0;h<2;h++)for(int i=i0;i<i0+64;i++){V r[16]; top(CF+((size_t)k*1024+i)*NL,TT[cs],h,r); V*d=E0+16*h*so+1024*k+i; UN for(int j=0;j<16;j++)_mm512_stream_si512(d+so*j,r[j]);} _mm_sfence();}}
template<int F> AI void hcol(const V*a,const V*b,V*st,V*leaf,const u64*salt,long ss){V A[25]; tq8(a,A); tq8(b,A+8); if(F==1){if(salt)UN for(int i=0;i<4;i++)A[i]=VL(salt+ss*i); UN for(int i=16;i<25;i++)A[i]=ZV;}else{UN for(int i=0;i<16;i++)A[i]=vx(A[i],st[i]); UN for(int i=16;i<25;i++)A[i]=st[i];} if(F==2)A[16]=vx(A[16],S1(PAD(27,0))); kp8(A); if(F==2)tq8(A,leaf); else UN for(int i=0;i<25;i++)st[i]=A[i];}
AI int lpos(int x){return x/SWD*1024+x%SWD;} // strata padded by zero words
template<int F> NI void hc1(const V*RS e,V*RS st,int x){V a[8],b[8]; UN for(int i=0;i<8;i++){a[i]=_mm512_permutex2var_epi8(e[2*i],IL0,e[2*i+1]),b[i]=_mm512_permutex2var_epi8(e[2*i],IL1,e[2*i+1]);} hcol<F>(a,b,st,x<TQ*SWD?TR+NLF+lpos(x):a,SLT+x,65536);}
NI void hnode(const V*e,int lv,V*o){V A[25],a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=e[2*i],b[i]=e[2*i+1]; tq8(a,A); tq8(b,A+8); A[16]=S1(PAD(28,lv)); UN for(int i=17;i<25;i++)A[i]=ZV; kp8(A); tq8(A,o);}
AI void uhi(V*d,int x){for(int p=0;p<2;p++)((u8*)d)[38+p]^=UE[p][x],((u8*)d)[102+p]^=UE[p][x]>>8;} // the part of U_p from degree k on
NI void commit(){topp(1,E1); for(int c=1;c<5;c++){int cs=c&3; PF for(int o=0;o<32;o++){for(int k=0;k<NB;k++){TH V*b=SC_->b,*w=SC_->w,*ST=SC_->st,*s=(c&1?E1:E0)+1024L*(o*NB+k),*nd=(c&1?E0:E1)+1024*k+32*o; const V*nc=CF+((size_t)k*1024+32*o)*NL; int base=16384*cs+512*o; p8x<0>(s,w,6,base);
   for(int u=0;u<512;u+=64){int x=base+u; V*d=cs?b:s+2*u; p8x<0>(w+2*u,b,3,x); l8x<0>(b,d,x,8); if(!k)for(int i=0;i<64;i++)uhi(d+2*i,x+i); for(int i=0;i<8;i++){V*st=ST+(u/8+i)*25; UN for(int j=0;j<16;j++)PFT(s+1024+2*u+16*i+j); if(cs){int t=u/8+i; UN for(int j=0;j<13;j++)PFT(nc+1024*NL+13*t+j); top1(nc+(t>>1)*NL,TT[c+1&3],t&1,nd+(t&1)*16384L*NB+(t>>1));} if(!k)hc1<1>(d+16*i,st,x+8*i); else if(k<NB-1)hc1<0>(d+16*i,st,x+8*i); else hc1<2>(d+16*i,st,x+8*i);}}} _mm_sfence();}}
 PF for(int j=0;j<16;j++)for(int lv=1,n=NLF/32;lv<10;lv++,n>>=1)for(int i=n*(16+j);i<n*(17+j);i+=8)hnode(TR+2*i,lv,TR+i); for(int i=NLF>>10;i<NLF>>9;i+=8)hnode(TR+2*i,10,TR+i);}
// ---- multipliers: a slot's 128 weights (phases 0-3, 4-7) to 1,024 coefficients
static V DX8[8],QA,QB; static __mmask64 DK8[8]; static int DD[8]; static KV ZK[2];
AI V dus(V p){V w=p2l(p),e=_mm512_shldi_epi16(w,w,8); const __mmask64 od=0xaaaaaaaaaaaaaaaaULL; return vx(_mm512_mask_blend_epi8(od,af(w,DM[0]),af(w,DM[3])),_mm512_mask_blend_epi8(od,af(e,DM[1]),af(e,DM[2])));}
NI void mrow(const KV*y,V*o){KV t[2]; tha(y,t); tha(y+1,t+1); for(int q=0;q<16;q++){V a=dus(t[0].p[q]),b=dus(t[1].p[q]); UN for(int h=0;h<2;h++){V s=_mm512_permutex2var_epi64(a,h?QB:QA,b),r=ZV; UN for(int p=0;p<8;p++)r=vx(r,_mm512_maskz_shuffle_epi8(DK8[p],s,DX8[p])); o[2*q+h]=r;}}}
#define RWS (SC_->rws)
static void mflush(V*d){for(int q=0;q<32;q++)t64(RWS+q,32,d+64*q,1);}
AI void ksc(const KV*a,K s,KV*o){SE e; sex(s,&e); dots(a->p,0,&e,0,1,o->p);}
static K GW[2240];
static void wide(const K*sw){for(int w=0;w<17;w++)for(int h=0;h<2;h++){KV t; ksc(ZK+h,sw[w],&t); kv2aos(&t,GW+128*w+64*h);} GW[0]=K0;}
static void mult0(const K*sw,const KV*X,V*d){wide(sw); memset(RWS,0,sizeof RWS); for(int m=16;m<37;m++){K a[128]={}; if(m<36)memcpy(a+16,GW+112*(m-16),1792); else a[112]=sw[0]; KV y[2]; aos2kv(a,y);aos2kv(a+64,y+1); mrow(y,RWS+32*m);}
 KV y,t; kb(kget(X+2,0),&y); tha(&y,&t); for(int j=0;j<128;j++)((u16*)(RWS+32*37))[8*j]=((u8*)&t.p[j>>3])[0]>>(j&7)&1,MB[j>>3]=((u8*)&t.p[j>>3])[0]; mflush(d);}
static void mults(const KV*La,const K*Lb,const K*Lc){PF for(int h=0;h<BETA;h++){TH for(int m=0;m<64;m++){KV y[2]; for(int g=0;g<2;g++)ksc(La,sm(Lb[m&31],Lc[4*h+2*(m>>5)+g]),y+g); mrow(y,RWS+32*m);} V*d=MC+2048L*(h+1); mflush(d); if(h<2)for(int j=0;j<128;j++)if(MB[j>>3]>>(j&7)&1)d[16*j]=vx(d[16*j],AW[h+1][0]),d[16*j+1]=vx(d[16*j+1],AW[h+1][1]);}}
template<int G> static void comb(const V*M,u16*t){static V r[512]; PF for(int x=0;x<16384;x+=1024){TH V*PW=SC_->w,*b=SC_->b,*AC=SC_->ac; for(int k=0;k<KM;k++){constexpr long st=G?4*MP:2048; const V*s=M+st*k,*nc=M+st*(k+1<NB?k+1:0); u64 m=MM[WB[x>>10]]; if(G){V*y=SC_->rws; for(int i=0;i<2048;i++)y[i]=i<2*MP-2048?vx(s[i],af(s[2048+i],m)):s[i]; s=y;} upto6(s,PW,10,x);
    for(int u=0;u<1024;u+=64){const V*e=E0+1024L*(((x+u)>>9)*NB+k)+2*(u&511); if(!G&&k<3)PW[2*u]=vx(PW[2*u],af(AW[k][0],m)),PW[2*u+1]=vx(PW[2*u+1],af(AW[k][1],m)); p8x<0>(PW+2*u,b,3,x+u); l8x<0>(b,b,x+u,8); macc(b,e,AC+3*u,64,!k,e+1024,4,nc+2*u);}} hsum(AC,1024,r+2*(x>>6));}
 low6<1>(r,256,0); ft<1>(r,r,8,0); p2u(r,t,16384);}
static int gcomb(u8*o){static u16 t[2][16384]; PF for(int k=0;k<KM;k++)acoef(k,AC_+4L*MP*k); int bad=0; for(int p=0;p<2;p++)comb<1>(AC_+2*MP*p,t[p]); for(int j=0;j<16384;j++){u32 w=t[0][j]|t[1][j]<<16; if(j<GL)memcpy(o+4*j,&w,4); if(j>=GL-1)bad|=w;} return bad;}
static int zcomb(u8*o){static u16 t[16384]; comb<0>(MC,t); memcpy(o,t,2*ZL); int bad=0; for(int i=ZL;i<16384;i++)bad|=t[i]; return bad;}
static BM(*XM)[TQ];
static void xmt(const int*x,int n=9){for(int q=0;q<TQ;q++){u16 t[512]; t[0]=1; for(int k=0;k<n;k++){u16 w=WB[x[q]>>k]; for(int i=0;i<(1<<k);i++)t[i+(1<<k)]=b16(t[i],w);} for(int i=0;i<1<<n;i++)XM[i][q]=bm(t[i]);}}
NI void opens(const int*x,u8*B){if(!FIXC)xmt(x); PF for(int k=0;k<KM;k++){V ac[2*TQ]; int q0[9]={}; for(int q=0;q<TQ;q++)for(int j=x[q]>>13;j<8;j++)q0[j+1]++; for(int q=0;q<q0[2];q++){const V*e=E0+1024L*((x[q]>>9)*NB+k)+2*(x[q]&511); ac[2*q]=e[0];ac[2*q+1]=e[1];} for(int q=2*q0[2];q<2*TQ;q++)ac[q]=ZV;
  for(int i=0;i<512;i++){const V*c=CF+((size_t)k*1024+2*i)*NL; for(int cs=1;cs<4;cs++)UN for(int h=0;h<2;h++){V l[16],r[16]; top(c,TT[cs],h,l); top(c+NL,TT[cs],h,r); for(int q=q0[2*cs+h];q<q0[2*cs+h+1];q++)bma(l[x[q]>>9&15],r[x[q]>>9&15],XM[i][q],ac[2*q],ac[2*q+1]);}} if(!k)for(int q=q0[2];q<TQ;q++)uhi(ac+2*q,x[q]);
  for(int q=0;q<TQ;q++){V t[2]={_mm512_permutex2var_epi8(ac[2*q],IL0,ac[2*q+1]),_mm512_permutex2var_epi8(ac[2*q],IL1,ac[2*q+1])}; u8*d=B+oC+CS*q; if(k)memcpy(d+80+128*(k-1),t,128); else{for(int j=0;j<4;j++)((u64*)t)[j]=SLT[65536*j+x[q]]; memcpy(d,t,80);}}}
 for(int q=0;q<TQ;q++)for(int d=0;d<10;d++)memcpy(B+oC+CS*q+80+128*BETA+64*d,TR+(((NLF+lpos(x[q]))>>d)^1),64);}
// values at the t points of 64 polynomials with 1,024 coefficients
static u64 XC[256][TQ]; template<int n> AI void ev4(const V*c,V*r,const u64(*m)[3],int q,int i,int e){for(;i<e;i++){V v[4][2]; UN for(int p=0;p<2;p++){const V*y=c+2*i+p; V a[4]; UN for(int j=0;j<4;j++){UN for(int t=0;t<4;t++)a[t]=t+4>=n?y[512*t]:SWD==1024&&j&1?vx(a[t],y[512*t+2048]):vx(y[512*t],af(y[512*t+2048],m[j][2])); v[j][p]=vx3(a[0],af(a[2],m[j][1]),af(vx(a[1],af(a[3],m[j][1])),m[j][0]));}}
  UN for(int j=0;j<4;j++){const BM&b=XM[i][q+j]; r[3*j]=vx(r[3*j],af(v[j][0],b.a)); r[3*j+1]=vx(r[3*j+1],af(v[j][1],b.b)); r[3*j+2]=vx(r[3*j+2],af(vx(v[j][0],v[j][1]),XC[i][q+j]));}}}
template<int G> NI void ev1k(const V*c,V*ac,const int*x){static_assert(TQ%2==0||SWD<1024,""); constexpr int n=G?MP/256:4,h=G?MP%256:0; for(int p=0;p<TQ;p+=4){int q=std::min(p,TQ-4); u64 m[4][3]; V r[12]={}; UN for(int j=0;j<12;j++)m[j/3][j%3]=MM[WB[x[q+j/3]>>8+j%3]]; ev4<n+1>(c,r,m,q,0,h); ev4<n>(c,r,m,q,h,256); UN for(int j=0;j<4;j++){V l=ac[2*(q+j)]=vx(r[3*j],r[3*j+1]); ac[2*(q+j)+1]=vx3(r[3*j+2],l,gm(r[3*j+1],VB0));}}} // G: MP coefficients
AI void matv(V a,u64*m){VS(m,_mm512_shuffle_epi8(t8(a),_mm512_set4_epi32(0x08090a0b,0x0c0d0e0f,0x00010203,0x04050607)));}
static V(*RQ)[NB][2]; static KV YK[BETA][2];
static void ykv(const K*Lb,const K*Lc){K a[64]; KV u,v; for(int m=0;m<64;m++)a[m]=Lb[m&31]; aos2kv(a,&u); for(int h=0;h<BETA;h++)for(int g=0;g<2;g++){KV w; kb(Lc[4*h+g],&v); kb(Lc[4*h+2+g],&w); UN for(int p=0;p<16;p++)v.p[p]=_mm512_mask_mov_epi64(v.p[p],0xf0,w.p[p]); km(&u,&v,YK[h]+g);}}
static void rwhole(const KV*La,const K*Lb,const K*Lc,const K*sw,const KV*X,const int*x){static V ac[5][256]; xmt(x,8); for(int i=0;i<256;i++)for(int q=0;q<TQ;q++)XC[i][q]=XM[i][q].a^XM[i][q].b; mult0(sw,X,PW); ev1k<0>(PW,ac[4],x); for(int j=0;j<4;j++){for(int m=0;m<64;m++){KV y[2]; int b=64*(j&1)+m; k0(y+1-(j>>1)); ksc(La,kap(b>>3,b&7),y+(j>>1)); mrow(y,RWS+32*m);} mflush(PW); ev1k<0>(PW,ac[j],x);} ykv(Lb,Lc);
 for(int q=0;q<TQ;q++){RQ[q][0][0]=ac[4][2*q];RQ[q][0][1]=ac[4][2*q+1]; ((u8*)RQ[q][0])[37]^=WB[x[q]>>10]; u64 M[2][32]; for(int o=0;o<2;o++)for(int j=0;j<4;j++)matv(ac[j][2*q+o],M[o]+8*j);
  for(int h=0;h<BETA;h++)UN for(int o=0;o<2;o++){const V*y=YK[h][0].p; V r=ZV; UN for(int p=0;p<32;p+=2)r=vx3(r,af(y[p],M[o][p]),af(y[p+1],M[o][p+1])); RQ[q][h+1][o]=r;} BM m=bm(((u8*)RQ[q][0])[37]|((u8*)RQ[q][0])[101]<<8); for(int k=1;k<3;k++)bma(AW[k][0],AW[k][1],m,RQ[q][k][0],RQ[q][k][1]);}}
static V AQ[NB][2][2*TQ]; static void awhole(const int*x){for(int k=0;k<NB;k++){acoef(k,PW); for(int p=0;p<2;p++)ev1k<1>(PW+2*MP*p,AQ[k][p],x);}} // after rwhole
static void commit_init(){TH f_init(); smf_init(); for(int i=0;i<32768;i++)TB[i]=bm(WB[2*i]); u8 t[64],s[64]; for(int i=0;i<64;i++)t[i]=(i>>1)+64*(i&1),s[i]=2*i; IL0=VL(t); IL1=vx(IL0,_mm512_set1_epi8(32)); DE0=VL(s); DE1=vx(DE0,_mm512_set1_epi8(1));
 for(int c=0;c<4;c++){tw16(TT[c].a,32*c); tw16(TT[c].b,32*c+16); TT[c].t=S1(MM[WB[2*c]]);} QA=_mm512_setr_epi64(0,8,1,9,2,10,3,11); QB=_mm512_setr_epi64(4,12,5,13,6,14,7,15);
 auto cm=[](int a,int b){int m=0; for(int i=0;i<8;i++)if(b>>i&1)m^=a<<i; return m;}; int X[8]={1,2,6,12,18},G[8],*D=DD; for(int i=5;i<8;i++)X[i]=cm(18,X[i-4]); for(int p=0;p<8;p++){G[p]=0;D[p]=1<<p; for(int q=0;q<8;q++){int m=cm(X[p],X[q]); for(int i=14;i>7;i--)if(m>>i&1)m^=0x116<<(i-8); G[p]|=(m>>7&1)<<q;}}
 for(int i=0;i<8;i++){int p=i; while(!(G[p]>>i&1))p++; std::swap(G[i],G[p]);std::swap(D[i],D[p]); for(int j=0;j<8;j++)if(j!=i&&G[j]>>i&1)G[j]^=G[i],D[j]^=D[i];} if(D[7]!=1){puts("dual");exit(1);}
 for(int p=0;p<8;p++){u64 m=0; for(int i=0;i<64;i++){t[i]=2*p+(i&1); m|=(u64)(D[p]>>((i>>1)&7)&1)<<i;} DX8[p]=VL(t); DK8[p]=m;} for(int b=0;b<128;b++)kset(ZK+(b>>6),b&63,kap(b>>3,b&7));
 PW=(V*)big(8192*128); XM=(BM(*)[TQ])big(512*TQ*sizeof(BM)); RQ=(V(*)[NB][2])big(TQ*NB*128);}
static void commit_prover(){CF=(V*)big((size_t)(NB+1)*KK*128); E0=(V*)big((size_t)NB*16384*128+(1<<18)); TR=(V*)big(NLF*128L); MC=(V*)big(NB*131072L+65536); XP=(V(*)[NL][16])big(64*NL*1024); SLT=(u64*)big(65536*32); AC_=(V*)big(NB*256L*MP+(1<<18));}
