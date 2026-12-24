// commit.h: shapes, oracle G, transcript, commitment, g, z, openings
#include "circuit.h"
#include "kernels.h"
#include <map>
#include <unistd.h>
#include <sys/wait.h>
#include <array>
#ifndef GS
#define GS GB1,GB1,GB1,GB1,GB1,GB1,20
#endif
// block 0 (N0B calls): SL salt slots, NWI wide, f', M, U_0, U_1; RP column blocks a block of rows; CH coefficients a chunk, N0 points a coset
constexpr int LM=MU8/4+1,RP=8/MU8,WP=16*MU8-16,NWI=(2175+WP)/WP,NS=PN?PZ1/2:SB_/2+NWI+7&-4,SL=PN?SB_+15>>4<<3:NS-4-NWI,SW0=SL+8*PN,SF=SW0+NWI,SM=PN?SL:SF+1,kM=SM/64,uM=SM%64,gM=SL/8,N0B=(NS+63)/64,C0=2*NS,kU=N0B-1,uF=NS-4&63,LCH=MU8>4?9:8,CH=1<<LCH,NCH=1664*MU8/CH,N0=32*CH,NCS=65536/N0,LV=SWD>1024?11:10;
constexpr int NDG=LIST?QPD:DN_+(BETA-HB-1)*(4*RP_*PR_-(FA<2)),NCB=DN_?(NDG+63)/64:RP*BETA,BV=(NCB+RP-1)/RP; static_assert(!DN_||RP==2&&ZS&&FA,"dense"); static int GMP[128*BETA]; // dense: group of slot j, NGR (a zero group) past the end
constexpr int NB=N0B+NCB,KK=(1664-KD)*MU8,ZL=1792*MU8,MP=MD+64&-64,GL=PN?4*MD:KK+MD+1,VQ=TQ<<X32,ZB=2<<X32,ZT=ZB*KD*MU8,NX=65536<<X32,TP=VQ+7&-8,NLF=NST<<LV>65536?131072:65536,L3=BETA>15?7:BETA>7?6:5,M3=1<<L3,NC=4*BETA,MT3=TM3?NC+1:M3,J3=TM3?0:M3-1,NU=MT3-1,DL=94+NU,NP1=316,NP2=156,NP3=5*NU+1,GB[7]={GS},NPS=QPS;
constexpr size_t oP=32,oG=oP+16*NPW,oP1=oG+4*GL,oP2=oP1+16*NP1,oP3=oP2+16*NP2,oV=oP3+16*NP3,oV0=oV+16*1664,oZ=oV0+16*DL,oN=oZ+ZB*ZL,oH=oN+7*TNZ,oC=oH+448*SD_,CS=C0+128*NCB+8*XS+64*LV,oS=oC+TQ*CS,BSZ=oS+(NST-TQ)*TNR;
constexpr size_t MO[8]={0,oG,oP1,oP2,oP3,oV,oZ,oN}; static_assert((MD|PN)&1&&MD>512&&GL<=N0&&TH_*MU8>=TQ&&NB<=64&&(!SC||SL%4==0&&TSB==32)&&TH_>15&&TH_<32&&KD<=60-TH_&&KD%4==0&&(!XS||XB_+XS<NB)&&SL+4*XS<=29&&SL<=32&&MD<2048&&SWD%8==0&&SWD>512&&SWD<=2048&&(!STS||SWD==1024<<X32)&&(!X32||GB1==19&&OM>60&&MU8==4&&PN&&STS&&RT==1&&SF%2==0&&VQ<=64)&&TQ*SWD<=NX&&BETA<=31&&sizeof(Ports)==16*NPW,"shape");
// profiling: LAP(name) ends a stage of the prover or verifier, and keeps that stage's least time over the repetitions
static double lap[40],lt_; static const char*lnm[40]; static int li;
#define LAP(n) {double t_=now(),d_=t_-lt_; if(!lnm[li]||d_<lap[li])lap[li]=d_; lnm[li++]=n; lt_=t_;}
#define S1(x) _mm512_set1_epi64(x)
#define S4(x) _mm512_set1_epi32(x)
#include "oracle.h"
// ---- transcript
struct Rec{Xof c[7]; u8 q[192+64*7];};

#ifndef NLV_
#define NLV_ (SWD>1024?11:10)
#endif
static u64 NKY[4]; static V HIX; static void nkey(const Stm*s){memcpy(NKY,TNK>1?s->zid:s->nx,32);}
static int SG0,SU0; static void rec0(Rec*r,const Stm*s){static_assert(WD<61&&SD_%3==0,"u"); SG0=s->pad>>12&(1<<SD_)-1; SU0=s->pad>>12+SD_; nkey(s); memset(r->q,0,sizeof r->q); memcpy(r->q+64,s->id,96);}
#ifdef TEST
static const Xof*CX; // programmed coins
#define PC(i) if(CX)return r->c[i]=CX[i],1;
#else
#define PC(i)
#endif
static int ask(Rec*r,int i,const u8*d){u8*e=r->q+192+64*i; memcpy(e,d,WD); int z=0; for(int j=twd(i,WD);j<WD;j++)z|=d[j]; memcpy(e+60,&SU0,2); e[63]=i+1; gin("q",r->q+64,192+64*i,r->c+i); u32 o[16]; gblk(r->c+i,0,o); memcpy(r->q+160,o+8,32); PC(i) return !z&!(o[0]&((1u<<GB[i])-1));}
static int derive(const Stm*s,const u8*stub,Rec*r){rec0(r,s); int ok=1; for(int i=0;i<7;i++)ok&=ask(r,i,stub+WD*i); return ok;}
struct Sp{u64 A[25]; int n; void add(const void*p_,size_t b){const u64*p=(const u64*)p_; for(b/=8;b;){if(n==17)kp(A),n=0; if(!n&&b>=17){for(int i=0;i<17;i++)A[i]^=p[i]; p+=17;b-=17;n=17;}else A[n++]^=*p++,b--;}} void pre(){if(n==17)kp(A),n=0;}};
constexpr int PCB=8*CTL; static u64 RT_[8]; // inner port, last, under rt
 static void msg(Sp*s,int i,const u8*B,const u64*c,const V*top){memset(s,0,sizeof*s); if(!i)s->add(B,32); else if(!MS_)s->add(c,64); s->add(NKY,32); if(i==5)s->add(B+oV,oV0-oV-16*KD),s->add(B+oV0,oZ-oV0); else if(i)s->add(B+MO[i],MO[i+1]-MO[i]-(i>5?ZT:0)); else s->add(B+32,oG-32-PCB); if(!i){Sp t={}; t.add(B+oG-PCB,PCB); t.add(top,64*NST); t.pre(); t.A[16]^=PAD(31,5ULL<<40); kp(t.A); memcpy(RT_,t.A,64); s->add(RT_,64);} s->pre(); if(i&&MS_){s->A[16]^=PAD(31,6ULL<<40|i+1); kp(s->A); memcpy(s->A+8,s->A,64); memcpy(s->A,c,64); memset(s->A+16,0,72);}}
#define SPD(i,h) (SD_?PAD(31,7ULL<<40|(u64)((i)+1)<<34|(u64)(h)<<32):PAD(30,(u64)((i)+1)<<32))
static void own(Sp*s,int i,u64*c){if(!SD_)return; s->A[16]^=PAD(30,(u64)(i+1)<<32); kp(s->A); memcpy(c,s->A,64);}
static void nod(Sp*s,const void*l,const void*r){u64 t[16]; memcpy(t,l,64); memcpy(t+8,r,64); *s={}; memcpy(s->A,t,128);}
static void clm(Sp*s,int i,const u64*c,const u8*y){for(int h=0;h<SD_;h++,y+=64,c=s->A){if(h)s->A[16]^=SPD(i,h),kp(s->A); if(SG0>>h&1)nod(s,y,c); else nod(s,c,y);}} // s = the top call less its number
static void fin(const Sp*s,int i,u64 nn,u64*c){u64 A[25]; memcpy(A,s->A,200); A[16]^=SPD(i,3)^nn; kp(A); memcpy(c,A,64);}
struct Shf{int n,bar,gen,bad,lk; long nn; u64 c[8][8];}; static Shf*SH_; // one process a group
static void bar(){int g=__atomic_load_n(&SH_->gen,5); if(__atomic_add_fetch(&SH_->bar,1,5)==SH_->n)SH_->bar=0,__atomic_add_fetch(&SH_->gen,1,5); else while(__atomic_load_n(&SH_->gen,5)==g){if(SH_->bad)_exit(1); usleep(LEAN?500:50);}}
static void drops(int); static void turn(int t){if(!SH_||!LEAN)return; if(!t)__atomic_store_n(&SH_->lk,0,5); else while(__atomic_exchange_n(&SH_->lk,1,5)){if(SH_->bad)_exit(1); usleep(500);}}
static void sib(int i,const u64*c,u8*y){memset(y,0,64*SD_); if(!SH_)return; memcpy(SH_->c[SG0],c,64); bar(); u64 t[8][8]={}; memcpy(t,SH_->c,64*SH_->n); for(int h=0,n=SH_->n;h<3;h++,n=n+1>>1){memcpy(y+64*h,t[SG0>>h^1],64); for(int j=0;j<8;j++){Sp s={}; if(2*j<n)nod(&s,t[2*j],t[2*j+1]),s.A[16]^=SPD(i,h+1),kp(s.A); memcpy(t[j],s.A,64);}}}
static double tgr,ntry;
NI long grind1(const Sp*s,const Xof&x,int i,long n0){V cv[8],m[16],o[16],lo=_mm512_add_epi32(IOTA16,IOTA16),hi=_mm512_add_epi32(lo,S4(1));  for(int j=6;j<15;j++)m[j]=ZV; m[15]=S4((i+1)<<24|SU0);
 for(long n=n0;n<n0+512;n+=16){V d[2][8]; for(int h=0;h<2;h++){V A[25]; UN for(int l=0;l<25;l++)A[l]=S1(s->A[l]); A[16]=vx(A[16],_mm512_add_epi64(S1(SPD(i,3)^(n+8*h)),_mm512_setr_epi64(0,1,2,3,4,5,6,7))); for(int r=0;r<11;r++){rd8(A); A[0]=vx(A[0],S1(RCi(r)));} rd8(A); A[0]=vx(A[0],S1(RCi(11))); UN for(int l=0;l<8;l++)d[h][l]=A[l];}
  UN for(int w=0;w<(WD+3)/4;w++)m[w]=_mm512_permutex2var_epi32(d[0][w>>1],w&1?hi:lo,d[1][w>>1]); if(WD%4)m[WD/4]=_mm512_ternarylogic_epi32(m[WD/4],S4((1<<WD%4*8)-1),S4(WD>60?(i+1)<<24|SU0<<16:0),0xea); if(TWD)UN for(int w=6;w<(WD+3)/4;w++)m[w]=_mm512_and_si512(m[w],S4(nmk(twd(i,WD),w/2)>>w%2*32|(w>14)*255u<<24)); int q=gr16(x,m,(1u<<GB[i])-1); if(q)return n+__builtin_ctz(q);} return -1;}
static long NFR,NLA_; static long grind(const Sp*s,Rec*r,int i){Xof x; gin("q",r->q+64,192+64*i,&x); long cap=1L<<(GB[i]+8*TNZ-32+CAPB),nx=NFR,best=cap; // chunks in rising order; every chunk below the best is finished, so the least nonce wins
 _Pragma("omp parallel") for(;;){long n=__atomic_fetch_add(&nx,512,__ATOMIC_RELAXED); if(n>=__atomic_load_n(&best,__ATOMIC_RELAXED))break; long t=grind1(s,x,i,n); if(t>=0){_Pragma("omp critical") if(t<best)__atomic_store_n(&best,t,__ATOMIC_RELAXED);}} return best<cap?best:-1;}
#ifdef TEST
#define TV static
#else
#define TV constexpr
#endif
TV int FIXC=0,KM=NB; // tests: coins kept from the last run; blocks below KM only
static int step(Rec*r,int i,u8*B,u64*c,const V*top,u8*stub){if(FIXC)return 0; Sp s; msg(&s,i,B,c,top); own(&s,i,c); double t=now(); drops(i); turn(0); sib(i,c,B+oH+192*i); clm(&s,i,c,B+oH+192*i); long n=SH_&&SG0?0:grind(&s,r,i); if(SH_){if(!SG0)SH_->nn=n; bar(); n=SH_->nn; turn(1);} t=now()-t; tgr+=t; lt_+=t; ntry+=NLA_=n; u64 w=n&nmk(TNZ,0); memcpy(B+oN+TNZ*i,&w,TNZ); u64 d[8]; fin(&s,i,w,d); if(!SD_)memcpy(c,d,64); memset(stub+WD*i,0,WD); memcpy(stub+WD*i,d,twd(i,WD)); return n<0||!ask(r,i,stub+WD*i);}
static int CF_; // four words were refused
static K coinr(const Xof*x,int m,int from){for(int j=from;j<from+4;j++){K w[4]; gblk(x,1+j/4,w); u128 t; memcpy(&t,w+j%4,16); if(m>=0){if(t>>8)return w[j%4]; int in=0; for(int a=0;a<m;a++)in|=WB[a]==(int)t; if(!in)return w[j%4];}else if(t>>64)return w[j%4];} CF_=1; return kap(8);}
static void posn(const Xof*c,int*x){u32 r[NST+16]; for(int i=0;16*i<NST;i++)gblk(c,1+i,r+16*i); u64 m=sdraw(r,TQ); for(int q=0;q<TQ;q++,m&=m-1)x[q]=SWD*(STS?__builtin_ctzll(m):q)+((u64)r[q]*SWD>>32);}
static V IL0,IL1,DE0,DE1,AT[MP][4],AW[NB][2],*AC_; static u8 AS[NB][4][MP],MB[16]; static u32 AU[MP][4]; static u16 AA[128],UE[2][65536]; // AT: a^(m&15) b^(m>>4) by slot; AS: u b^(4(k&3)) c^(k>>2); AW: a by slot, 1 on M
static void n1(const Xof*),n6(const Xof*),zext(),zadd(V*,int=0); static int ycomb(u8*); static void alphas(const Xof*c){if(PN)return n1(c); gout(c,AU,1,sizeof AU); memset(AU[MD]+4,0,16*(MP-MD-1)); for(int g=0;g<=MD;g+=64){KV y; aos2kv((K*)AU[g],&y); V*u=y.p,w[64][4]={},b[4],s[NB][4]; w[0][0]=_mm512_set1_epi8(1); for(int m=1;m<64;m++)mul<4>(w[m-(m<16?1:16)],u+(m<16?4:8),w[m]); for(int p=0;p<4;p++)t64(*w+p,4,AT[g]+p,4);
  mul<4>(w[48],u+8,b); for(int k=0;k<NB;k++){if(k)mul<4>(s[k-(k<4?1:4)],k<4?b:u+12,s[k]); else memcpy(s,u,256); for(int p=0;p<4;p++)VS(AS[k][p]+g,s[k][p]);}}}
AI u64 fm(int k){return ~0ULL<<(k?0:SL)&~0ULL>>(k==kU?62-uF:0);} AI size_t cof(int k){return k<N0B?128*k:C0+128*(k-N0B);} AI int aw(int k){return k>=N0B&&k<N0B+2*RP&&(k-N0B)%RP==0;} // slots of the f_i; place in a column; blocks of the word
AI V ldc(const u8*p,int k,int h){int n=k==kU?2*uF+8-64*h:64; return n>=64?VL(p+cof(k)+64*h):n>0?_mm512_maskz_loadu_epi8((1ULL<<n)-1,p+cof(k)+64*h):ZV;}
NI void acoef(int k,V*d){__mmask64 z=fm(k); for(int j=0;j<MP;j++){V s[4],o[4]; UN for(int p=0;p<4;p++)s[p]=_mm512_maskz_set1_epi8(z,AS[k][p][j]); mul<4>(AT[j],s,o); UN for(int p=0;p<4;p++)d[2*MP*(p>>1)+2*j+(p&1)]=o[p];} if(k==kU)((u8*)d)[uF+2]=((u8*)(d+2*MP))[uF+3]=1;} // coefficients of alpha_0, alpha_1 on block k
static void awords(const Xof*c){for(int i=0;i<4;i++)gblk(c,3+i,AA+32*i); memset(AW,0,sizeof AW); ((u8*)AW[kM])[uM]=1; if(PN)n6(c); for(size_t w=0;w<CI.O.size();w++){u16*a=AA+(w<<X32); auto&o=CI.O[w]; u8*d=DN_?(u8*)AW[N0B]+(w<<X32):(u8*)AW[N0B+RP*o.h]+(o.i<<X32)+16*o.s; for(int j=0;j<=X32;j++)d[j]=a[j],d[64+j]=a[j]>>8;}}
static void ev16(const u16*c,int cs,u16*o){V r[512]; u2p(c,r,16384,256); ft<0>(r,r,8,256*cs); low6<0>(r,256,16384*cs); p2u(r,o,16384);} // one polynomial on coset cs
// ---- commitment. CF[k][i<512][hi][e<26], E0[o<32][k][512][2]
static V*PL,*CF,*E0,*TR,*MC,*CF2,*PW,(*XP)[NL][16]; static u64*SLT;
#define PG(g) (PL+(size_t)(g)*NL*8)
constexpr u64 KDM=(1ULL<<KD)-1<<TH_+1;
AI K gwt(const K*Lb,const K*Lc,int g){return g<NGR?sm(Lb[g&31],Lc[g>>5]):K0;} AI int gsl(int h,int b,int m){return DN_?GMP[128*h+64*b+m]:X32?GR(h,m>>1,2*b+(m&1)):GR(h,m&31,2*(m>>5)+b);} static int XO_; // group of slot m; offset of the half in work
AI void mly(V&l,V&h){const __mmask64 o=0xaaaaaaaaaaaaaaaaULL; V a=vx(_mm512_shldi_epi16(l,l,8),_mm512_maskz_mov_epi8(o,h)); h=vx(_mm512_shldi_epi16(h,h,8),_mm512_maskz_mov_epi8(o,vx(l,gm(h,VB0)))); l=a;} // times Y
static void shf(int k){V*c=CF2+(size_t)k*2*CH*NCH; memcpy(c,CF+(c-CF2),128*CH*NCH); u32 y=pt32(65536); for(int v=0;v<LCH+5;v++){BM m=bm(v?CBa[16-v]:y),n=bm(y>>16); int a=v<LCH?1<<v:0,b=v<LCH?0:1<<v-LCH; for(int i=0;i<CH;i++)if(!(i&a))for(int e=0;e+b<NCH;e++)if(!(e&b)){V*d=c+2*i*NCH+e,l=d[2*a*NCH+b],h=d[(2*a+1)*NCH+b]; bma(l,h,m,d[0],d[NCH]); if(!v)mly(l,h),bma(l,h,n,d[0],d[NCH]);}}}
NI void coefs(){constexpr int G=MU8/8+1,J=MU8>2?8:4; PF for(int kg=0;kg<G*KM;kg++){TH int k=kg/G,g=kg%G,c=k-N0B,p=c%RP*2*MU8+8*g; V*cb=SC_->cb; for(int e=0;e<NL;e++){int l=(e+25)%NL; V in[J][64]; for(int m=0;m<64;m++){const V*s=c>=0?PG(gsl(c/RP,p/8,m))+8*l+p%8:XP[64*k+m][e]+8*g; UN for(int j=0;j<J;j++)in[j][m]=s[j],PFT(s+(e?8:-200)+j); if(KD&&e%25==0)UN for(int j=0;j<J;j++)in[j][m]=e?_mm512_maskz_mov_epi8(~0ULL>>KD,s[j]):_mm512_mask_mov_epi8(s[j],KDM,rz(s[j+(c<0?400:-8)],TH_+1+KD));} for(int j=0;j<J;j++)t64(in[j],1,cb+j*NL+e,J*NL);}
 for(int z=0;z<64;z++){V*d=CF+((size_t)k*2*CH+2*MU8*z+8*g)*NCH; for(int i=0;i<J*NL;i++)_mm512_stream_si512(d+(MU8>2?i:(256*(i&1)+i/NL)*NCH+i%NL/2),cb[z*J*NL+i]);} _mm_sfence(); if(X32)shf(k);}}
struct T31{V a[15],b[15],t;}; static T31 TT[NCS];
AI void top(const V*RS c,const T31&w,int h,V*r){UN for(int j=0;j<16;j++)r[j]=j<NCH-16?vx(c[j],GA(c[16+j],w.t)):j<NCH?c[j]:ZV; if(h)UN for(int j=0;j<NCH-16;j++)r[j]=vx(r[j],c[16+j]); f16(r,h?w.b:w.a);}
NI void top1(const V*RS c,const T31&w,int h,V*RS d){V r[16]; if(h)top(c,w,1,r); else top(c,w,0,r); UN for(int j=0;j<16;j++)_mm512_stream_si512(d+2L*CH*NB*j,r[j]);}
static V*E1; NI void topp(int cs,V*E0=::E0){constexpr long so=2L*CH*NB; PF for(int k=0;k<KM;k++){for(int i0=0;i0<2*CH;i0+=64)UN for(int h=0;h<2;h++)for(int i=i0;i<i0+64;i++){V r[16]; top(CF+((size_t)k*2*CH+i)*NCH,TT[cs],h,r); V*d=E0+16*h*so+2*CH*k+i; UN for(int j=0;j<16;j++)_mm512_stream_si512(d+so*j,r[j]);} _mm_sfence();}}
AI V npl(int t,int l,const V*o){V x=o>=TR&&o<TR+2*NLF?_mm512_add_epi64(S1(o-TR-(NLF>>l)),_mm512_setr_epi64(0,1,2,3,4,5,6,7)):_mm512_srli_epi64(HIX,l),p=S1(PAD(t,npw_(l,0))); return TNI?vx(p,_mm512_slli_epi64(x,8)):p;} AI void kxr(V*s,int k){static_assert(KB0||NB>4,""); if(TNK&&KB0&&!k)UN for(int j=0;j<4;j++)s[12+j]=S1(NKY[j]); if(TNK&&!KB0&&k<4)s[16]=vx(s[16],S1(NKY[k]));}
constexpr int CLL=(NDG-64*NCB+67)/4,CLC=(2+16*NCB+CLL)/17+1; static_assert(DN_&&N0B==1&&SL==8&&XS==2&&SC&&TNK==1&&!TNI&&TNR==64,"trim"); // lanes of the last block, calls a column
NI void kpm(V*s){V A[25]; UN for(int i=0;i<25;i++)A[i]=s[i]; kp8(A); UN for(int i=0;i<25;i++)s[i]=A[i];}
AI void hct(const V*a,const V*b,V*st,int k,V*leaf,const u64*salt,long ss){V A[18],*x=A+2; tq8(a,x); tq8(b,x+8); int n=k<NB-1?16:CLL,p=(2+16*k)%17; if(!k){UN for(int i=0;i<4;i++)A[i]=VL(salt+ss*i); UN for(int i=0;i<25;i++)st[i]=ZV; x=A;n=18;p=0;} int m=std::min(n,17-p); for(int i=0;i<m;i++)st[p+i]=vx(st[p+i],x[i]); if(p+m==17){kpm(st); for(int i=m;i<n;i++)st[i-m]=vx(st[i-m],x[i]);} if(k==NB-1)st[16]=vx(st[16],S1(PAD(28,0))),kpm(st),tq8(st,leaf);}
AI int lpos(int x){return (x/SWD<<LV)+x%SWD;} // strata padded by zero words
NI void hc1(const V*RS e,V*RS st,int x,int k){x+=XO_; V a[8],b[8]; UN for(int i=0;i<8;i++){a[i]=_mm512_permutex2var_epi8(e[2*i],IL0,e[2*i+1]),b[i]=_mm512_permutex2var_epi8(e[2*i],IL1,e[2*i+1]);} hct(a,b,st,k,x<NST*SWD?TR+NLF+lpos(x):a,SLT+x,NX);}
NI void hnode(const V*e,int lv,V*o){V A[25],a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=e[2*i],b[i]=e[2*i+1]; tq8(a,A); tq8(b,A+8); if(tnw(lv)<64)UN for(int i=0;i<16;i++)A[i]=TNN&&i%8>5?S1(NKY[i/8*2+i%2]):_mm512_and_si512(A[i],S1(nmk(tnw(lv),i%8))); A[16]=npl(29,lv,o); UN for(int i=17;i<25;i++)A[i]=ZV; kp8(A); tq8(A,o);}
AI void uhi(V*d,int x){if(!PN)for(int p=0;p<2;p++)((u8*)d)[uF+2+p]^=UE[p][x],((u8*)d)[uF+66+p]^=UE[p][x]>>8;} // the part of U_p from degree k on
NI void commit(){for(int f=X32;f>=0;f--){XO_=f<<16; if(X32)std::swap(CF,CF2); topp(1,E1); for(int c=1;c<=NCS;c++){int cs=c%NCS; PF for(int o=0;o<32;o++){for(int k=0;k<NB;k++){TH V*b=SC_->b,*w=SC_->w,*ST=SC_->st,*s=(c&1?E1:E0)+2L*CH*(o*NB+k),*nd=(c&1?E0:E1)+2*CH*k+CH/16*o; const V*nc=CF+((size_t)k*2*CH+CH/16*o)*NCH; int base=N0*cs+CH*o; upto6(s,w,LCH,base);
   for(int u=0;u<CH;u+=64){int x=base+u; V*d=cs?b:s+2*u; p8x<0>(w+2*u,b,3,x); l8x<0>(b,d,x,8); if(k==kU)for(int i=0;i<64;i++)uhi(d+2*i,x+i); for(int i=0;i<8;i++){V*st=ST+(u/8+i)*25; UN for(int j=0;j<16;j++)PFT(s+2*CH+2*u+16*i+j); if(cs){int t=u/8+i; UN for(int j=0;j<(NCH+1)/2;j++)PFT(nc+2*CH*NCH+NCH*t/2+j); top1(nc+(t>>1)*NCH,TT[(c+1)%NCS],t&1,nd+(t&1)*32L*CH*NB+(t>>1));} hc1(d+16*i,st,x+8*i,k);}}} _mm_sfence();}}}
 PF for(int j=0;j<16;j++)if(j*NLF/16<NST<<LV)for(int lv=1,n=NLF/32;lv<10;lv++,n>>=1)for(int i=n*(16+j);i<n*(17+j);i+=8)hnode(TR+2*i,lv,TR+i); for(int lv=10;lv<=LV;lv++)for(int i=NLF>>lv;i<NLF+(NST<<LV)>>lv;i+=8)hnode(TR+2*i,lv,TR+i);}
static void cos0_(){topp(0); TH for(int o=0;o<32;o++)for(int k=0;k<NB;k++){V*s=E0+2L*CH*(o*NB+k),*w=SC_->w,*b=SC_->b; upto6(s,w,LCH,CH*o); for(int u=0;u<CH;u+=64)p8x<0>(w+2*u,b,3,CH*o+u),l8x<0>(b,s+2*u,CH*o+u,8);}}
// ---- multipliers: a slot's 128 weights (phases 0-3, 4-7) to 1,024 coefficients
static V DX8[8],QA,QB; static __mmask64 DK8[8]; static int DD[8]; static KV ZK[2];
AI V dus(V p){V w=p2l(p),e=_mm512_shldi_epi16(w,w,8); const __mmask64 od=0xaaaaaaaaaaaaaaaaULL; return vx(_mm512_mask_blend_epi8(od,af(w,DM[0]),af(w,DM[3])),_mm512_mask_blend_epi8(od,af(e,DM[1]),af(e,DM[2])));}
NI void mrow(const KV*y,V*o){KV t[2]; tha(y,t); tha(y+1,t+1); for(int q=0;q<16;q++){V a=dus(t[0].p[q]),b=dus(t[1].p[q]); UN for(int h=0;h<2;h++){V s=_mm512_permutex2var_epi64(a,h?QB:QA,b),r=ZV; UN for(int p=0;p<8;p++)r=vx(r,_mm512_maskz_shuffle_epi8(DK8[p],s,DX8[p])); o[2*q+h]=r;}}}
#define RWS (SC_->rws)
static void mflush(V*d,int n=1,int b0=0){V*t=RP>1?SC_->w:d; for(int q=0;q<32;q++)t64(RWS+q,32,t+64*q,1); if(RP>1)for(int b=0;b<n;b++){for(int j=0;j<128;j++)memcpy(d+2048*b+2*MU8*j,t+16*j+2*MU8*(b0+b),128*MU8); memset(d+2048*b+256*MU8,0,128);}} // n blocks of 128 mu coefficients
AI void ksc(const KV*a,K s,KV*o){SE e; sex(s,&e); dots(a->p,0,&e,0,1,o->p);}
static K GW[WP*(NWI+3&-4)+64];
static void wide(const K*sw){for(int w=0;w<17;w++)for(int h=0;h<2;h++){KV t; ksc(ZK+h,sw[w],&t); kv2aos(&t,GW+128*w+64*h);} GW[0]=K0;}
static void mult0(const K*sw,const KV*X,V*d){wide(sw); KV y,t; kb(kget(X+2,0),&y); tha(&y,&t); for(int j=0;j<16;j++)MB[j]=((u8*)&t.p[j])[0]; for(int k=0;k<N0B;k++,d+=2048){memset(RWS,0,sizeof RWS); for(int m=0;m<64;m++){int w=64*k+m-SW0; if(w<0||w>NWI)continue; K a[128]={}; if(w<NWI)memcpy(a+16,GW+WP*w,16*WP); else a[WP]=sw[0]; KV y[2]; aos2kv(a,y);aos2kv(a+64,y+1); mrow(y,RWS+32*m);}
  if(k==kM)for(int j=0;j<128;j++)((u16*)(RWS+32*uM))[8*j]=MB[j>>3]>>(j&7)&1; mflush(d); if(RP>1&&k==kM)d[256*MU8]=AW[k][0];}}
static void mults(const KV*La,const K*Lb,const K*Lc){PF for(int h=0;h<BV;h++){TH for(int m=0;m<64;m++){KV y[2]; for(int g=0;g<2;g++)ksc(La,DN_?gwt(Lb,Lc,gsl(h,g,m)):X32?sm(Lb[m>>1],Lc[4*h+2*g+(m&1)]):sm(Lb[m&31],Lc[4*h+2*(m>>5)+g]),y+g); mrow(y,RWS+32*m);} int k=N0B+RP*h; V*d=MC+2048L*k; mflush(d,RP); if(h<2)for(int j=0;j<128+(RP>1);j++)if(j>127||MB[j>>3]>>(j&7)&1)d[2*MU8*j]=vx(d[2*MU8*j],AW[k][0]),d[2*MU8*j+1]=vx(d[2*MU8*j+1],AW[k][1]);}}
template<int G> static void comb(const V*M,u16*t,int zp=0){static V r[512]; PF for(int x=0;x<N0;x+=1024){TH V*PW=SC_->w,*b=SC_->b,*AC=SC_->ac; for(int k=0;k<KM;k++){constexpr long st=G?4*MP:2048; const V*s=M+st*k,*nc=M+st*(k+1<NB?k+1:0); u64 m=MM[WB[x>>10]]; if(G){V*y=SC_->rws; for(int i=0;i<2048;i++)y[i]=i<2*MP-2048?vx(s[i],af(s[2048+i],m)):i<2*MP?s[i]:ZV; s=y;} upto6(s,PW,10,x);
    for(int u=0;u<1024;u+=64){const V*e=E0+2L*CH*(((x+u)>>LCH)*NB+k)+2*(u&CH-1); if(!G&&RP<2&&k<N0B+2)PW[2*u]=vx(PW[2*u],af(AW[k][0],m)),PW[2*u+1]=vx(PW[2*u+1],af(AW[k][1],m)); p8x<0>(PW+2*u,b,3,x+u); l8x<0>(b,b,x+u,8); macc(b,e,AC+3*u,64,!k,e+2*CH,4,nc+2*u);}} hsum(AC,1024,r+2*(x>>6));}
 if(PN)zadd(r,zp); low6<1>(r,N0/64,0); ft<1>(r,r,LCH-1,0); p2u(r,t,N0);}
static int gcomb(u8*o){if(PN)return ycomb(o); static u16 t[2][16384]; PF for(int k=0;k<KM;k++)acoef(k,AC_+4L*MP*k); int bad=0; for(int p=0;p<2;p++)comb<1>(AC_+2*MP*p,t[p]); for(int j=0;j<N0;j++){u32 w=t[0][j]|t[1][j]<<16; if(j<GL)memcpy(o+4*j,&w,4); if(j>=GL-1)bad|=w;} return bad;}
static int zcomb(u8*o){static u16 t[16384]; if(PN)zext(); int bad=0; static V*M2=X32?(V*)big(NB*131072L+65536):0; for(int p=0;p<=X32;p++){if(p)for(long i=0;i<2048L*KM;i+=2)M2[i]=MC[i],M2[i+1]=MC[i+1],mly(M2[i],M2[i+1]); comb<0>(p?M2:MC,t,p); for(int i=0;i<ZL;i++)memcpy(o+ZB*i+2*p,t+i,2); for(int i=ZL-KD*MU8;i<N0;i++)bad|=t[i];} return bad;}
static void rest(const int*x,u8*B,V*top,int rd){B+=oS; for(int s=0,q=0;s<NST*STS;s++)if(q<TQ&&x[q]>>LV==s)q++; else memcpy(rd?(u8*)(top+s):B,rd?B:(u8*)(top+s),TNR),B+=TNR;} // unopened subroots
static BM(*XM)[VQ];
static void xmt(const int*x,int n=VQ){for(int q=0;q<n;q++){u16 t[512]; t[0]=q<TQ; t[1]=pt32(x[q%TQ])>>q/TQ*16; for(int k=1;k<9;k++){u16 w=WB[x[q%TQ]>>k]; for(int i=0;i<(1<<k);i++)t[i+(1<<k)]=b16(t[i],w);} for(int i=0;i<512;i++)XM[i][q]=bm(t[i]);}}
NI void opens(const int*x,u8*B){int xl[TQ]; for(int q=0;q<TQ;q++)xl[q]=x[q]&65535; if(!FIXC||X32)xmt(xl,TQ); PF for(int k=0;k<KM;k++){V ac[2*TQ]; int q0[(2*NCS<<X32)+1]={}; for(int q=0;q<TQ;q++)for(int j=x[q]>>LCH+4;j<2*NCS<<X32;j++)q0[j+1]++; for(int q=0;q<q0[2];q++){const V*e=E0+2L*CH*((x[q]>>LCH)*NB+k)+2*(x[q]&CH-1); ac[2*q]=e[0];ac[2*q+1]=e[1];} for(int q=2*q0[2];q<2*TQ;q++)ac[q]=ZV;
  for(int i=0;i<CH;i++){for(int cs=1;cs<NCS<<X32;cs++)UN for(int h=0;h<2;h++){if(q0[2*cs+h]==q0[2*cs+h+1])continue; const V*c=(cs<NCS?CF:CF2)+((size_t)k*2*CH+2*i)*NCH; V l[16],r[16]; top(c,TT[cs%NCS],h,l); top(c+NCH,TT[cs%NCS],h,r); for(int q=q0[2*cs+h];q<q0[2*cs+h+1];q++)bma(l[x[q]>>LCH&15],r[x[q]>>LCH&15],XM[i][q],ac[2*q],ac[2*q+1]);}} if(k==kU)for(int q=q0[2];q<TQ;q++)uhi(ac+2*q,x[q]);
  for(int q=0;q<TQ;q++){V t[2]={_mm512_permutex2var_epi8(ac[2*q],IL0,ac[2*q+1]),_mm512_permutex2var_epi8(ac[2*q],IL1,ac[2*q+1])}; u8*d=B+oC+CS*q; if(XSW(k))memcpy(d+cof(NB)+8*(k-XB_),SLT+NX*((SL+3)/4+k-XB_)+x[q],8); if(!k)for(int j=0;j<(SL+3)/4;j++)((u64*)t)[j]^=SLT[NX*j+x[q]]; memcpy(d+cof(k),t,k==kU?2*uF+8:128);}}
 for(int q=0;q<TQ;q++)for(int d=0;d<LV;d++)memcpy(B+oC+CS*q+cof(NB)+8*XS+64*d,TR+(((NLF+lpos(x[q]))>>d)^1),64); rest(x,B,TR+(NLF>>LV),0); for(int q=0;q<TQ;q++)ncol(B+oC+CS*q,CS,NLV_,1,0);}
// values at the t points of 64 polynomials with 1,024 coefficients
template<int n> AI void ev8(const V*c,V*r,const u64(*m)[3],int q,int i,int e){for(;i<e;i++){const V*y=c+2*i; UN for(int j=0;j<8;j++){V a=y[0],b=y[1]; if(n>1)a=vx(a,af(y[1024],m[j][0])),b=vx(b,af(y[1025],m[j][0])); if(n==3)a=vx(a,af(y[2048],m[j][1])),b=vx(b,af(y[2049],m[j][1])); if(n>3)a=vx3(a,af(y[2048],m[j][1]),af(y[3072],m[j][2])),b=vx3(b,af(y[2049],m[j][1]),af(y[3073],m[j][2])); bma(a,b,XM[i][q+j],r[2*j],r[2*j+1]);}}}
template<int G> NI void ev1k(const V*c,V*ac,const int*x){constexpr int C=G?MP:128*MU8; for(int p=0;p<VQ;p+=8){int q=std::min(p,VQ-8); u64 m[8][3]; V r[16]; UN for(int j=0;j<8;j++){u8 a=WB[x[(q+j)%TQ]>>9],b=WB[x[(q+j)%TQ]>>10]; r[2*j]=r[2*j+1]=ZV,m[j][0]=MM[a],m[j][1]=MM[b],m[j][2]=MM[GM[a][b]];} ev8<C/512+1>(c,r,m,q,0,C%512); if(C>511)ev8<C/512>(c,r,m,q,C%512,512); UN for(int j=0;j<16;j++)ac[2*q+j]=r[j];}} // G: MP coefficients
AI void matv(V a,u64*m){VS(m,_mm512_shuffle_epi8(t8(a),_mm512_set4_epi32(0x08090a0b,0x0c0d0e0f,0x00010203,0x04050607)));}
static V(*RQ)[NB][2]; static KV YK[BETA][2];
static void ykv(const K*Lb,const K*Lc){K a[64]; KV u,v; if(DN_){K b[64]; for(int c=0;c<2*BV;c++){for(int m=0;m<64;m++){int g=GMP[64*c+m]; a[m]=g<NGR?Lb[g&31]:K0; b[m]=Lc[g>>5];} aos2kv(a,&u);aos2kv(b,&v); km(&u,&v,*YK+c);} return;} for(int m=0;m<64;m++)a[m]=Lb[X32?m>>1:m&31]; aos2kv(a,&u); for(int h=0;h<BETA;h++)for(int g=0;g<2;g++){KV w; kb(Lc[4*h+(g<<X32)],&v); kb(Lc[4*h+(X32?2*g+1:2+g)],&w); UN for(int p=0;p<16;p++)v.p[p]=_mm512_mask_mov_epi8(v.p[p],X32?0xaaaaaaaaaaaaaaaaULL:~0ULL<<32,w.p[p]); km(&u,&v,YK[h]+g);}}
static void rwhole(const KV*La,const K*Lb,const K*Lc,const K*sw,const KV*X,const int*x){static V ac[4+N0B][256]; xmt(x); mult0(sw,X,PW); for(int k=0;k<N0B;k++)ev1k<0>(PW+2048*k,ac[4+k],x); for(int j=0;j<(RP>1?2:4);j++){for(int m=0;m<64;m++){KV y[2]; int b=64*(j&1)+m; k0(y+1-(j>>1)); ksc(La,kap(b>>3,b&7),y+(j>>1)); mrow(y,RWS+32*m);} mflush(PW,RP/4+1); ev1k<0>(PW,ac[j],x); if(RP>2)ev1k<0>(PW+2048,ac[2+j],x);} ykv(Lb,Lc);
 for(int q=0;q<VQ;q++){for(int k=0;k<N0B;k++)RQ[q][k][0]=ac[4+k][2*q],RQ[q][k][1]=ac[4+k][2*q+1]; u8*a=(u8*)RQ[q][kM]+uM; if(q<TQ)*a^=WB[x[q]>>7+LM]; u64 M[2][32]; for(int o=0;o<2;o++)for(int j=0;j<(RP==2?2:4);j++)matv(ac[j][2*q+o],M[o]+8*j);
  for(int c=0;c<NCB;c++)UN for(int o=0;o<2;o++){const V*y=YK[c/RP][c%RP*2/RP].p; const u64*m=M[o]+(RP>2?c%2*16:0); V r=ZV; UN for(int p=0;p<(RP>1?16:32);p+=2)r=vx3(r,af(y[p],m[p]),af(y[p+1],m[p+1])); RQ[q][N0B+c][o]=r;} BM m=bm(*a|a[64]<<8); for(int k=N0B;k<N0B+2*RP;k+=RP)bma(AW[k][0],AW[k][1],m,RQ[q][k][0],RQ[q][k][1]); if(q>=TQ)for(int k=0;k<NB;k++){V*s=RQ[q][k],*d=RQ[q-TQ][k]; mly(s[0],s[1]); d[0]=vx(d[0],s[0]);d[1]=vx(d[1],s[1]);}}}
static V AQ[NB][2][2*TQ]; static void awhole(const int*x){for(int k=0;k<NB;k++){acoef(k,PW); for(int p=0;p<2;p++)ev1k<1>(PW+2*MP*p,AQ[k][p],x);}} // after rwhole
#include "modulus.h"
static void commit_init(){TH f_init(); smf_init(); for(int i=0;i<32768;i++)TB[i]=bm(WB[2*i]); u8 t[64],s[64]; for(int i=0;i<64;i++)t[i]=(i>>1)+64*(i&1),s[i]=2*i; IL0=VL(t); IL1=vx(IL0,_mm512_set1_epi8(32)); DE0=VL(s); DE1=vx(DE0,_mm512_set1_epi8(1));
 for(int c=0;c<NCS;c++){tw16(TT[c].a,32*c); tw16(TT[c].b,32*c+16); TT[c].t=S1(MM[WB[2*c]]);} QA=_mm512_setr_epi64(0,8,1,9,2,10,3,11); QB=_mm512_setr_epi64(4,12,5,13,6,14,7,15);
 auto cm=[](int a,int b){int m=0; for(int i=0;i<8;i++)if(b>>i&1)m^=a<<i; return m;}; int X[8]={1,2,6,12,18},G[8],*D=DD; for(int i=5;i<8;i++)X[i]=cm(18,X[i-4]); for(int p=0;p<MU8;p++){G[p]=0;D[p]=1<<p; for(int q=0;q<MU8;q++){int m=cm(X[p],X[q]); for(int i=14;i>=MU8;i--)if(m>>i&1)m^=(RP>1?X[MU8&7]:0x116)<<(i-MU8); G[p]|=(m>>MU8-1&1)<<q;}}
 for(int i=0;i<MU8;i++){int p=i; while(!(G[p]>>i&1))p++; std::swap(G[i],G[p]);std::swap(D[i],D[p]); for(int j=0;j<MU8;j++)if(j!=i&&G[j]>>i&1)G[j]^=G[i],D[j]^=D[i];} if(D[MU8-1]!=1){puts("dual");exit(1);}
 for(int p=0;p<8;p++){u64 m=0; for(int i=0;i<64;i++){t[i]=2*p+(i&1); m|=(u64)(D[p%MU8]<<p/MU8*MU8>>((i>>1)&7)&1)<<i;} DX8[p]=VL(t); DK8[p]=m;} for(int b=0;b<128;b++)kset(ZK+(b>>6),b&63,kap(b>>3,b&7));
 PW=(V*)big(8192*128); XM=(BM(*)[VQ])big(512*VQ*sizeof(BM)); RQ=(V(*)[NB][2])big(VQ*NB*128);}
static void commit_prover(){CF=(V*)big((size_t)(NB+1)*1664*MU8*128); if(X32)CF2=(V*)big((size_t)(NB+1)*1664*MU8*128); E0=(V*)big((size_t)NB*N0*128+(1<<18)); TR=(V*)big(NLF*128L); MC=(V*)big((NB+1)*131072L+65536); XP=(V(*)[NL][16])big(64*N0B*NL*1024); SLT=(u64*)big(NX*64); AC_=(V*)big(NB*256L*MP+(1<<18));}
