// commit.h: shapes, oracle G, transcript, commitment, g, z, openings
#include "circuit.h"
#include "kernels.h"
#include <map>
#include <array>
#ifndef GS
#define GS 19,18,18,18,18,20
#endif
constexpr int NB=BETA+1,KK=13312,ZL=14336,TP=TQ+7&-8,NLF=TP>128?131072:65536,C0=76+2*SD,L3=BETA>31?8:BETA>15?7:6,NET=BETA>31?64:32,QN=BETA>31?384:256,X3N=BETA>31?20:10,M3=1<<L3,NC=4*BETA,NU=M3-1,DL=94+M3-1,NP1=316,NP2=156,NP3=5*(M3-1)+1,WD=52,GB[6]={GS},NPS=576-NET;
constexpr size_t oP=32,oG=oP+16*NPW,oP1=oG+2*SD*KK,oP2=oP1+16*NP1,oP3=oP2+16*NP2,oV=oP3+16*NP3,oV0=oV+16*1664,oZ=oV0+16*DL,oN=oZ+2*ZL,oC=oN+24,CS=C0+128*BETA+576,BSZ=oC+TQ*CS;
constexpr size_t MO[7]={0,oG,oP2,oP3,oV,oZ,oN}; static_assert(8*HM>=TQ&&SWD%8==0&&SWD<=512&&TQ*SWD<=65536&&BETA<=63&&sizeof(Ports)==16*NPW,"shape");
static double lap[40],lt_; static const char*lnm[40]; static int li;
#define LAP(n) {double t_=now(),d_=t_-lt_; if(!lnm[li]||d_<lap[li])lap[li]=d_; lnm[li++]=n; lt_=t_;}
#define S1(x) _mm512_set1_epi64(x)
#define S4(x) _mm512_set1_epi32(x)
#include "wallet_oracle.h"
// ---- transcript
struct Rec{Xof c[6]; u8 q[128+64*6];};
static void rec0(Rec*r,const Stm*s){memset(r->q,0,sizeof r->q); memcpy(r->q,s->id,96);}
static int ask(Rec*r,int i,const u8*d){u8*e=r->q+128+64*i; memcpy(e,d,WD); e[63]=i+1; gin("q",r->q,192+64*i,r->c+i); u32 o[16]; gblk(r->c+i,0,o); memcpy(r->q+96,o+8,32); return !(o[0]&((1u<<GB[i])-1));}
static int derive(const Stm*s,const u8*stub,Rec*r){rec0(r,s); int ok=1; for(int i=0;i<6;i++)ok&=ask(r,i,stub+WD*i); return ok;}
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
static K coinr(const Xof*x,int m,int from){for(int j=from;;j++){K w[4]; gblk(x,1+j/4,w); u128 t; memcpy(&t,w+j%4,16); if(m>=0){if(t>>8)return w[j%4]; int in=0; for(int a=0;a<m;a++)in|=WB[a]==(int)t; if(!in)return w[j%4];}else if(t>>64)return w[j%4];}}
static void posn(const Xof*c,int*x){u32 r[TQ+16]; for(int i=0;(SWD<512?16:32)*i<TQ;i++)gblk(c,1+i,r+16*i); for(int q=0;q<TQ;q++)x[q]=SWD*q+(SWD<512?(u64)r[q]*SWD>>32:((u16*)r)[q]&511);}
AI int lpos(int x){return x/SWD*512+x%SWD;} // the leaf of point x: strata are padded to 512 leaves by zero words
AI size_t gof(int j,int p){return p<4?8*j+2*p:SD>7?8*KK+8*j+2*(p-4):p<6?8*KK+4*j+2*(p-4):12*KK+2*j;} // where g holds part p of coefficient j
AI void gput(u8*o,int j,const u8*t){memcpy(o+8*j,t,8); memcpy(o+gof(j,4),t+8,SD>7?8:4); if(SD<8)memcpy(o+gof(j,6),t+12,2);}
static V AV[NB][SD][3],IL0,IL1,DE0,DE1; static u16 AU[SD][NB][64];
static void alphas(const Xof*c){static u8 b[(sizeof AU+1023)/1024*1024]; gout(c,b,257,sizeof b); memcpy(AU,b,sizeof AU); for(int p=0;p<SD;p++){for(int m=0;m<64;m++)if(m<16||m>37)AU[p][0][m]=m==38+p; for(int k=0;k<NB;k++){V a=VL(AU[p][k]),e=VL(AU[p][k]+32),*o=AV[k][p]; o[0]=_mm512_permutex2var_epi8(a,DE0,e); o[1]=_mm512_permutex2var_epi8(a,DE1,e); o[2]=vx(o[0],o[1]);}}}
// ---- commitment. CF[k][i<512][hi][e<26], E0[o<32][k][512][2]
static V*PL,*CF,*E0,*TR,*MC,*PW,(*XP)[NL][16]; static u64*SLT;
#define PG(g) (PL+(size_t)(g)*NL*8)
NI void coefs(){PF for(int kg=0;kg<2*KM;kg++){TH int k=kg>>1,g=kg&1; V*cb=SC_->cb; for(int e=0;e<NL;e++){int l=(e+25)%NL; V in[8][64]; for(int m=0;m<64;m++){const V*s=k?PG(GR(k-1,m&31,2*(m>>5)+g))+8*l:XP[m][e]+8*g; UN for(int j=0;j<8;j++)in[j][m]=s[j],PFT(s+(e?8:-200)+j);} for(int j=0;j<8;j++)t64(in[j],1,cb+j*NL+e,8*NL);} for(int z=0;z<64;z++){V*d=CF+((size_t)k*1024+16*z+8*g)*NL; for(int i=0;i<8*NL;i++)_mm512_stream_si512(d+i,cb[z*8*NL+i]);} _mm_sfence();}}
struct T31{V a[15],b[15],t;}; static T31 TT[4];
AI void top(const V*RS c,const T31&w,int h,V*r){UN for(int j=0;j<16;j++)r[j]=j<10?vx(c[j],GA(c[16+j],w.t)):c[j]; if(h)UN for(int j=0;j<10;j++)r[j]=vx(r[j],c[16+j]); f16(r,h?w.b:w.a);}
NI void top1(const V*RS c,const T31&w,int h,V*RS d){V r[16]; if(h)top(c,w,1,r); else top(c,w,0,r); UN for(int j=0;j<16;j++)_mm512_stream_si512(d+1024L*NB*j,r[j]);}
static V*E1; NI void topp(int cs,V*E0=::E0){constexpr long so=1024L*NB; PF for(int k=0;k<KM;k++){for(int i0=0;i0<1024;i0+=64)UN for(int h=0;h<2;h++)for(int i=i0;i<i0+64;i++){V r[16]; top(CF+((size_t)k*1024+i)*NL,TT[cs],h,r); V*d=E0+16*h*so+1024*k+i; UN for(int j=0;j<16;j++)_mm512_stream_si512(d+so*j,r[j]);} _mm_sfence();}}
template<int F> AI void hcol(const V*a,const V*b,V*st,V*leaf,const u64*salt,long ss){V A[25]; tq8(a,A); tq8(b,A+8); if(F==1){if(salt)UN for(int i=0;i<4;i++)A[i]=VL(salt+ss*i); UN for(int i=16;i<25;i++)A[i]=ZV;}else{UN for(int i=0;i<16;i++)A[i]=vx(A[i],st[i]); UN for(int i=16;i<25;i++)A[i]=st[i];} if(F==2)A[16]=vx(A[16],S1(PAD(27,0))); kp8(A); if(F==2)tq8(A,leaf); else UN for(int i=0;i<25;i++)st[i]=A[i];}
template<int F> NI void hc1(const V*RS e,V*RS st,int x){V a[8],b[8]; UN for(int i=0;i<8;i++){a[i]=_mm512_permutex2var_epi8(e[2*i],IL0,e[2*i+1]),b[i]=_mm512_permutex2var_epi8(e[2*i],IL1,e[2*i+1]);} hcol<F>(a,b,st,x<TQ*SWD?TR+NLF+lpos(x):a,SLT+x,65536);}
NI void hnode(const V*e,int lv,V*o){V A[25],a[8],b[8]; UN for(int i=0;i<8;i++)a[i]=e[2*i],b[i]=e[2*i+1]; tq8(a,A); tq8(b,A+8); A[16]=S1(PAD(28,lv)); UN for(int i=17;i<25;i++)A[i]=ZV; kp8(A); tq8(A,o);}
NI void commit(){topp(1,E1); for(int c=1;c<5;c++){int cs=c&3; PF for(int o=0;o<32;o++){for(int k=0;k<NB;k++){TH V*b=SC_->b,*w=SC_->w,*ST=SC_->st,*s=(c&1?E1:E0)+1024L*(o*NB+k),*nd=(c&1?E0:E1)+1024*k+32*o; const V*nc=CF+((size_t)k*1024+32*o)*NL; int base=16384*cs+512*o; p8x<0>(s,w,6,base);
   for(int u=0;u<512;u+=64){int x=base+u; V*d=cs?b:s+2*u; p8x<0>(w+2*u,b,3,x); l8x<0>(b,d,x,8); for(int i=0;i<8;i++){V*st=ST+(u/8+i)*25; UN for(int j=0;j<16;j++)PFT(s+1024+2*u+16*i+j); if(cs){int t=u/8+i; UN for(int j=0;j<13;j++)PFT(nc+1024*NL+13*t+j); top1(nc+(t>>1)*NL,TT[c+1&3],t&1,nd+(t&1)*16384L*NB+(t>>1));} if(!k)hc1<1>(d+16*i,st,x+8*i); else if(k<NB-1)hc1<0>(d+16*i,st,x+8*i); else hc1<2>(d+16*i,st,x+8*i);}}} _mm_sfence();}}
 PF for(int j=0;j<TP/8;j++)for(int lv=1;lv<10;lv++)for(int i=NLF+4096*j>>lv;i<NLF+4096*(j+1)>>lv;i+=8)hnode(TR+2*i,lv,TR+i);}
NI void gcomb(u8*o){PF for(int i=0;i<512;i++)for(int e=0;e<NL;e++){V c[3*SD]; UN for(int j=0;j<3*SD;j++)c[j]=ZV; const V*s=CF+(size_t)i*2*NL+e; for(int k=0;k<NB;k++,s+=1024*NL){V l=s[0],h=s[NL],t=vx(l,h); PFT(s+4*NL); PFT(s+5*NL); UN for(int p=0;p<SD;p++)c[3*p]=vx(c[3*p],gm(l,AV[k][p][0])),c[3*p+1]=vx(c[3*p+1],gm(h,AV[k][p][1])),c[3*p+2]=vx(c[3*p+2],gm(t,AV[k][p][2]));}
   V r[16]={}; UN for(int p=0;p<SD;p++)r[2*p]=vx(c[3*p],c[3*p+1]),r[2*p+1]=vx3(c[3*p+2],r[2*p],gm(c[3*p+1],VB0)); alignas(16) u8 t[16]; _mm_store_si128((K*)t,l4(h16(r))); gput(o,512*e+i,t);}}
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
 KV y,t; kb(kget(X+2,0),&y); tha(&y,&t); for(int j=0;j<128;j++)((u16*)(RWS+32*37))[8*j]=((u8*)&t.p[j>>3])[0]>>(j&7)&1; mflush(d);}
static void mults(const KV*La,const K*Lb,const K*Lc){PF for(int h=0;h<BETA;h++){TH for(int m=0;m<64;m++){KV y[2]; for(int g=0;g<2;g++)ksc(La,sm(Lb[m&31],Lc[4*h+2*(m>>5)+g]),y+g); mrow(y,RWS+32*m);} mflush(MC+2048L*(h+1));}}
static int zcomb(u8*o){static V r[512]; PF for(int x=0;x<16384;x+=1024){TH V*PW=SC_->w,*b=SC_->b,*AC=SC_->ac; for(int k=0;k<KM;k++){upto6(MC+2048L*k,PW,10,x); const V*nc=MC+2048L*(k+1<NB?k+1:0);
    for(int u=0;u<1024;u+=64){const V*e=E0+1024L*(((x+u)>>9)*NB+k)+2*(u&511); if(!k)((u8*)(PW+2*u))[37]^=WB[x>>10]; p8x<0>(PW+2*u,b,3,x+u); l8x<0>(b,b,x+u,8); macc(b,e,AC+3*u,64,!k,e+1024,4,nc+2*u);}} hsum(AC,1024,r+2*(x>>6));}
 low6<1>(r,256,0); ft<1>(r,r,8,0); static u16 t[16384]; p2u(r,t,16384); memcpy(o,t,2*ZL); int bad=0; for(int i=ZL;i<16384;i++)bad|=t[i]; return bad;}
static BM(*XM)[TQ];
static void xmt(const int*x){for(int q=0;q<TQ;q++){u16 t[512]; t[0]=1; for(int k=0;k<9;k++){u16 w=WB[x[q]>>k]; for(int i=0;i<(1<<k);i++)t[i+(1<<k)]=b16(t[i],w);} for(int i=0;i<512;i++)XM[i][q]=bm(t[i]);}}
NI void opens(const int*x,u8*B){if(!FIXC)xmt(x); PF for(int k=0;k<KM;k++){V ac[2*TQ]; int q0[9]={}; for(int q=0;q<TQ;q++)for(int j=x[q]>>13;j<8;j++)q0[j+1]++; for(int q=0;q<q0[2];q++){const V*e=E0+1024L*((x[q]>>9)*NB+k)+2*(x[q]&511); ac[2*q]=e[0];ac[2*q+1]=e[1];} for(int q=2*q0[2];q<2*TQ;q++)ac[q]=ZV;
  for(int i=0;i<512;i++){const V*c=CF+((size_t)k*1024+2*i)*NL; for(int cs=1;cs<4;cs++)UN for(int h=0;h<2;h++){V l[16],r[16]; top(c,TT[cs],h,l); top(c+NL,TT[cs],h,r); int q=32*cs+16*h; if(SWD==512)UN for(int j=0;j<16;j++)bma(l[j],r[j],XM[i][q+j],ac[2*(q+j)],ac[2*(q+j)+1]); else for(q=q0[2*cs+h];q<q0[2*cs+h+1];q++)bma(l[x[q]>>9&15],r[x[q]>>9&15],XM[i][q],ac[2*q],ac[2*q+1]);}}
  for(int q=0;q<TQ;q++){V t[2]={_mm512_permutex2var_epi8(ac[2*q],IL0,ac[2*q+1]),_mm512_permutex2var_epi8(ac[2*q],IL1,ac[2*q+1])}; u8*d=B+oC+CS*q; if(k)memcpy(d+C0+128*(k-1),t,128); else{for(int j=0;j<4;j++)((u64*)t)[j]=SLT[65536*j+x[q]]; memcpy(d,t,C0);}}}
 for(int q=0;q<TQ;q++)for(int d=0;d<9;d++)memcpy(B+oC+CS*q+C0+128*BETA+64*d,TR+(((NLF+lpos(x[q]))>>d)^1),64);}
// values at the t points of 64 polynomials with 1,024 coefficients
NI void ev1k(const V*c,V*ac,const int*x){u64 mq[TQ]; for(int q=0;q<TQ;q++)ac[2*q]=ac[2*q+1]=ZV,mq[q]=MM[WB[x[q]>>9]]; for(int i=0;i<512;i++,c+=2){V a=c[0],b=c[1],e=c[1024],f=c[1025]; if(SWD<512)for(int q=0;q<TQ;q++)bma(vx(a,af(e,mq[q])),vx(b,af(f,mq[q])),XM[i][q],ac[2*q],ac[2*q+1]); else for(int q=0;q<TQ;q+=2){u64 m=mq[q]; V l=vx(a,af(e,m)),h=vx(b,af(f,m)); bma(l,h,XM[i][q],ac[2*q],ac[2*q+1]); bma(vx(l,e),vx(h,f),XM[i][q+1],ac[2*q+2],ac[2*q+3]);}}}
AI void matv(V a,u64*m){VS(m,_mm512_shuffle_epi8(t8(a),_mm512_set4_epi32(0x08090a0b,0x0c0d0e0f,0x00010203,0x04050607)));}
static V(*RQ)[NB][2]; static KV YK[BETA][2];
static void ykv(const K*Lb,const K*Lc){K a[64]; KV u,v; for(int m=0;m<64;m++)a[m]=Lb[m&31]; aos2kv(a,&u); for(int h=0;h<BETA;h++)for(int g=0;g<2;g++){KV w; kb(Lc[4*h+g],&v); kb(Lc[4*h+2+g],&w); UN for(int p=0;p<16;p++)v.p[p]=_mm512_mask_mov_epi64(v.p[p],0xf0,w.p[p]); km(&u,&v,YK[h]+g);}}
static void rwhole(const KV*La,const K*Lb,const K*Lc,const K*sw,const KV*X,const int*x){static V ac[5][2*TQ]; xmt(x); mult0(sw,X,PW); ev1k(PW,ac[4],x); for(int j=0;j<4;j++){for(int m=0;m<64;m++){KV y[2]; int b=64*(j&1)+m; k0(y+1-(j>>1)); ksc(La,kap(b>>3,b&7),y+(j>>1)); mrow(y,RWS+32*m);} mflush(PW); ev1k(PW,ac[j],x);} ykv(Lb,Lc);
 for(int q=0;q<TQ;q++){RQ[q][0][0]=ac[4][2*q];RQ[q][0][1]=ac[4][2*q+1]; ((u8*)RQ[q][0])[37]^=WB[x[q]>>10]; u64 M[2][32]; for(int o=0;o<2;o++)for(int j=0;j<4;j++)matv(ac[j][2*q+o],M[o]+8*j);
  for(int h=0;h<BETA;h++)UN for(int o=0;o<2;o++){const V*y=YK[h][0].p; V r=ZV; UN for(int p=0;p<32;p+=2)r=vx3(r,af(y[p],M[o][p]),af(y[p+1],M[o][p+1])); RQ[q][h+1][o]=r;}}}
static void commit_init(){TH f_init(); smf_init(); for(int i=0;i<32768;i++)TB[i]=bm(WB[2*i]); u8 t[64],s[64]; for(int i=0;i<64;i++)t[i]=(i>>1)+64*(i&1),s[i]=2*i; IL0=VL(t); IL1=vx(IL0,_mm512_set1_epi8(32)); DE0=VL(s); DE1=vx(DE0,_mm512_set1_epi8(1));
 for(int c=0;c<4;c++){tw16(TT[c].a,32*c); tw16(TT[c].b,32*c+16); TT[c].t=S1(MM[WB[2*c]]);} QA=_mm512_setr_epi64(0,8,1,9,2,10,3,11); QB=_mm512_setr_epi64(4,12,5,13,6,14,7,15);
 auto cm=[](int a,int b){int m=0; for(int i=0;i<8;i++)if(b>>i&1)m^=a<<i; return m;}; int X[8]={1,2,6,12,18},G[8],*D=DD; for(int i=5;i<8;i++)X[i]=cm(18,X[i-4]); for(int p=0;p<8;p++){G[p]=0;D[p]=1<<p; for(int q=0;q<8;q++){int m=cm(X[p],X[q]); for(int i=14;i>7;i--)if(m>>i&1)m^=0x116<<(i-8); G[p]|=(m>>7&1)<<q;}}
 for(int i=0;i<8;i++){int p=i; while(!(G[p]>>i&1))p++; std::swap(G[i],G[p]);std::swap(D[i],D[p]); for(int j=0;j<8;j++)if(j!=i&&G[j]>>i&1)G[j]^=G[i],D[j]^=D[i];} if(D[7]!=1){puts("dual");exit(1);}
 for(int p=0;p<8;p++){u64 m=0; for(int i=0;i<64;i++){t[i]=2*p+(i&1); m|=(u64)(D[p]>>((i>>1)&7)&1)<<i;} DX8[p]=VL(t); DK8[p]=m;} for(int b=0;b<128;b++)kset(ZK+(b>>6),b&63,kap(b>>3,b&7));
 PW=(V*)big(8192*128); XM=(BM(*)[TQ])big(512*TQ*sizeof(BM)); RQ=(V(*)[NB][2])big(TQ*NB*128);}
static void commit_prover(){CF=(V*)big((size_t)(NB+1)*KK*128); E0=(V*)big((size_t)NB*16384*128+(1<<18)); TR=(V*)big(NLF*128L); MC=(V*)big(NB*131072L+65536); XP=(V(*)[NL][16])big(64*NL*1024); SLT=(u64*)big(65536*32);}
