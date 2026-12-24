// kernels. register = one lane, byte pos(z)=z^7, bit 4*dlow+i = instance
#define GA(x,m) _mm512_gf2p8affine_epi64_epi8(x,_mm512_set1_epi64(m),0)
#define GT(x,s) _mm512_gf2p8affine_epi64_epi8(s,x,0)
#define GMUL _mm512_gf2p8mul_epi8
#define CL _mm512_clmulepi64_epi128
#define U(n) _Pragma("GCC unroll 32")
#ifdef _OPENMP
#define OWN static __thread // scratch of one thread
#else
#define OWN static
#endif
static u64 MW[256],M0[64],M1,PH0,PH1; static V ROT[64],RCV[24],PERM,PERMI,SEL,SELR;
static void k_init(){ for(int d=0;d<256;d++)MW[d]=MM[W8[d]]; u8 c[8];
 for(int i=0;i<4;i++)c[i]=c[4+i]=rv[i]; M1=mat_cols(c); for(int i=0;i<4;i++){c[i]=rv[i];c[4+i]=0;} PH0=mat_cols(c); for(int i=0;i<4;i++){c[i]=0;c[4+i]=rv[i];} PH1=mat_cols(c);
 for(int h=0;h<64;h++){u8 t=W8[2*h]; for(int i=0;i<4;i++){c[i]=GM[rv[i]][1^t]; c[4+i]=GM[rv[i]][t];} M0[h]=mat_cols(c);}
 u8 b[64]; for(int r=0;r<64;r++){for(int z=0;z<64;z++)b[z^7]=((z-r)&63)^7; ROT[r]=VL(b);}
 for(int r=0;r<24;r++){for(int z=0;z<64;z++)b[z^7]=(RC[r]>>z&1)?255:0; RCV[r]=VL(b);}
 for(int j=0;j<8;j++)for(int q=0;q<8;q++)b[8*j+q]=8*q+j; PERM=VL(b);
 for(int q=0;q<8;q++)for(int n=0;n<8;n++)b[8*q+7-n]=8*n+q; PERMI=VL(b);
 SEL=_mm512_set1_epi64(0x8040201008040201ULL); SELR=_mm512_set1_epi64(0x0102040810204080ULL);}
AI V gab(V x,const u64*m){V r; asm("vgf2p8affineqb $0,%2%{1to8%},%1,%0":"=v"(r):"v"(x),"m"(*m)); return r;}
#define PB(i,x) _mm512_permutexvar_epi8(i,x)
AI void t8(V*a){V b[8],c[8];U() for(int i=0;i<8;i+=2){b[i]=_mm512_unpacklo_epi64(a[i],a[i+1]);b[i+1]=_mm512_unpackhi_epi64(a[i],a[i+1]);}
 U() for(int h=0;h<8;h+=4)U() for(int i=0;i<2;i++){c[h+i]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0x88);c[h+i+2]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0xdd);}
 U() for(int i=0;i<4;i++){a[i]=_mm512_shuffle_i64x2(c[i],c[i+4],0x88);a[i+4]=_mm512_shuffle_i64x2(c[i],c[i+4],0xdd);}}
// witness: 8 calls; stores the last B
AI void wit8(const u64*in,u64*out,int nout,V*B,int nr,int fl,const V*fm_){ V A[25];
 U() for(int q=0;q<3;q++){U() for(int n=0;n<8;n++)A[8*q+n]=VL(in+21*n+8*q); t8(A+8*q);} U() for(int i=0;i<21;i++)A[i]=GT(PB(PERMI,A[i]),SELR); for(int i=21;i<25;i++)A[i]=_mm512_setzero_si512();
 for(int r=0;r<nr;r++){V C[5],D[5],T[25]; U() for(int x=0;x<5;x++)C[x]=vx3(vx3(A[x],A[x+5],A[x+10]),A[x+15],A[x+20]);
  _mm_prefetch((char*)(in+672+16*r),_MM_HINT_T0);_mm_prefetch((char*)(in+680+16*r),_MM_HINT_T0);
  U() for(int x=0;x<5;x++)D[x]=vx(C[(x+4)%5],PB(ROT[1],C[(x+1)%5]));
  U() for(int y2=0;y2<5;y2++){V b[5]; U() for(int x2=0;x2<5;x2++){int y=x2,x=(x2+3*y2)%5; V t=vx(A[x+5*y],D[x]); b[x2]=RHO[x+5*y]?PB(ROT[RHO[x+5*y]],t):t; if(fm_&&r==fl)b[x2]=vx(b[x2],fm_[5*y2+x2]);}
   if(r==nr-1){U() for(int x=0;x<5;x++)_mm512_stream_si512(B+5*y2+x,b[x]);}
   U() for(int x=0;x<5;x++)T[5*y2+x]=_mm512_ternarylogic_epi64(b[x],b[(x+1)%5],b[(x+2)%5],0xd2);}
  U() for(int i=0;i<25;i++)A[i]=T[i]; A[0]=vx(A[0],RCV[24-nr+r]);}
 for(int i=0;i<nout;i++)VS(out+8*i,PB(PERM,GT(A[i],SEL)));}
AI void inv8(V*B,V rc){V a[25];
 {OWN V w[25]; V c[5],d[5]; U() for(int x=0;x<5;x++){V t[5]; U() for(int y=0;y<5;y++){int i=x+5*y; t[y]=i?PB(ROT[64-RHO[i]],B[PIx(x,y)]):B[0]; w[i]=t[y];} c[x]=vx3(vx3(t[0],t[1],t[2]),t[3],t[4]);}
  V c0[5]; U() for(int x=0;x<5;x++)c0[x]=c[x];
  U() for(int i=0;i<7;i++){int s=i<6?(1<<i)%5:2; U() for(int x=0;x<5;x++)d[x]=vx3(c[x],c[(x+5-s)%5],i<6?PB(ROT[1<<i],c[(x+s)%5]):c[(x+s)%5]); U() for(int x=0;x<5;x++)c[x]=d[x];}
  U() for(int i=0;i<25;i++)a[i]=vx3(w[i],c[i%5],c0[i%5]); a[0]=vx(a[0],rc);}
 U() for(int y=0;y<5;y++){V*c=a+5*y,o[5];
#define CI(p,q,r) _mm512_ternarylogic_epi64(p,q,r,0xd2)
  V t=CI(c[0],c[1],c[2]); o[3]=CI(c[3],c[4],t); o[1]=CI(c[1],c[2],o[3]); o[4]=CI(c[4],c[0],o[1]); o[2]=CI(c[2],c[3],o[4]); o[0]=CI(c[0],c[1],o[2]); U() for(int x=0;x<5;x++)B[5*y+x]=o[x];}}
#define PF1(p) _mm_prefetch((const char*)(p),_MM_HINT_T1)
#define PF2(p) {PF1(p);PF1(p+800);p++;}
typedef struct{F a,b,m,c;}KW; // theta-basis weights of one row: pair01, pair23, (mid a, mid b), (c0,c0^c1)
AI void wsum(V p0,V p1,V p2,V p3,V p4,V*ac,V KA,V KB,V KM,V KC){
 p0=PB(PERM,GT(p0,SEL));p1=PB(PERM,GT(p1,SEL));p2=PB(PERM,GT(p2,SEL));p3=PB(PERM,GT(p3,SEL));p4=PB(PERM,GT(p4,SEL)); V s=vx(p0,p1),t=vx(p2,p3);
 ac[0]=vx3(vx(CL(p0,KA,0),ac[0]),CL(p2,KB,0),CL(p4,KC,0)); ac[1]=vx3(vx(CL(p0,KA,1),ac[1]),CL(p2,KB,1),CL(p4,KC,1));
 ac[2]=vx3(vx(CL(s,KM,0),ac[2]),CL(t,KM,0x10),CL(p4,KC,0x10)); ac[3]=vx3(vx(CL(s,KM,1),ac[3]),CL(t,KM,0x11),CL(p4,KC,0x11));
 ac[4]=vx3(CL(p1,KA,0x10),CL(p3,KB,0x10),ac[4]); ac[5]=vx3(CL(p1,KA,0x11),CL(p3,KB,0x11),ac[5]);}
#define CHI(b,ac) wsum(vx3(b[0],b[2],GMUL(b[1],b[2])),vx3(b[1],b[3],GMUL(b[2],b[3])),vx3(b[2],b[4],GMUL(b[3],b[4])),vx3(b[3],b[0],GMUL(b[4],b[0])),vx3(b[4],b[1],GMUL(b[0],b[1])),ac,KA,KB,KM,KC)
#define BAR asm volatile("")
// software-pipelined step: weights p[] (ready) into ac, while making the next p[] from b[] (lin: add the linear part)
AI void pstep(V*p,const V*b,int lin,V*ac,V KA,V KB,V KM,V KC){V n[5],s=vx(p[0],p[1]),t=vx(p[2],p[3]);
#define N_(x) n[x]=GMUL(b[(x+1)%5],b[(x+2)%5]); if(lin)n[x]=vx3(n[x],b[x],b[(x+2)%5]);
 N_(0) N_(1) ac[0]=vx3(vx(CL(p[0],KA,0),ac[0]),CL(p[2],KB,0),CL(p[4],KC,0)); BAR;
 N_(2) N_(3) ac[1]=vx3(vx(CL(p[0],KA,1),ac[1]),CL(p[2],KB,1),CL(p[4],KC,1)); BAR;
 N_(4) n[0]=GT(n[0],SEL); n[1]=GT(n[1],SEL); ac[4]=vx3(CL(p[1],KA,0x10),CL(p[3],KB,0x10),ac[4]); BAR;
 n[2]=GT(n[2],SEL); n[3]=GT(n[3],SEL); ac[5]=vx3(CL(p[1],KA,0x11),CL(p[3],KB,0x11),ac[5]); BAR;
 n[4]=GT(n[4],SEL); p[0]=PB(PERM,n[0]); p[1]=PB(PERM,n[1]); ac[2]=vx3(vx(CL(s,KM,0),ac[2]),CL(t,KM,0x10),CL(p[4],KC,0x10)); BAR;
 p[2]=PB(PERM,n[2]); p[3]=PB(PERM,n[3]); ac[3]=vx3(vx(CL(s,KM,1),ac[3]),CL(t,KM,0x11),CL(p[4],KC,0x11)); p[4]=PB(PERM,n[4]);}
OWN V DUM[6];
#define PZ V p[5]; U() for(int x=0;x<5;x++)p[x]=_mm512_setzero_si512();
#define IB(u,v,t) {v=vx(v,u); u=vx(u,GA(v,t));}
#define FB(u,v,t) {u=vx(u,GA(v,t)); v=vx(v,u);}
#define KLD V KA=_mm512_broadcast_i32x4(k->a),KB=_mm512_broadcast_i32x4(k->b),KM=_mm512_broadcast_i32x4(k->m),KC=_mm512_broadcast_i32x4(k->c)
AI void fft16(V*a,int s){ U() for(int k=3;k>0;k--) U() for(int b=0;b<16;b+=2<<k){u64 t=MW[(s+b)>>k]; U() for(int i=b;i<b+(1<<k);i++)FB(a[i],a[i+(1<<k)],t)} U() for(int b=0;b<16;b+=2){a[b]=vx(a[b],gab(a[b+1],MW+s+b)); a[b+1]=vx(a[b+1],a[b]);}}
AI void fft16z(V*a){ U() for(int k=3;k>=0;k--) U() for(int b=0;b<16;b+=2<<k){u64 t=MW[b>>k]; U() for(int i=b;i<b+(1<<k);i++) if(b)FB(a[i],a[i+(1<<k)],t) else a[i+(1<<k)]=vx(a[i+(1<<k)],a[i]);}}
OWN V E1[128],E2[5*128],E3[5*32];
OWN const V*p1,*p2; // prefetch cursors
static void on_d(V*B,int inv,V rc,const KW*k0,V*acc,int rows){const V*q1=p1,*q2=p2; B-=25; PZ V*pa=DUM; const KW*k=k0; V h0=_mm512_set1_epi64(PH0),h1=_mm512_set1_epi64(PH1);
 for(int h=-1;h<64;h++,B+=25){ if(inv&&h<63)inv8(B+25,rc); asm volatile("":::"memory"); if(h<0)continue;
  for(int y=0;y<rows;y++){V b[5]; {KLD; U() for(int x=0;x<5;x++)b[x]=_mm512_gf2p8affine_epi64_epi8(B[5*y+x],h0,0); pstep(p,b,1,pa,KA,KB,KM,KC);} k=k0+y;
   {KLD; U() for(int x=0;x<5;x++)b[x]=_mm512_gf2p8affine_epi64_epi8(B[5*y+x],h1,0); pstep(p,b,1,acc+12*h,KA,KB,KM,KC);} pa=acc+12*h+6;
   if(rows==1){U() for(int x=0;x<5;x++)PF1(B+1600+x);} else {PF2(q1) PF2(q2)}}}
 {KLD; pstep(p,DUM,0,pa,KA,KB,KM,KC);} p1=q1;p2=q2;}
static void skip_row(const V*B,const KW*k,V*acc){ KLD; const V*q1=p1,*q2=p2;
 for(int x=0;x<5;x++){
  for(int g=0;g<8;g++){V a[16]; U() for(int h=0;h<8;h++){V r=B[25*(8*g+h)+x]; a[2*h]=gab(r,M0+8*g+h); a[2*h+1]=GA(r,M1);}
   U() for(int k2=1;k2<4;k2++) U() for(int b=0;b<16;b+=2<<k2){u64 t=MW[(16*g+b)>>k2]; U() for(int i=b;i<b+(1<<k2);i++)IB(a[i],a[i+(1<<k2)],t)}
   U() for(int i=0;i<16;i++)E1[16*g+i]=a[i]; if(x)PF2(q1)}
  for(int i=0;i<16;i+=2){V a[8],c[8]; U() for(int h=0;h<8;h++){a[h]=E1[16*h+i];c[h]=E1[16*h+i+1];}
#define I2(u,v,t) IB(a[u],a[v],MW[t]) IB(c[u],c[v],MW[t])
#define F2(u,v,t) FB(a[u],a[v],MW[t]) FB(c[u],c[v],MW[t])
   I2(6,7,6) I2(4,5,4) I2(2,3,2) a[1]=vx(a[1],a[0]); c[1]=vx(c[1],c[0]);
   I2(5,7,2) I2(4,6,2) a[3]=vx(a[3],a[1]); c[3]=vx(c[3],c[1]); a[2]=vx(a[2],a[0]); c[2]=vx(c[2],c[0]);
   U() for(int h=3;h>=0;h--){V t=GA(vx(a[h],a[h+4]),MW[2]),u=GA(vx(c[h],c[h+4]),MW[2]); a[h]=vx(a[h],t); a[h+4]=vx(a[h+4],t); c[h]=vx(c[h],u); c[h+4]=vx(c[h+4],u);}
   F2(1,3,4) F2(5,7,6) F2(0,2,4) F2(4,6,6) F2(0,1,8) F2(2,3,10) F2(4,5,12) F2(6,7,14)
   U() for(int h=0;h<8;h++){E2[80*h+16*x+i]=a[h];E2[80*h+16*x+i+1]=c[h];}}}
 PZ V*pa=DUM;
 for(int g=0;g<8;g++){ for(int x=0;x<5;x++){V a[16]; U() for(int i=0;i<16;i++)a[i]=E2[80*g+16*x+i]; fft16(a,128+16*g); U() for(int i=0;i<16;i++)E3[5*i+x]=a[i]; if(x)PF2(q2)}
  for(int i=0;i<16;i++){V b[5]; U() for(int x=0;x<5;x++)b[x]=E3[5*i+x]; pstep(p,b,1,pa,KA,KB,KM,KC); pa=acc+6*(128+16*g+i); if(i&1)PF2(q1) else PF2(q2)}} pstep(p,DUM,0,pa,KA,KB,KM,KC); p1=q1;p2=q2;}
// evaluates one lane's polynomials at the challenge, as Goppa syndromes (Lemma 9 of notes/short-proofs/batch-keccak-prover.md): 64 registers -> 16
typedef struct{u64 FM[128],CT[16][16],RM[16][16]; u8 IY[32];}KT;
#define TB(u,v,t) {u=vx(u,v); v=vx(v,GA(u,t));}
#define PF4(p) {PF1(p);PF1(p+400);PF1(p+800);PF1(p+1200);p++;}
OWN V L0[80],L1[80];
// second=0: o, loc <- a0 ; second=1: o, loc <- a1 + add
AI void fold_l(const KT*kt,const V*B,V*o,V*loc,const V*add,int pf){V s[16]; const V*q1=p1,*q2=p2; U() for(int i=0;i<16;i++)s[i]=add?add[i]:_mm512_setzero_si512();
 for(int g=0;g<8;g++){ U() for(int b=0;b<2;b++){V a[8]; U() for(int h=0;h<8;h++)a[h]=gab(B[25*(8*g+h)],kt->FM+2*(8*g+h)+b);
   if(pf&&g<5){if(b)PF4(q1) else PF4(q2)}
   U() for(int q=0;q<4;q++)TB(a[2*q],a[2*q+1],MW[8*g+2*q])
   TB(a[0],a[2],MW[4*g]) TB(a[1],a[3],MW[4*g]) TB(a[4],a[6],MW[4*g+2]) TB(a[5],a[7],MW[4*g+2])
   U() for(int i=0;i<4;i++){V h=vx(a[i],a[i+4]); s[b+2*i]=vx(s[b+2*i],h); s[b+2*i+8]=vx3(s[b+2*i+8],a[i+4],GA(h,MW[2*g]));}}}
 U() for(int i=0;i<16;i++){loc[i]=s[i]; if(o)_mm512_stream_si512(o+i,s[i]);} if(pf){p1=q1;p2=q2;}}
static V ZR[16];
static void fold_s(const KT*kt,const V*B,V*o,V*loc,const V*add){fold_l(kt,B,o,loc,add,1);}
static void fold_p(const KT*kt,const V*B,V*o,V*loc,const V*add){fold_l(kt,B,o,loc,add,0);}
AI void toev(const KT*kt,const V*a,int x,const V*pf,V*st){V s[16],n[16]; U() for(int i=0;i<16;i++)s[i]=a[i]; U() for(int l=0;l<16;l++){V t=gab(s[0],&kt->CT[0][l]); int j=1; U() for(;j+1<=15-l;j+=2)t=vx3(t,gab(s[j],&kt->CT[j][l]),gab(s[j+1],&kt->CT[j+1][l])); if(j<=15-l)t=vx(t,gab(s[j],&kt->CT[j][l])); E1[l]=t; if(pf)PF1(pf+l); if(st)_mm512_stream_si512(st+15-l,s[15-l]);}
 asm volatile("":::"memory"); U() for(int i=0;i<16;i++)n[i]=E1[i]; fft16z(n); U() for(int i=0;i<16;i++)E3[5*i+x]=n[i];
 asm volatile("":::"memory"); U() for(int i=0;i<16;i++)n[i]=E1[i]; fft16(n,16); U() for(int i=0;i<15;i++)E3[5*(16+i)+x]=n[i];}
// prefetch mode 1: fold streams, 2: tail tables f0,f1 (80 lines each)
AI void inf_r(const KT*kt,const V*s,const KW*k,V*acc,int mode,const V*f0,const V*f1){const V*q1=p1,*q2=p2; for(int x=0;x<5;x++){toev(kt,s+16*x,x,mode==2?f0+16*x:0,mode<2?(V*)f1+16*x:0); if(mode==1){PF4(q1)PF4(q2)PF4(q1)PF4(q2)PF4(q1)PF4(q2)}}
 KLD; V p[5]; U() for(int x=0;x<5;x++)p[x]=PB(PERM,GT(GMUL(E3[(x+1)%5],E3[(x+2)%5]),SEL)); for(int i=0;i<31;i++){V b[5]; U() for(int x=0;x<5;x++)b[x]=E3[5*i+5+x]; pstep(p,b,0,acc+6*i,KA,KB,KM,KC);
  if(mode==2&&i<27){PF1(f1+3*i);PF1(f1+3*i+1);PF1(f1+3*i+2);} if(mode<2&&i<20){U() for(int q=0;q<4;q++)_mm512_stream_si512((V*)f0+4*i+q,L0[4*i+q]);} if(mode==1&&i<30){if(i&1)PF4(q1) else PF4(q2)}} if(mode==1){p1=q1;p2=q2;}}
static void inf1(const KT*kt,const V*s,const KW*k,V*acc,V*f0,V*f1){inf_r(kt,s,k,acc,1,f0,f1);}
static void inf2(const KT*kt,const V*s,const KW*k,V*acc,const V*f0,const V*f1){inf_r(kt,s,k,acc,2,f0,f1);}
static void zero_row(const KT*kt,const V*a0,const KW*k,V*acc){ for(int x=0;x<5;x++)toev(kt,a0+16*x,x,0,0);
 KLD; for(int i=0;i<31;i++){V*b=E3+5*i,c[5]; u64 m=MM[kt->IY[i]]; U() for(int x=0;x<5;x++)c[x]=GA(b[x],m);
  wsum(vx3(c[0],c[2],GMUL(b[1],b[2])),vx3(c[1],c[3],GMUL(b[2],b[3])),vx3(c[2],c[4],GMUL(b[3],b[4])),vx3(c[3],c[0],GMUL(b[4],b[0])),vx3(c[4],c[1],GMUL(b[0],b[1])),acc+6*i,KA,KB,KM,KC);}}
// a0 <- a0 + add + R*s1
static void rho_lane(const KT*kt,V*a0,const V*s1,const V*add){V s[16]; U() for(int i=0;i<16;i++)s[i]=s1[i];
 for(int l=0;l<16;l++){const u64*R=kt->RM[l]; PF1(s1+400+l); V t=a0[l],u=vx3(add[l],gab(s[0],R),gab(s[1],R+1)); U() for(int j=2;j<14;j+=4){t=vx3(t,gab(s[j],R+j),gab(s[j+1],R+j+1)); u=vx3(u,gab(s[j+2],R+j+2),gab(s[j+3],R+j+3));} a0[l]=vx3(vx(t,u),gab(s[14],R+14),gab(s[15],R+15));}}
// accumulators -> F by GFNI: EV[o][i] = 8x8 block (out byte o, in byte i<32) of the map theta-poly -> F
AI void t16(V*a){V b[16]; U() for(int i=0;i<16;i+=2){b[i]=_mm512_unpacklo_epi32(a[i],a[i+1]);b[i+1]=_mm512_unpackhi_epi32(a[i],a[i+1]);}
 U() for(int h=0;h<16;h+=4)U() for(int i=0;i<2;i++){a[h+2*i]=_mm512_unpacklo_epi64(b[h+i],b[h+i+2]);a[h+2*i+1]=_mm512_unpackhi_epi64(b[h+i],b[h+i+2]);}
 U() for(int h=0;h<16;h+=8)U() for(int i=0;i<4;i++){b[h+i]=_mm512_shuffle_i32x4(a[h+i],a[h+i+4],0x88);b[h+i+4]=_mm512_shuffle_i32x4(a[h+i],a[h+i+4],0xdd);}
 U() for(int i=0;i<8;i++){a[i]=_mm512_shuffle_i32x4(b[i],b[i+8],0x88);a[i+8]=_mm512_shuffle_i32x4(b[i],b[i+8],0xdd);}}
static void ev_make(u64(*EV)[32],const F*pw){for(int i=0;i<32;i++)for(int o=0;o<16;o++){u64 m=0; for(int k=0;k<8;k++)m|=(u64)((u8*)(pw+8*i+k))[o]<<(8*(7-k)); EV[o][i]=_mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8(_mm_set1_epi64x(0x0102040810204080ULL),_mm_set1_epi64x(m),0));}}
static void acc_red(V*acc,int n,u64(*EV)[32],F*out){u8 ia[64],ib[64]; for(int j=0;j<16;j++)for(int e=0;e<4;e++){ia[4*j+e]=16*e+j; ib[16*e+j]=4*j+e;} V IA=VL(ia),IBk=VL(ib),I0=_mm512_set_epi64(11,10,3,2,9,8,1,0),I1=_mm512_set_epi64(15,14,7,6,13,12,5,4); OWN V r[16],hh[16];
 for(int p=0;p<n;p+=8){V a[16]; U() for(int i=0;i<16;i++){V*q=acc+6*(p+i/2)+(i&1),l=q[0],h=q[4],m=vx3(q[2],l,h); a[i]=PB(IA,vx(l,_mm512_bslli_epi128(m,8))); hh[i]=PB(IA,vx(h,_mm512_bsrli_epi128(m,8)));}
  for(int s=0;s<2;s++){ if(s){U() for(int i=0;i<16;i++)a[i]=hh[i];} t16(a); for(int o=0;o<16;o++){const u64*R=EV[o]+16*s; V t=s?r[o]:_mm512_setzero_si512(); U() for(int j=0;j<16;j+=2)t=vx3(t,gab(a[j],R+j),gab(a[j+1],R+j+1)); r[o]=t;}}
  U() for(int i=0;i<16;i++)a[i]=r[i]; t16(a); U() for(int i=0;i<16;i+=2){V x=PB(IBk,a[i]),y=PB(IBk,a[i+1]); VS(out+8*p+4*i,_mm512_permutex2var_epi64(x,I0,y)); VS(out+8*p+4*i+4,_mm512_permutex2var_epi64(x,I1,y));}}}
