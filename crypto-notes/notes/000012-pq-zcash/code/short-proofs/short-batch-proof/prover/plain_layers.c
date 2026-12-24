// plain Keccak layers with short messages
#include "params.h"
#define UN _Pragma("GCC unroll 32")
#define AF(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define CL _mm512_clmulepi64_epi128
#define BQ _mm512_set1_epi64
#define BF _mm512_broadcast_i32x4
#define ZV _mm512_setzero_si512()
#define PB(i,x) _mm512_permutexvar_epi8(i,x)
#define NI static __attribute__((noinline))
enum{RW=1928,NB_=964}; // row: a[964] | b[964]; a[960]=1
static int LJ,JL; static V*BS,PM,PI_,IB,SELR,BD[HR][25]; static F*TA,*EQ; static u64*FMx; double pl_tm[8]; int pl_cheat=-1,pl_cm; static int nmsg; F pl_dl,end_c;
static void eqt(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(long i=(1L<<t)-1;i>=0;i--){F x=fm(o[i],r[t]); o[2*i]=fx(o[i],x); o[2*i+1]=x;}}
AI V gab(V x,const u64*m){V r; asm("vgf2p8affineqb $0,%2%{1to8%},%1,%0":"=v"(r):"v"(x),"m"(*m)); return r;}
AI void t8(V*a){V b[8],c[8];UN for(int i=0;i<8;i+=2){b[i]=_mm512_unpacklo_epi64(a[i],a[i+1]);b[i+1]=_mm512_unpackhi_epi64(a[i],a[i+1]);}
 UN for(int h=0;h<8;h+=4)UN for(int i=0;i<2;i++){c[h+i]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0x88);c[h+i+2]=_mm512_shuffle_i64x2(b[h+i],b[h+i+2],0xdd);}
 UN for(int i=0;i<4;i++){a[i]=_mm512_shuffle_i64x2(c[i],c[i+4],0x88);a[i+4]=_mm512_shuffle_i64x2(c[i],c[i+4],0xdd);}}
AI void t16(V*a){V b[16]; UN for(int i=0;i<16;i+=2){b[i]=_mm512_unpacklo_epi32(a[i],a[i+1]);b[i+1]=_mm512_unpackhi_epi32(a[i],a[i+1]);}
 UN for(int h=0;h<16;h+=4)UN for(int i=0;i<2;i++){a[h+2*i]=_mm512_unpacklo_epi64(b[h+i],b[h+i+2]);a[h+2*i+1]=_mm512_unpackhi_epi64(b[h+i],b[h+i+2]);}
 UN for(int h=0;h<16;h+=8)UN for(int i=0;i<4;i++){b[h+i]=_mm512_shuffle_i32x4(a[h+i],a[h+i+4],0x88);b[h+i+4]=_mm512_shuffle_i32x4(a[h+i],a[h+i+4],0xdd);}
 UN for(int i=0;i<8;i++){a[i]=_mm512_shuffle_i32x4(b[i],b[i+8],0x88);a[i+8]=_mm512_shuffle_i32x4(b[i],b[i+8],0xdd);}}
static void mkm(V*M,const F*w,int nl){for(int L=0;L<nl;L++)for(int o=0;o<16;o++){u8 c[64]; for(int j=0;j<64;j++)c[j^7]=((u8*)(w+64*L+j))[o]; M[16*L+o]=AF(BQ(0x0102040810204080ULL),VL(c));}}
static void mkf(u64*M,const F*e,long ng){for(long h=0;h<ng;h++)for(int o=0;o<16;o++){u64 m=0; for(int k=0;k<8;k++)m|=(u64)((u8*)(e+8*h+k))[o]<<(8*(7-k)); M[16*h+o]=_mm_cvtsi128_si64(_mm_gf2p8affine_epi64_epi8(_mm_set1_epi64x(0x0102040810204080ULL),_mm_set1_epi64x(m),0));}}
AI V h8(const V*a){V b[4],c[2]; UN for(int i=0;i<4;i++)b[i]=vx(_mm512_unpacklo_epi64(a[2*i],a[2*i+1]),_mm512_unpackhi_epi64(a[2*i],a[2*i+1])); UN for(int i=0;i<2;i++)c[i]=vx(_mm512_shuffle_i64x2(b[2*i],b[2*i+1],0x88),_mm512_shuffle_i64x2(b[2*i],b[2*i+1],0xdd)); return PB(PM,vx(_mm512_shuffle_i64x2(c[0],c[1],0x88),_mm512_shuffle_i64x2(c[0],c[1],0xdd)));}
AI V x64(V r){return vx(_mm512_bslli_epi128(r,8),CL(r,BQ(0x87),1));}
AI V fin(V l,V h){return vx3(l,_mm512_bslli_epi128(h,8),CL(h,BQ(0x87),1));}
AI V fma_(V a,V d,V r0,V r1){return fin(vx3(a,CL(d,r0,0),CL(d,r1,1)),vx(CL(d,r0,0x10),CL(d,r1,0x11)));}
#define MAC(c,x,y) {V x_=x,y_=y; (c)[0]=vx((c)[0],CL(x_,y_,0)); (c)[1]=vx((c)[1],CL(x_,y_,0x11)); (c)[2]=vx3((c)[2],CL(x_,y_,1),CL(x_,y_,0x10));}
AI F rd3(const V*c){return vh(vred(vx(c[0],_mm512_bslli_epi128(c[2],8)),vx(c[1],_mm512_bsrli_epi128(c[2],8))));}
static void cinit(){static int d; if(d++)return; f_init(); u8 b[64]; for(int i=0;i<64;i++)b[i]=i%8*8+i/8; PM=VL(b); for(int q=0;q<8;q++)for(int n=0;n<8;n++)b[8*q+7-n]=8*n+q; PI_=VL(b); for(int o=0;o<16;o++)for(int e=0;e<4;e++)b[16*(3-e)+o]=4*o+e; IB=VL(b); SELR=BQ(0x0102040810204080ULL);}
AI void trace(const V*in,V*o,long st){V A[25]; UN for(int i=0;i<25;i++)A[i]=in[i]; for(int r=24-HR;r<24;r++,o+=st){V C[5],B[25]; UN for(int x=0;x<5;x++)C[x]=vx3(vx3(A[x],A[x+5],A[x+10]),A[x+15],A[x+20]);
 UN for(int x=0;x<5;x++){V D=_mm512_rol_epi64(C[(x+1)%5],1); UN for(int y=0;y<5;y++)B[PIx(x,y)]=_mm512_rolv_epi64(vx3(A[x+5*y],D,C[(x+4)%5]),BQ(RHO[x+5*y]));}
 UN for(int i=0;i<25;i++){_mm512_stream_si512(o+i,B[i]); A[i]=_mm512_ternarylogic_epi64(B[i],B[i/5*5+(i+1)%5],B[i/5*5+(i+2)%5],0xd2);} A[0]=vx(A[0],BQ(RC[r]));}}
void pl_init(int lj,int jl){cinit(); LJ=lj;JL=jl; if(jl%256||lj<8||jl>1<<lj)abort(); BS=big(200L*HR*JL+65536); TA=big(16L*RW*(JL/32+8)); EQ=big(16L<<LJ); FMx=big(16L<<LJ); static V z[25]; trace(z,BD[0],25); _mm_sfence();}
void pl_out(const V*OI,V*OO){for(long g=0;g<1L<<(LJ-3);g++){V a[25]; memcpy(a,OI+25*g,1600); kp8(a,HR); memcpy(OO+25*g,a,1600);}}
#define TRB(p) AF(SELR,PB(PI_,p))
void pl_fold(const V*T,const F*r,F*S){long ng=1L<<(LJ-3); eqt(r,LJ,EQ); mkf(FMx,EQ,ng); static V ac[400]; memset(ac,0,sizeof ac);
 for(long g=0;g<ng;g+=8)for(int i=0;i<25;i++){V a[16]; UN for(int o=0;o<16;o++)a[o]=ac[16*i+o]; for(int h=0;h<8;h+=2){V x=TRB(T[25*(g+h)+i]),y=TRB(T[25*(g+h+1)+i]); const u64*q=FMx+16*(g+h); UN for(int o=0;o<16;o++)a[o]=vx3(a[o],gab(x,q+o),gab(y,q+16+o));} UN for(int o=0;o<16;o++)ac[16*i+o]=a[o];}
 for(int i=0;i<25;i++){t16(ac+16*i); for(int j=0;j<16;j++)VS(S+64*i+4*(j^1),PB(IB,ac[16*i+j]));}}
// ---- ending. a: B2|B0|B4|1 ; b: U0B1+U1B3+l2 | U4B1+U3B4+l0 | U2B3+l4 | sum l1B1+l3B3 ; l_x=U_x+U_(x+3)
static V U0[400],U1[400],UL[400];
static void prep(const F*U){for(int i=0;i<400;i++){U0[i]=VL(U+4*i); U1[i]=x64(U0[i]);} for(int L=0;L<25;L++)for(int j=0;j<16;j++)UL[16*L+j]=vx(U0[16*L+j],U0[16*(L/5*5+(L+3)%5)+j]);}
#define PL(d,k) vx(CL(d,u[16*k],0),CL(d,w[16*k],1))
#define PH(d,k) vx(CL(d,u[16*k],0x10),CL(d,w[16*k],0x11))
AI void mkrow(const V*B,int y,F*o,V*c){for(int j=0;j<16;j++){const V*u=U0+80*y+j,*w=U1+80*y+j,*l=UL+80*y+j; V b0=B[j],b1=B[16+j],b2=B[32+j],b3=B[48+j],b4=B[64+j]; F*p=o+64*y+4*j; VS(p,b2);VS(p+320,b0);VS(p+640,b4); p+=NB_;
  VS(p,fin(vx3(PL(b1,0),PL(b3,1),l[32]),vx(PH(b1,0),PH(b3,1)))); VS(p+320,fin(vx3(PL(b1,4),PL(b4,3),l[0]),vx(PH(b1,4),PH(b4,3)))); VS(p+640,fin(vx(PL(b3,2),l[64]),PH(b3,2))); MAC(c,b1,l[16]) MAC(c,b3,l[48])}}
AI void lastent(F*o,V*c){VS(o+960,ZV);VS(o+NB_+960,ZV); o[960]=F1; o[NB_+960]=rd3(c);}
static void mkab(const F*B,F*o){V c[3]={ZV,ZV,ZV},t[80]; for(int y=0;y<5;y++){memcpy(t,B+320*y,5120); mkrow(t,y,o,c);} lastent(o,c);}
static void LT(const F*W,F*u){F c[5][64]; memset(c,0,sizeof c); for(int x=0;x<5;x++)for(int y=0;y<5;y++)for(int z=0;z<64;z++){F w=W[64*PIx(x,y)+((z+RHO[x+5*y])&63)]; u[64*(x+5*y)+z]=w; c[x][z]=fx(c[x][z],w);}
 for(int x=0;x<5;x++)for(int z=0;z<64;z++){F d=fx(c[(x+1)%5][z],c[(x+4)%5][(z+1)&63]); for(int y=0;y<5;y++)u[64*(x+5*y)+z]=fx(u[64*(x+5*y)+z],d);}}
// needs prep(U). new weights on S (B=L S) and value
static void next2(const F*e,const F*f,F a,F b,F al,F*U,F*v){static F W[1600]; V c[3]={ZV,ZV,ZV},A=BF(al),A1=x64(A),E=BF(fm(al,f[960])),E1=x64(E);
 for(int y=0;y<5;y++)for(int j=0;j<16;j++){const V*u=U0+80*y+j,*w=U1+80*y+j,*l=UL+80*y+j; const F*p=e+64*y+4*j,*q=f+64*y+4*j; V e2=VL(p),e0=VL(p+320),e4=VL(p+640),f2=fma_(ZV,VL(q),A,A1),f0=fma_(ZV,VL(q+320),A,A1),f4=fma_(ZV,VL(q+640),A,A1); F*o=W+320*y+4*j; MAC(c,f2,l[32]) MAC(c,f0,l[0]) MAC(c,f4,l[64])
  VS(o,e0); VS(o+128,e2); VS(o+256,fin(vx(PL(f0,3),e4),PH(f0,3))); VS(o+64,fin(vx3(PL(f2,0),PL(f0,4),fma_(ZV,l[16],E,E1)),vx(PH(f2,0),PH(f0,4)))); VS(o+192,fin(vx3(PL(f2,1),PL(f4,2),fma_(ZV,l[48],E,E1)),vx(PH(f2,1),PH(f4,2))));}
 *v=fx(fx(a,e[960]),fx(fm(al,b),rd3(c))); LT(W,U);}
static void nextu(const F*x,F a,F b,F al,F*U,F*v){static F e[1024],W[64]; eqt(x,5,W); eqt(x+5,5,W+32); for(int i=0;i<32;i++)for(int j=0;j<32;j+=4)VS(e+32*i+j,vm(BF(W[i]),VL(W+32+j))); next2(e,e,a,b,al,U,v);}
// hidden ending: entry 33j+k, j<30; H1=sum_k A_k(T)B_k^rev(T) (59 el., 7 calls), H2 (65 el., 8 calls). B=0: verifier. The caller has put its terms (hid) on the open claim; incoming claim = *v+hid.
int(*end_hide)(Tr*,const void*,int); void(*end_term)(int,int,const F*,int),(*end_close)(F); int end_lie=-1;
int end_hid(Tr*t,const F*B,F*U,F*v){static F R[RW+64],a[30][36],b[30][36],e[1024],f[1024]; F h[68],p[68],q[68],m[2],o=F1; cinit(); prep(U); memset(h,0,sizeof h);
 if(B){mkab(B,R); memset(a,0,sizeof a);memset(b,0,sizeof b); for(int i=0;i<961;i++)a[i/33][i%33]=R[i],b[i/33][i%33]=R[NB_+i]; for(int i=0;i<30;i++)for(int j=0;j<30;j++)h[i+29-j]=fx(h[i+29-j],fdot(a[i],b[j],36)); if(pl_cm)h[29]=pl_dl; if(end_lie>=0&&end_lie<59)h[end_lie]=fx(h[end_lie],F1);}
 int i1=end_hide(t,h,118); if(end_term)end_term(i1,29,&o,1),end_close(*v); F x=tr_ch(t,0); p[0]=F1; for(int i=1;i<60;i++)p[i]=fm(p[i-1],x);
 if(B){F y=fdot(h,p,60); for(int k=0;k<33;k++){F s=F0,u=F0; for(int j=0;j<30;j++)s=fx(s,fm(p[j],a[j][k])),u=fx(u,fm(p[29-j],b[j][k])); a[0][k]=s;b[0][k]=u;} memset(h,0,sizeof h); for(int i=0;i<33;i++)for(int j=0;j<33;j++)h[i+32-j]=fx(h[i+32-j],fm(a[0][i],b[0][j])); if(pl_cm)h[32]=y; if(end_lie>=59&&end_lie<124)h[end_lie-59]=fx(h[end_lie-59],F1);}
 int i2=end_hide(t,h,130); if(end_term)end_term(i1,0,p,59),end_term(i2,32,&o,1),end_close(F0); x=tr_ch(t,0); q[0]=F1; for(int i=1;i<68;i++)q[i]=fm(q[i-1],x);
 if(B){m[0]=fdot(a[0],q,36); m[1]=F0; for(int k=0;k<33;k++)m[1]=fx(m[1],fm(q[32-k],b[0][k])); if(pl_cm)m[1]=fm(fdot(h,q,68),finv(m[0])); if(end_lie>=124)m[end_lie&1]=fx(m[end_lie&1],F1);}
 tr_send(t,m,2); if(end_term)end_term(i2,0,q,65),end_close(fm(m[0],m[1])); for(int k=0;k<33;k++)h[k]=q[32-k]; for(int j=0;j<30;j++){V s=BF(p[j]),s1=x64(s),u=BF(p[29-j]),u1=x64(u); for(int k=0;k<36;k+=4){VS(e+33*j+k,fma_(ZV,VL(q+k),s,s1));VS(f+33*j+k,fma_(ZV,VL(h+k),u,u1));}}
 next2(e,f,m[0],m[1],tr_ch(t,0),U,v); return !t->bad;}
static void snd(Tr*t,F*m,int n){if(pl_cheat>=nmsg&&pl_cheat<nmsg+n)m[pl_cheat-nmsg]=fx(m[pl_cheat-nmsg],F1); nmsg+=n; tr_send(t,m,n);}
static void endp(Tr*t,const F*R,F*U,F*v,int both){static F a[1024],b[1024]; F x[10],m[2]; if(end_lie>=0)pl_cheat=nmsg+end_lie%22; memset(a+960,0,1024);memset(b+960,0,1024); memcpy(a,R,16*NB_); memcpy(b,R+NB_,16*NB_);
 for(int k=0;k<10;k++){int h=512>>k; for(int i=0;i<h;i++)a[h+i]=fx(a[h+i],a[i]),b[h+i]=fx(b[h+i],b[i]); if(h>=4)m[0]=fdot(a,b,h),m[1]=fdot(a+h,b+h,h); else{m[0]=m[1]=F0; for(int i=0;i<h;i++)m[0]=fx(m[0],fm(a[i],b[i])),m[1]=fx(m[1],fm(a[h+i],b[h+i]));}
  snd(t,m,2); F p=x[k]=tr_ch(t,0); end_c=k?fm(end_c,p):p; *v=fx(m[0],fm(p,fx(fx(*v,m[1]),fm(p,m[1])))); V r0=BF(p),r1=x64(r0); if(h>=4)for(int i=0;i<h;i+=4){VS(a+i,fma_(VL(a+i),VL(a+h+i),r0,r1));VS(b+i,fma_(VL(b+i),VL(b+h+i),r0,r1));} else for(int i=0;i<h;i++)a[i]=fx(a[i],fm(p,a[h+i])),b[i]=fx(b[i],fm(p,b[h+i]));}
 m[0]=a[0];m[1]=b[0]; if(pl_cm&&both)m[1]=fm(*v,finv(m[0])); snd(t,m,1+both); if(!both&&(pl_cheat>=0||pl_cm))m[1]=fm(*v,finv(m[0])); if(end_lie>=0)pl_cheat=-1; nextu(x,m[0],m[1],tr_ch(t,0),U,v);}
// claim v=<U,chi(B)> on the folded state B (no RC). out: U,v with v=<U,S>, B=L S
void end_prove(Tr*t,const F*B,F*U,F*v,int both){static F R[RW]; cinit(); prep(U); mkab(B,R); endp(t,R,U,v,both);}
// both=1: the incoming claim is *v + hid; the caller owes cd[0]*hid = cd[1]
int end_verify(Tr*t,F*U,F*v,int both,F*cd){F x[10],m[2],c=F1; cinit(); prep(U); for(int k=0;k<10;k++){tr_send(t,m,2); F p=x[k]=tr_ch(t,0); *v=fx(m[0],fm(p,fx(fx(*v,m[1]),fm(p,m[1])))); c=fm(c,p);}
 tr_send(t,m,1+both); if(both)cd[0]=c,cd[1]=fx(*v,fm(m[0],m[1])); else{if(fz(m[0]))return 0; m[1]=fm(*v,finv(m[0]));} nextu(x,m[0],m[1],tr_ch(t,0),U,v); return !t->bad;}
static F rcw(const F*U,int l){F a=F0; for(int z=0;z<64;z++)if(RC[24-HR+l]>>z&1)a=fx(a,U[z]); return a;}
static F rnd(Tr*t,F*m,F*r,F*v){F q0=fx(*v,fm(*r,fx(m[0],m[1]))),p=tr_ch(t,0); *v=fx(q0,fm(p,fx(m[0],fm(p,m[1])))); return *r=p;}
int pl_verify(Tr*t,F*r,F*U,F*v){F m[2]; for(int l=HR-1;l>=0;l--){*v=fx(*v,rcw(U,l)); for(int i=LJ-1;i>=0;i--){tr_send(t,m,2); rnd(t,m,r+i,v);} if(!end_verify(t,U,v,0,0))return 0;} return !t->bad;}
// ---- grid on the 5 low bits of c
static V M[400],AC[243][3],GA[6][800],EL,EH,EM;
AI void pt(const V*s,const int bo,V*ac){V a[16]; UN for(int o=0;o<16;o++)a[o]=ZV; const V*m=M;
#define G_(i) (bo?_mm512_ternarylogic_epi64(s[i],s[(i)/5*5+((i)+1)%5],s[(i)/5*5+((i)+2)%5],0xd2):_mm512_and_si512(s[(i)/5*5+((i)+1)%5],s[(i)/5*5+((i)+2)%5]))
 {V p=G_(24); UN for(int o=0;o<16;o++)a[o]=AF(p,m[384+o]);} UN for(int i=0;i<24;i+=2){V p=G_(i),q=G_(i+1); UN for(int o=0;o<16;o++)a[o]=vx3(a[o],AF(p,m[16*i+o]),AF(q,m[16*i+16+o]));}
 V l=h8(a),h=h8(a+8),x=vx(l,h); ac[0]=vx3(ac[0],CL(l,EL,0),CL(l,EL,0x11)); ac[1]=vx3(ac[1],CL(h,EH,0),CL(h,EH,0x11)); ac[2]=vx3(ac[2],CL(x,EM,0),CL(x,EM,0x11));}
NI void pt0(const V*s,V*ac){pt(s,0,ac);} NI void pt1(const V*s,V*ac){pt(s,1,ac);}
static void rec(const V*s,int k,int ix,int bo){if(!k){(bo?pt1:pt0)(s,AC[ix]); return;} int n=25<<(k-1); rec(s,k-1,3*ix,bo); rec(s+n,k-1,3*ix+1,bo); V*d=GA[k-1]; for(int i=0;i<n;i++)d[i]=vx(s[i],s[n+i]); rec(d,k-1,3*ix+2,0);}
NI void foldrow(const V*B,const u64*q,F*o){V c[3]={ZV,ZV,ZV}; static V t[80]; for(int y=0;y<5;y++){for(int i=0;i<5;i++){const V*p=B+5*y+i; V a[16],x=TRB(p[0]),w=TRB(p[25]),u=TRB(p[50]),s=TRB(p[75]); UN for(int j=0;j<16;j++)a[j]=vx3(vx(gab(x,q+j),gab(w,q+16+j)),gab(u,q+32+j),gab(s,q+48+j)); t16(a); UN for(int j=0;j<16;j++)t[16*i+(j^1)]=PB(IB,a[j]);} mkrow(t,y,o,c);} lastent(o,c);}
NI void prod(const F*p,const F*q,F*o){V c[3]={ZV,ZV,ZV},d[3]={ZV,ZV,ZV}; for(int j=0;j<NB_;j+=4){V a=VL(p+j),b=VL(p+NB_+j); MAC(c,a,b) MAC(d,vx(a,VL(q+j)),vx(b,VL(q+NB_+j)))} o[0]=rd3(c);o[1]=rd3(d);}
NI void fold1(const F*p,const F*q,F*o,F r){V r0=BF(r),r1=x64(r0); for(int j=0;j<RW;j+=4){V a=VL(p+j); VS(o+j,fma_(a,vx(a,VL(q+j)),r0,r1));}}
#define TM(i) {double t_=now(); pl_tm[i]+=t_-t0; t0=t_;}
void pl_prove(Tr*t,const V*OI,F*r,F*U,F*v){double t0=now(); long st=25L*JL/8; nmsg=0; for(long g=0;g<JL/8;g++)trace(OI+25*g,BS+25*g,st); _mm_sfence(); TM(0)
 for(int l=HR-1;l>=0;l--){const V*B=BS+l*st; static F D[RW],T[243],bd[1600]; F m[2],e[32],o[2]; *v=fx(*v,rcw(U,l)); prep(U); mkm(M,U,25); int n=JL/32,N=1<<(LJ-5); eqt(r,LJ-5,EQ); memset(AC,0,sizeof AC);
  for(int i=0;i<1600;i++)bd[i]=uf(((u64*)&BD[l][i/64])[0]>>(i&63)&1); mkab(bd,D); F dv=fdot(D,D+NB_,NB_),sd=F0; for(int i=n;i<N;i++)sd=fx(sd,EQ[i]); TM(1)
  for(int b=0;b<n/8;b++){V x=VL(EQ+8*b),y=VL(EQ+8*b+4); EL=_mm512_permutex2var_epi64(x,_mm512_setr_epi64(0,2,4,6,8,10,12,14),y); EH=_mm512_permutex2var_epi64(x,_mm512_setr_epi64(1,3,5,7,9,11,13,15),y); EM=vx(EL,EH);
   for(int g=0;g<4;g++)for(int i=0;i<25;i++){V a[8]; UN for(int j=0;j<8;j++)a[j]=B[800L*b+100*j+25*g+i]; t8(a); UN for(int j=0;j<8;j++)GA[5][200*g+25*j+i]=PB(PM,a[j]);}
   rec(GA[5],5,0,1);}
  sd=fm(sd,dv); for(int i=0;i<243;i++){F lo=vh(AC[i][0]),hi=vh(AC[i][1]),mi=fx(vh(AC[i][2]),fx(lo,hi)); T[i]=fred(fx(lo,_mm_slli_si128(mi,8)),fx(hi,_mm_srli_si128(mi,8))); int bo=1; for(int k=i;k;k/=3)bo&=k%3<2; if(bo)T[i]=fx(T[i],sd);} TM(2)
  for(int k=0,s=81;k<5;k++,s/=3){eqt(r+LJ-5,4-k,e); F q[3]={F0,F0,F0}; for(int h=0;h<16>>k;h++){int ix=0; for(int j=3-k;j>=0;j--)ix=3*ix+(h>>j&1); for(int d=0;d<3;d++)q[d]=fx(q[d],fm(e[h],T[3*ix+d]));}
   m[0]=fx(fx(q[0],q[1]),q[2]); m[1]=q[2]; snd(t,m,2); F p=rnd(t,m,r+LJ-1-k,v); for(int j=0;j<s;j++){F*x=T+3*j; T[j]=fx(x[0],fm(p,fx(fx(fx(x[0],x[1]),x[2]),fm(p,x[2]))));}}
  eqt(r+LJ-5,5,e); mkf(FMx,e,4); F tv=T[0],p=F0; TM(1)
  for(int i=LJ-6;i>=0;i--){int first=i==LJ-6,no=n; if(!first)n=(n+1)/2; N/=2; for(int j=0;j<N;j++)EQ[j]=fx(EQ[2*j],EQ[2*j+1]); F q0=F0,q2=F0; sd=F0;
   for(int j=0;j<n;j+=2){for(int h=j;h<j+2&&h<n;h++)if(first)foldrow(B+100L*h,FMx,TA+(long)RW*h); else fold1(TA+2L*RW*h,2*h+1<no?TA+RW*(2L*h+1):D,TA+(long)RW*h,p); prod(TA+(long)RW*j,j+1<n?TA+RW*(j+1L):D,o); q0=fx(q0,fm(o[0],EQ[j/2])); q2=fx(q2,fm(o[1],EQ[j/2]));}
   for(int j=(n+1)/2;j<N;j++)sd=fx(sd,EQ[j]); q0=fx(q0,fm(sd,dv)); F q1=fx(fm(fx(tv,q0),finv(r[i])),q2); m[0]=q1;m[1]=q2; snd(t,m,2); p=rnd(t,m,r+i,v); tv=fx(q0,fm(p,fx(q1,fm(p,q2)))); if(first)TM(3)}
  fold1(TA,n>1?TA+RW:D,TA,p); TM(4) endp(t,TA,U,v,0); TM(5)}}
