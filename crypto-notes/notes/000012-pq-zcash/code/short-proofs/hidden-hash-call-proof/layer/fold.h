// layer kernel: fold, tail kernels, setup
static u64 AL ly_FM[25][12][16];static u128 AL ly_off[25];static Z ly_ZT[16][2],ly_ZU[2][2],ly_ET[5][2];
static u128 ly_v80[25];
static void ly_mats(const u128*c,const u128*e){u128 AL y[2][96];const int n=ly_R==3?ly_kl>64?80:64:ly_kl>48?52:48;for(int w=0;w<25;w++){Z r0=ly_bk(c[w]),r1=ly_x64v(r0);u128*p=y[w&1];if(n==52)*(Z*)(p+n)=_mm512_inserti32x4(mfix(*(Z*)(e+n),r0,r1,LZ),(LX)ly_off[w],3);else ly_v80[w]=ly_mu(c[w],e[80]);for(int i=0;i<n;i+=4)*(Z*)(p+i)=mfix(*(Z*)(e+i),r0,r1,LZ);ly_mkc((Z*)ly_FM[w],p,(n+4)/8);}}
INL void ly_fi(const Z*s,Z*t,const int n){Z a[8],q[8];UN for(int i=0;i<8;i++)a[i]=7-i<n?s[5*(7-i)]:i?LZ:B64(-1);ly_trq(a,q);UN for(int i=0;i<8;i++)t[12*i]=AF(B64(0x8040201008040201ULL),PMT(q[i]));}
INL void ly_fg(const Z*s0,Z*o,const int k,const int nb){static Z tt[2][96];const int l=nb&1?6:8;for(int b=0;b<nb-1;b++)ly_fi(s0+40*b,tt[0]+b,8);ly_fi(s0+40*(nb-1),tt[0]+nb-1,l);
 for(int w=0;w<25;w++){int v=w+(w<24);const Z*s=s0+v/5*5*k+v%5,*M=(Z*)ly_FM[w];Z*n=tt[~w&1],f0=PMT(B64((u64)ly_off[w])),f1=PMT(B64((u64)(ly_off[w]>>64))),v0=B64((u64)ly_v80[w]),v1=B64((u64)(ly_v80[w]>>64));const u8*km=(u8*)(s0+w/5*5*k+w%5+400);
  _Pragma("nounroll")for(int i=0;i<16;i++){const u64*u=(u64*)(tt[w&1]+12*(i/2))+4*(i&1);Z*d=o+200*i+2*w,a[4],c[4];if(ly_G>1){UN for(int q=0;q<5;q++)__builtin_prefetch(s0+(w/5+1)*5*k+(w%5*16+i)*5+q,0,2);UN for(int q=0;q<8;q++)__builtin_prefetch(d+200+q/2*50+q%2,1);}if(i<nb-1)ly_fi(s+40*i,n+i,8);else if(i==nb-1)ly_fi(s+40*i,n+i,l);
   UN for(int q=0;q<4;q++)if(~nb&1)a[q]=f0,c[q]=f1;else{Z x=B64(u[48+q]);a[q]=AF(x,M[12]);c[q]=AF(x,M[13]);}
   UN for(int b=0;b<nb-1;b+=2){Z m0=M[2*b],m1=M[2*b+1],m2=M[2*b+2],m3=M[2*b+3];UN for(int q=0;q<4;q++){Z x=B64(u[8*b+q]),y=B64(u[8*b+8+q]);a[q]=X3(AF(x,m0),AF(y,m2),a[q]);c[q]=X3(AF(x,m1),AF(y,m3),c[q]);}asm volatile("":"+v"(c[0]),"+v"(c[1]),"+v"(c[2]),"+v"(c[3]),"+v"(a[0]),"+v"(a[1]),"+v"(a[2]),"+v"(a[3])::"memory");}
   UN for(int q=0;q<4;q++){Z x=PMT(a[q]),y=PMT(c[q]);if(nb==10){__mmask8 m=km[4*i+q];x=_mm512_mask_xor_epi64(x,m,x,v0);y=_mm512_mask_xor_epi64(y,m,y,v1);}d[50*q]=x;d[50*q+1]=y;}}}}
static __attribute__((noinline)) void ly_f3(const Z*s,Z*o){if(ly_kl>64)ly_fg(s,o,81,10);else ly_fg(s,o,81,8);}static __attribute__((noinline)) void ly_f2(const Z*s,Z*o){if(ly_kl>48)ly_fg(s,o,54,7);else ly_fg(s,o,54,6);}
#define LBAR(c) asm volatile("":"+v"(c[0]),"+v"(c[1]),"+v"(c[2]),"+v"(c[3]),"+v"(c[4]),"+v"(c[5])::"memory");
#define LM2(i,a,b,c,d) A[i]=X3(A[i],CL(a,b,0),CL(c,d,0));A[i+3]=X3(A[i+3],CL(a,b,17),CL(c,d,17));
#define LROW Z x0=X(a[0],a[4]),x1=X(a[1],a[5]),y0=X(a[2],a[8]),y1=X(a[3],a[9]),u0=X(a[4],a[8]),u1=X(a[5],a[9]),v0=X(a[6],a[8]),v1=X(a[7],a[9]);LM2(0,x0,y0,u0,v0)LM2(1,x1,y1,u1,v1)x0=X(x0,x1);y0=X(y0,y1);u0=X(u0,u1);v0=X(v0,v1);LM2(2,x0,y0,u0,v0)LBAR(A)
#define LM1(i,a,b) A[i]=X(A[i],CL(a,b,0));A[i+3]=X(A[i+3],CL(a,b,17));
#define LFIN(k) UN for(int e=0;e<2;e++){Z s=red(A[3*e],A[3*e+2],A[3*e+1]);R[k]=X3(R[k],CL(s,zt[e][0],0),CL(s,zt[e][1],1));R[k+1]=X3(R[k+1],CL(s,zt[e][0],16),CL(s,zt[e][1],17));}
INL void ly_ms(const Z*lo,Z*hi,const Z(*zt)[2],Z*R,const int ny){Z A[6]={LZ,LZ,LZ,LZ,LZ,LZ};
 UN for(int y=0;y<ny;y++){const Z*a=lo+10*y;LROW Z p=X(a[8],ly_ET[y][0]),q=X(a[9],ly_ET[y][1]);LM1(0,a[8],p)LM1(1,a[9],q)p=X(p,q);q=X(a[8],a[9]);LM1(2,p,q)LBAR(A)}
 A[2]=X3(A[2],A[0],A[1]);A[5]=X3(A[5],A[3],A[4]);LFIN(0)
 for(int i=0;i<6;i++)A[i]=LZ;Z s0=LZ,s1=LZ;
 UN for(int y=0;y<5;y++){Z a[10];UN for(int i=0;i<10;i++)hi[10*y+i]=a[i]=X(lo[10*y+i],hi[10*y+i]);if(y>=ny)continue;LROW s0=X(s0,a[8]);s1=X(s1,a[9]);}
 A[2]=X3(A[2],A[0],A[1]);A[5]=X3(A[5],A[3],A[4]);LM1(0,s0,s0)LM1(1,s1,s1)LFIN(2)}
static __attribute__((noinline)) void ly_m5(const Z*lo,Z*hi,const Z(*zt)[2],Z*R){ly_ms(lo,hi,zt,R,5);}static __attribute__((noinline)) void ly_m1(const Z*lo,Z*hi,const Z(*zt)[2],Z*R){ly_ms(lo,hi,zt,R,1);}
#define ly_msg (ly_ny>1?ly_m5:ly_m1)
INL void ly_kf(const Z*lo,const Z*hi,Z*o,Z r0,Z r1,int n){const Z p0=UL(r0,r0),q0=UH(r0,r0),p1=UL(r1,r1),q1=UH(r1,r1),k0=CL(r0,r1,0),k1=CL(r0,r1,17);for(int i=0;i<n;i+=2){__builtin_prefetch(lo+i+100);__builtin_prefetch(lo+i+101);__builtin_prefetch(hi+i+100);__builtin_prefetch(hi+i+101);Z l0=lo[i],l1=lo[i+1],d0=hi[i],d1=hi[i+1],x=X(d0,p1),y=X(d1,p0),u=X(d0,q1),v=X(d1,q0),f=CL(d0,d1,0),g=CL(d0,d1,17);
 Z a=X3(CL(x,y,0),f,k0),b=X3(CL(x,y,17),g,k0),c=X3(CL(u,v,0),f,k1),e=X3(CL(u,v,17),g,k1),t=UH(c,e);
 o[i]=X(X3(l0,UL(a,b),t),X3(_mm512_add_epi64(t,t),_mm512_slli_epi64(t,2),_mm512_slli_epi64(t,7)));o[i+1]=X3(X3(l1,UH(a,b),UL(c,e)),_mm512_srli_epi64(t,62),_mm512_srli_epi64(t,57));}}
INL void ly_wa(Z*R,u128 e,u128*q){for(int k=0;k<2;k++)q[k]^=ly_mu(e,ly_rd((LX)ly_hx(R[2*k]),(LX)ly_hx(R[2*k+1]),_mm_setzero_si128()));}
static void ly_setup(int R4,int g,int J){ly_R=R4;ly_G=g;ly_J=J;ly_kl=ly_k=27*R4;ly_lg=__builtin_ctz(g);ly_B=(Z*)pl_al((long)g*ly_k*1600+66560+g*204800L+(2<<20));ly_KS=ly_B+(long)g*ly_k*25+1040;
 u8 AL p[3][64];for(int i=0;i<64;i++)p[0][i]=i%8*8+i/8,p[1][i]=16*(7-i%8)+i/8,p[2][i]=p[1][i]+8;ly_PM=*(Z*)p[0];ly_PA[0]=*(Z*)p[1];ly_PA[1]=*(Z*)p[2];
 u128 AL L[128],x=1;u8 s[256];for(int i=0;i<255;i++)s[i]=x>>127,x=ly_mu(x,2);for(int i=0;i<128;i++){L[i]=0;for(int j=0;j<128;j++)L[i]|=(u128)s[i+j]<<j;}ly_mkc(ly_NH,L,16);
 for(int f=0;f<3;f++){for(int i=0;i<128;i++){x=(u128)1<<i;for(int j=0;j<(16<<f)-1;j++)x=ly_sq(x);L[i]=x;}ly_mkc(ly_FR[f],L,16);}
 x=2;for(int i=0;i<127;i++)x=ly_sq(x);ly_sx=x;for(u128 a=2;;a++){u128 w=0;x=a<<120|a;for(int i=0;i<64;i++)w^=x,x=ly_sq(ly_sq(x));if(w>1){ly_w=w;break;}}
 ly_n=ly_nc=0;ly_ir(3,0);ly_np=ly_n;}
// copies with i>=kl are dead: zero state, no RC, in unread, out zeroed
static void ly_live(int kl){ly_kl=kl;memset(ly_B,0,(long)ly_G*ly_k*1600);}
static u128 ly_rev(u128 a){LX x=_mm_gf2p8affine_epi64_epi8((LX)a,_mm_set1_epi64x(0x8040201008040201ULL),0);return (u128)_mm_shuffle_epi8(x,_mm_setr_epi8(15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0));}
// minimal polynomial (low 128 coefficients) of a 256-bit sequence
static u128 ly_bm(const u8*s){u128 C=0,B=1,w=0;int D=0;for(int n=0;n<256;n++){u64 b=s[n>>2]>>(2*(n&3)+1)&1,y=(u64)(C&w)^(u64)((C&w)>>64),d=-((__builtin_popcountll(y)^b)&1),c=d&-(u64)(D<=0);u128 md=(u128)d<<64|d,mc=(u128)c<<64|c,T=C;C^=B&md;B=((B^((B^T)&mc))<<1)|(c&1);D=(int)((D^c)-c)+1-(2&~c);w=w<<1|b;}if(D)abort();return ly_rev(C);}
