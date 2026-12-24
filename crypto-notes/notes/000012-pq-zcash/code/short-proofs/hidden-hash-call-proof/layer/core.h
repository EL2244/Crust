// Layer kernel. Round order: i3,i2,i1,i0; instance bits HIGH first (g.., j2,j1,j0); z bits ly_zo = 5,4,3,0,1,2. axis = index into r[].
#include "head.h"
#include "fold.h"
static const int ly_zo[6]={5,4,3,0,1,2};
extern u128 ly_round(const u128*h,int n,int axis);
static u128 ly_bin(u128*v,u128 q0,u128 qi,u128 ti,int ax){u128 h[2]={ly_mu(*v^q0,ti)^qi,qi},r=ly_round(h,2,ax);*v=q0^ly_mu(r,h[0]^ly_mu(r,qi));return r;}
static u128 ly_core(int d,const u128*tau,const u128*u,u128 t,u128 v,u128*r,u128*b,u128*Sh,u128*op){static u128 AL zp[256],zr[128],e[512],Gd[640],Sq[648],Le[96];static Z NB[48],NF[32],Wt[50],xb[240],P[3][80];const int ni=3+ly_lg,k=ly_k;ly_t0=__rdtsc();
 zp[0]=1;zp[1]=t;zp[2]=ly_sq(t);zp[3]=ly_mu(zp[2],t);{u128 x=ly_sq(zp[2]);for(int n=4;n<256;n*=2,x=ly_sq(x)){Z r0=ly_bk(x),r1=ly_x64v(r0);for(int i=0;i<n;i+=4)*(Z*)(zp+n+i)=mfix(*(Z*)(zp+i),r0,r1,LZ);}}
 u128 m=0x87,c=1,iv[24],pf[25];if(t!=2){u8 s[64];for(int i=0;i<64;i++)s[i]=_mm512_movepi64_mask(*(Z*)(zp+4*i));m=ly_bm(s);u128 q=(u128)_pext_u64(((u64*)s)[0],0xaaaaaaaaaaaaaaaaULL)|(u128)_pext_u64(((u64*)s)[1],0xaaaaaaaaaaaaaaaaULL)<<32|(u128)_pext_u64(((u64*)s)[2],0xaaaaaaaaaaaaaaaaULL)<<64|(u128)_pext_u64(((u64*)s)[3],0xaaaaaaaaaaaaaaaaULL)<<96;q=ly_rev(q);
  q^=(u128)XC((LX)q,(LX)m,17)^(u128)(XC((LX)q,(LX)m,1)^XC((LX)q,(LX)m,16))>>64;ly_mkc(NB,zp,24);c=ly_fr(q,NB);for(int i=0;i<32;i++){Z x=*(Z*)(zp+124-4*i);*(Z*)(zr+4*i)=S4(x,x,0x1b);}for(int i=0;i<128;i+=8){Z x=*(Z*)(zr+i),y=*(Z*)(zr+i+4),*p=xb+i/4;p[0]=PMT(UL(x,y));p[1]=PMT(UH(x,y));}for(int i=0;i<128;i+=8){Z o[2];ly_ap(xb+i/4,ly_NH,2,o);o[0]=PMT(o[0]);o[1]=PMT(o[1]);*(Z*)(zr+i)=UL(o[0],o[1]);*(Z*)(zr+i+4)=UH(o[0],o[1]);}ly_mkr(NF,zr);}else ly_mkc(NB,zp,24);
 int n=0;iv[n++]=c;iv[n++]=t;for(int y=0;y<5;y++){const u128*a=u+5*y;iv[n++]=y>=ly_ny?1:ly_mu(ly_mu(ly_mu(a[0],a[1]),ly_mu(a[2],a[3])),a[4]);}for(int i=0;i<ni;i++)iv[n++]=tau[4+i];
 pf[0]=1;for(int i=0;i<n;i++)pf[i+1]=ly_mu(pf[i],iv[i]);{u128 x=ly_inv(pf[n]);for(int i=n-1;i>=0;i--){u128 y=ly_mu(x,pf[i]);x=ly_mu(x,iv[i]);iv[i]=y;}}
 ly_eq(e,tau+4,ni);Z wc[2]={LZ,LZ};if(d!=ly_cur&&d!=ly_cur-1)abort();Z m0=B64((u64)m),m1=B64((u64)(m>>64));LYL(0)
 for(int g=0;g<ly_G;g++){Z E[2],a=*(Z*)(e+8*g),h=*(Z*)(e+8*g+4),r0=ly_bk(iv[0]);ly_fm(LZ,LZ,_mm512_permutex2var_epi64(a,_mm512_setr_epi64(0,2,4,6,8,10,12,14),h),_mm512_permutex2var_epi64(a,_mm512_setr_epi64(1,3,5,7,9,11,13,15),h),E,r0,ly_x64v(r0));
  for(int l=0;l<25;l++){r0=ly_bk(u[l]);ly_fm(LZ,LZ,E[0],E[1],Wt+2*l,r0,ly_x64v(r0));}
  if(t!=2){for(int l=0;l<50;l++)Wt[l]=PMT(Wt[l]);for(int l=0;l<50;l+=2){Z o[2];ly_ap(Wt+l,NF,2,o);Z x=PMT(o[0]),y=PMT(o[1]),p=CL(y,m1,0),q=CL(y,m1,1);Wt[l]=X3(x,UL(p,q),UH(X(CL(x,m1,0),CL(y,m0,0)),X(CL(x,m1,1),CL(y,m0,1))));Wt[l+1]=X(y,UH(p,q));}}for(int l=0;l<50;l++)wc[l&1]=X(wc[l&1],C1(Wt[l]=_mm512_shuffle_epi32(Wt[l],(_MM_PERM_ENUM)0x4e)));LYL(0)if(d!=ly_cur)ly_back(LYB(d,g,0),ly_rc[d]);LYL(8)
  if(g==ly_G-1)wc[0]=ly_bk(ly_hx(wc[0])),wc[1]=ly_bk(ly_hx(wc[1]));ly_head(LYB(d,g,0),Wt,wc,g==ly_G-1?xb:0);LYL(1)}ly_cur=d;
for(int p=0;p<ly_np;p+=8){Z o[2];ly_ap(xb+p/8*3,NB,3,o);o[0]=PMT(o[0]);o[1]=PMT(o[1]);*(Z*)(Sq+p)=UL(o[0],o[1]);*(Z*)(Sq+p+4)=UH(o[0],o[1]);}
 LYL(2){static u128 AL h[280];for(int i=0;i<ly_nc;i++)h[i]=Sq[ly_c0[i]+1];Z r0=ly_bk(ly_w),r1=ly_x64v(r0);for(int i=0;i<ly_nc;i+=4)*(Z*)(h+i)=mfix(*(Z*)(h+i),r0,r1,LZ);for(int i=0;i<ly_nc;i++){LX*q=(LX*)Sq+ly_c0[i],x=q[0]^(LX)h[i];q[0]=x;q[1]^=x;}}for(int i=0;i<ly_np;i++)((LX*)Gd)[ly_ix[i]]=((LX*)Sq)[i];LYL(2)
 u128 o=1,wt[4][27];wt[0][0]=1;for(int a=0,n=1;a<3;a++,n*=3){u128 y=ly_sq(tau[a])^tau[a];for(int i=0;i<n;i++){u128 x=ly_mu(wt[a][i],tau[a]);wt[a+1][i]=wt[a][i]^x;wt[a+1][i+n]=x;wt[a+1][i+2*n]=ly_mu(wt[a][i],y);}}
 for(int a=3;a>=0;a--){int s=ly_s5[a],np=a==3&&ly_R==2?3:5;u128 q[5],h[4],l[5],x;for(int p=0;p<np;p++){LX L={0},M={0},H={0};for(int i=0;i<ly_n3[a]/5;i++){LX y=(LX)Gd[p*s+i%3+i/3%3*5+i/9*25],z=(LX)wt[a][i];L^=XC(y,z,0);M^=XC(y,z,1)^XC(y,z,16);H^=XC(y,z,17);}q[p]=ly_rd(L,M,H);}
  if(np==3){h[0]=q[0]^q[1]^q[2];h[1]=q[2];x=r[a]=ly_round(h,2,a);l[0]=1^x;l[1]=x;l[2]=x^ly_sq(x);}
  else{h[1]=q[1]^q[4]^ly_mu(ly_w,q[3]^q[4]);h[3]=q[2];h[2]=q[0]^q[1]^q[3]^q[4];h[0]=q[3]^q[4]^h[1]^q[2];x=r[a]=ly_round(h,4,a);u128 x2=ly_sq(x),x3=ly_mu(x,x2),y=ly_mu(ly_w,x^x2);l[0]=1^x3;l[1]=x^x2^x3;l[2]=x^ly_sq(x2);l[3]=x^y^x3;l[4]=x2^y^x3;o=ly_mu(o,x2^x^1);}
  Z r0[5],r1[5];for(int p=0;p<np;p++)r0[p]=ly_bk(l[p]),r1[p]=ly_x64v(r0[p]);for(int i=0;i<s;i+=4){Z L=LZ,M=LZ;for(int p=0;p<np;p++){Z y=LU(Gd+p*s+i);L=X3(L,CL(y,r0[p],0),CL(y,r1[p],1));M=X3(M,CL(y,r0[p],16),CL(y,r1[p],17));}*(Z*)(Gd+i)=X3(L,CL(M,B64(0x87),1),_mm512_bslli_epi128(M,8));}}
 v=Gd[0];*op=o;Le[0]=1;for(int a=0,n=1;a<4;a++,n*=3){u128 y=ly_sq(r[a])^r[a];for(int i=0;i<n;i++){u128 x=ly_mu(Le[i],r[a]);if(3*n<=k)Le[i+2*n]=ly_mu(Le[i],y);Le[i]^=x;Le[i+n]=x;}}
 u128 cc[25],ci[25],kap=0,sc=0;for(int z=0;z<64;z++)sc^=zp[z];for(int i=0;i<16;i++){Z x=*(Z*)(zp+i/2*8),y=*(Z*)(zp+i/2*8+4);ly_ZT[i][1]=ly_x64v(ly_ZT[i][0]=i&1?S4(x,y,0xdd):S4(x,y,0x88));}
 for(int y=0;y<5;y++){const u128*a=u+5*y;u128*q=cc+5*y,*i=ci+5*y,*f=ly_off+5*y,l[5],x=ly_sqrt(iv[2+y]),eta=0;if(y>=ly_ny){for(int j=0;j<5;j++)q[j]=i[j]=1,f[j]=0;continue;}for(int j=0;j<5;j++)i[(j+1)%5]=ly_mu(x,ly_mu(a[(j+1)%5],a[(j+3)%5]));for(int j=0;j<5;j++)q[(j+1)%5]=ly_mu(a[j],i[(j+2)%5]);
  for(int j=0;j<5;j++)eta^=l[j]=ly_mu(ly_mu(a[j]^a[(j+3)%5],o),i[j]);f[4]=0;f[1]=l[0];f[2]=l[3];f[3]=l[2]^f[1];f[0]=l[1]^f[2];kap^=ly_mu(f[0]^f[2],f[1])^ly_mu(f[2],f[3]);ly_ET[y][0]=B64((u64)eta);ly_ET[y][1]=B64((u64)(eta>>64));}
 kap=ly_mu(kap,sc);ly_mats(cc,Le);LYL(3)Z*K=ly_KS;if(ly_G==1)(ly_R==3?ly_f3:ly_f2)(ly_B,K);LYL(4)
 Z r0,r1;for(int i=ni-1;i>=0;i--){int h=1<<i;u128 q[2]={kap,0};for(int j=0;j<h;j++)e[j]^=e[j+h];for(int j=0;j<h;j++){Z R[4]={LZ,LZ,LZ,LZ};if(i>2&&i==ni-1&&!(j&7)){LYL(5)for(int g=j/8;g<ly_G;g+=h/8)(ly_R==3?ly_f3:ly_f2)(LYB(d,g,0),K+3200*g);LYL(4)}for(int z=0;z<8;z++){Z*p=K+400*j+50*z,*s=p+400*h;if(i<ni-1)ly_kf(p,p+800*h,p,r0,r1,50),ly_kf(s,s+800*h,s,r0,r1,50);ly_msg(p,s,ly_ZT+2*z,R);}ly_wa(R,e[j],q);}
  r0=ly_bk(r[4+i]=ly_bin(&v,q[0],q[1],iv[7+i],4+i));r1=ly_x64v(r0);}ly_kf(K,K+400,K,r0,r1,400);LYL(5)
 for(int a=0;a<25;a++){int w=LPI(a),s=ly_RO[a];Z c0=ly_bk(ci[w]),c1=ly_x64v(c0),f0=B64((u64)ly_off[w]),f1=B64((u64)(ly_off[w]>>64)),*A=xb+32*(a&1),ix=_mm512_add_epi64(B64(s%4*2),_mm512_setr_epi64(0,1,2,3,4,5,6,7));
  for(int z=0;z<8;z++){Z y[2],*p=K+50*z+2*w;ly_fm(LZ,LZ,X(p[0],f0),X(p[1],f1),y,c0,c1);A[2*z]=A[16+2*z]=_mm512_permutex2var_epi64(y[0],_mm512_setr_epi64(0,8,1,9,2,10,3,11),y[1]);A[2*z+1]=A[17+2*z]=_mm512_permutex2var_epi64(y[0],_mm512_setr_epi64(4,12,5,13,6,14,7,15),y[1]);}
  A+=s/4;UN for(int z=0;z<16;z++){Z x=_mm512_permutex2var_epi64(A[z],ix,A[z+1]),*p=P[2]+a%5*16+z;SU(Sh+64*a+4*z,x);*p=a<5?x:X(x,*p);}}
 UN for(int j=0;j<8;j++)if(j!=6){const int a=(1<<j)%5,s=(1<<j)/4;Z*p=P[j?(j-j/7)&1:2],*q=P[~(j-j/7)&1];for(int x=0;x<5;x++){Z*y=p+(x+a)%5*16,*h=p+(x+5-a)%5*16;UN for(int z=0;z<16;z++)q[16*x+z]=X3(p[16*x+z],h[z],j>1?y[(z-s)&15]:j?_mm512_alignr_epi64(y[z],y[(z-1)&15],4):_mm512_alignr_epi64(y[z],y[(z-1)&15],6));}}
 for(int i=0;i<80;i++){Z x=X(P[1][i],P[2][i]);UN for(int y=0;y<5;y++)SU(Sh+4*i+320*y,X(x,LU(Sh+4*i+320*y)));}LYL(6)
 u128 ti[6],pm=1;ti[0]=iv[1];for(int i=1;i<6;i++)ti[i]=ly_sq(ti[i-1]);
 for(int s=0;s<6;s++){int i=ly_zo[s],h=s<3?4>>s:1;Z R[4]={LZ,LZ,LZ,LZ};u128 q[2]={kap,0};pm^=ly_mu(pm,zp[1<<i]);
  if(s>2){for(int j=0;j<50;j++)K[50+j]=s==3?_mm512_shuffle_epi32(K[j],(_MM_PERM_ENUM)0x4e):s==4?S4(K[j],K[j],0xb1):S4(K[j],K[j],0x4e);for(int j=0;j<2;j++)ly_ZU[0][j]=_mm512_maskz_mov_epi64(s==3?255:s==4?0x33:3,ly_ZT[0][j]);}
  for(int z=0;z<h;z++)ly_msg(K+50*z,K+50*(z+h),s>2?ly_ZU:ly_ZT+2*z,R);ly_wa(R,pm,q);r0=ly_bk(r[4+ni+i]=ly_bin(&v,q[0],q[1],ti[i]^1,4+ni+i));ly_kf(K,K+50*h,K,r0,ly_x64v(r0),50*h);}
 for(int w=0;w<25;w++)b[w]=ly_mu(ci[w],ly_off[w]^*(u64*)(K+2*w)^(u128)*(u64*)(K+2*w+1)<<64);LYL(7)return v;}
