#define M3(p,q,r,l,h,L,H) {Z m_=X(l,h),M_=X(L,H);p=X3(p,CL(l,L,0),CL(l,L,17));q=X3(q,CL(m_,M_,0),CL(m_,M_,17));r=X3(r,CL(h,H,0),CL(h,H,17));}
INL void k2(const Z*a,int sa,const Z*b,int sb,Z*o,const int f){Z p=ZR,q=p,r=p,s=p,u=p,v=p,w=p,x=p,y=p;
#define LD(a,i,s) (f?X(a[i],a[2*s+i]):a[i])
 for(int g=0;g<kg;g+=2){Z l=LD(a,g,sa),h=LD(a,g+1,sa),L=LD(b,g,sb),H=LD(b,g+1,sb),c=LD(a,sa+g,sa),d=LD(a,sa+g+1,sa),e=LD(b,sb+g,sb),F=LD(b,sb+g+1,sb);M3(p,q,r,l,h,L,H)M3(s,u,v,c,d,e,F)l=X(l,c);h=X(h,d);L=X(L,e);H=X(H,F);M3(w,x,y,l,h,L,H)}
 o[0]=red(p,X3(p,q,r),r);o[2]=red(s,X3(s,u,v),v);o[1]=X3(red(w,X3(w,x,y),y),o[0],o[2]);}
static void xr(Z*restrict c,const Z*a,int s,int h,int k){for(int i=0;i<k;i++,a+=s,c+=kg)for(int g=0;g<kg;g+=2)c[g]=X(a[g],a[h*s+g]),c[g+1]=X(a[g+1],a[h*s+g+1]);if(k<h)memcpy(c,a,64*kg);}
static void kar(const Z*a,int sa,const Z*b,int sb,int n,Z*o,Z*t){Z p=ZR,q=p,r=p;if(n==1){for(int g=0;g<kg;g+=2)M3(p,q,r,a[g],a[g+1],b[g],b[g+1])*o=red(p,X3(p,q,r),r);return;}
 if(n==2)return k2(a,sa,b,sb,o,0);if(n==4){k2(a,sa,b,sb,o,0);k2(a+2*sa,sa,b+2*sb,sb,o+4,0);k2(a,sa,b,sb,t,1);p=X(o[2],o[4]);o[3]=X3(t[1],o[1],o[5]);o[2]=X3(p,t[0],o[0]);o[4]=X3(p,t[2],o[6]);return;}
 int h=(n+1)/2,k=n-h;Z*m=t,*c=t+2*h,*d=c+h*kg;kar(a,sa,b,sb,h,o,t);kar(a+h*sa,sa,b+h*sb,sb,k,o+2*h,t);o[2*h-1]=p;
 xr(c,a,sa,h,k);xr(d,b,sb,h,k);
 kar(c,kg,d,kg,h,m,d+h*kg);for(int i=0;i<2*h-1;i++)m[i]=X3(m[i],o[i],i<2*k-1?o[2*h+i]:p);for(int i=0;i<2*h-1;i++)o[h+i]=X(o[h+i],m[i]);}
static u8 qm[2][9][96];static uint16_t qi[128];static int nsib;
static int pick(const uint16_t*r){int p=16,n=0,mk=nh>512?1023:511;memset(qm[0][0],0,96);memset(qm[1][0],0,8);for(;n<ts&&p<256;p++){int i=r[p]&63;qi[n]=i;u8*m=qm[1][0]+i/8,f=1<<i%8;n+=!(*m&f);*m|=f;}
 for(;n<ts+th&&p<256;p++){int i=r[p]&mk,q=i<512?i%64:i/8,l=i<512?i/64:i%8;if(i>=nh)continue;qi[n]=64+i;n+=!(qm[0][0][q]>>l&1);qm[0][0][q]|=1<<l;}if(n<ts+th)return 1;
 nsib=0;for(int k=0;k<2;k++){int w=k?8:ng,e=k?ts:th,l=0;for(;l<nl[k];l++){int a=ar[k][l],c=0;w/=a;for(int q=0;q<w;q++){int u=0;for(int j=0;j<a;j++)u|=qm[k][l][q*a+j];qm[k][l+1][q]=u;c+=__builtin_popcount(u);}nsib+=a*c-e;e=c;}nsib+=8*w-e;}return nsib>TO;}
static __attribute__((noinline)) int grind(const u32*k,u32 c){Z m[16]={0},v0=_mm512_set1_epi32(k[0]),v1=_mm512_set1_epi32(k[1]),v2=_mm512_set1_epi32(k[2]),v3=_mm512_set1_epi32(k[3]),v4=_mm512_set1_epi32(k[4]),v5=_mm512_set1_epi32(k[5]),v6=_mm512_set1_epi32(k[6]),v7=_mm512_set1_epi32(k[7]),v8=_mm512_set1_epi32(IV[0]),v9=_mm512_set1_epi32(IV[1]),va=_mm512_set1_epi32(IV[2]),vb=_mm512_set1_epi32(IV[3]),vc=ZR,vd=vc,ve=_mm512_set1_epi32(4),vf=_mm512_set1_epi32(10);
 m[0]=AD(_mm512_set1_epi32(c*16),_mm512_setr_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15));
 RD(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15) RD(2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8) RD(3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1) RD(10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6)
 RD(12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4) RD(9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7) RD(11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13)
 return _mm512_testn_epi32_mask(X(v0,v8),_mm512_set1_epi32((1<<gb)-1));}
static u128 kinv(u128 b){u128 v=1;for(int i=0;i<127;i++){b=kf(b,b);v=kf(v,b);}return v;}
static Z B2[16][33];static void fo(Z*a,int s,int n,Z(*q)[2],Z*o){for(int g=0;g<n;g+=2){W6 c={0};Z t[2];MC2(c,a+s+g,q[0],a+2*s+g,q[1])Z l=a[3*s+g],h=a[3*s+g+1],m=X(l,h);MAC(c,l,h,m,q[2])fin(c,t);l=X(a[g],UL(t[0],t[1]));o[g+1]=X(a[g+1],UH(t[0],t[1]));o[g]=l;}}
// test hook: lc_toy=1,2 cheats in the radix-4 or radix-8 row step with coins in 1..32; negative values keep full coins
int lc_toy,lc_coin;static void rowcheat(u128*h,int n,int c,u128 e){if(n==6&&lc_toy!=1&&lc_toy!=-1)return;u128 p[16]={1};for(int i=1;i<=n;i++)for(int j=i;j>=0;j--)p[j]=(j?p[j-1]:0)^kf(p[j],i);e=kf(e,kinv(p[c]));for(int i=0;i<n;i++)h[i]^=kf(e,p[i+(i>=c)]);}
int lc_open(u8*st,const void*cd){static Z tp[4200],o[128],q[56][2];Z d=B128(cd);for(int i=0;i<R-3;i++)for(int g=0;g<kg;g+=2){Z a=ldr(wt,i,g,d),b=ldr(wt,i,g+1,d);B[R-3-i][g]=UL(a,b);B[R-3-i][g+1]=UH(a,b);}
 u128 AL h[128],r,r1,pw[56];int n=0;U8 o[8+i]=ZR;for(int p=0;p<R2;p++){kar(W[p]+mu/4,49*R2,B[R2-1-p],33*R2,4,o,tp);U8 o[8+i]=X(o[8+i],o[i]);}for(int i=0;i<7;i++)if(i!=3)h[n++]=hx(o[8+i]);rowcheat(h,6,3,1);fs_long(st,h,6,27,&r1,1);if(lc_toy==1)r1=(r1&31)+1;
  r=kf(r1,r1);ST(q[0],r1)ST(q[1],r)ST(q[2],kf(r,r1))for(int p=0;p<R2;p++)fo(W[p],49*R2,Dg,q,W[p]),fo(B[p],33*R2,kg,q,B2[p]);
 kar(W[0]+mu/4,49,B2[0],33,R2,o,tp);for(int i=0;i<2*R2-1;i++)if(i!=R2-1)h[n++]=hx(o[i]);if(lc_toy==2||lc_toy==-2)rowcheat(h+6,14,7,kf(r1,kf(r1,r1)));memcpy(buf+oH,h,oY-oH);fs_long(st,h+6,n-6,28,&r,1);if(lc_toy==2)r=(r&31)+1;lc_coin=lc_toy==1?r1:r;
#define R R2
#define B B2
 pw[0]=1;pw[1]=r;for(int i=2;i<R;i++)pw[i]=kf(pw[i/2],pw[i-i/2]);pw[R]=0;for(int i=1;i<=R;i++)ST(q[i],pw[i])
 for(int g=0;g<Dg;g+=2){W6 s={0};for(int b=1;b<R;b+=2)MC2(s,W[b]+g,q[b],W[b+1]+g,q[b+1])fin(s,yy+g);yy[g]=X(yy[g],UL(W[0][g],W[0][g+1]));yy[g+1]=X(yy[g+1],UH(W[0][g],W[0][g+1]));}
 if(lc_cheat==1){u128 s=0;for(int i=0;i<R;i++)for(int g=0;g<kg;g++){Z x=g&1?UH(B[i][g-1],B[i][g]):UL(B[i][g],B[i][g+1]);for(int j=0;j<4;j++)s^=kf(kf(pw[i],((u128*)&x)[j]),lc_ev[mu+4*g+j]);}s=kf(kf(pw[R-1],kf(r1,kf(r1,r1))),kinv(s));for(int j=0;j<D;j++)((u128*)yy)[j]^=kf(s,lc_ev[j]);}
#undef R
#undef B
 memcpy(buf+oY,(u128*)yy+mu-E_,oS-oY);hlong(yy,D,29,buf+96);Z m,c[8];u32 k[8],no;memcpy(&m,st,32);memcpy((u8*)&m+32,buf+96,32);
#ifdef ZKT
 memset((u8*)&m+32,0,32);
#endif
 c41(IV,&m,0,0,64,1,c);memcpy(k,c,32);for(u32 i=0,f=1;f;i++)for(int g=grind(k,i);g&&f;g&=g-1){no=16*i+__builtin_ctz(g);m=_mm512_maskz_set1_epi32(1,no);c41(k,&m,0,1,4,10,c);c41(k,&m,4,1,4,10,c+4);f=pick((uint16_t*)c);}
 memcpy(st,c,32);memcpy(buf+128,&no,4);for(int i=0;i<ts;i++)memcpy(buf+oS+32*i,(u8*)pS+32*qi[i],32);Z ix=_mm512_setr_epi64(0,8,16,24,32,40,48,56);
 for(int i=0;i<th;i++){int p=qi[ts+i];u8*w=buf+oC+cB*i;if(p<576){u64*s=(u64*)C[p%64]+p/64-1;for(int z=0;z<NW;z+=8)_mm512_storeu_si512(w+8*z,_mm512_i64gather_epi64(ix,s+8*z,8));}
  else{_mm512_storeu_si512(w,_mm512_i64gather_epi64(ix,(u64*)(pL+2*sl*(p/8-8))+p%8,8));memcpy(w+16*sl,S[p/64-8][p%64],64*NZ);}if(hb)memmove(w+cB-hb/2,w+cB-hb+8,8);}
 u64*e=(u64*)(buf+oN);for(int k=0;k<2;k++)for(int l=0,w=k?8:ng;l<=nl[k];w/=l<nl[k]?ar[k][l]:1,l++)for(int q=0;q<w;q++)for(int u=(l<nl[k]?qm[k][l+1][q/ar[k][l]]:255)&~qm[k][l][q];u;u&=u-1){u64*s=(u64*)(dg[k][l]+4*q)+__builtin_ctz(u);e[0]=s[0];e[1]=s[8];e[2]=s[16];e[3]=s[24];e+=4;}
 memset(e,0,buf+tot-(u8*)e);return !r|!r1;}
static double lc(int n,int r){return r<0||r>n?-1e9:(lgamma(n+1)-lgamma(r+1)-lgamma(n-r+1))/log(2);}
double lc_law(int x){return lc(64-x,ts)-lc(64,ts)+lc(fmin(nh,D-65+x),th)-lc(nh,th);}
void lc_mkev(int x){uint16_t p[192];for(int j=0;j<D-1;j++)p[j]=j<64-x?j:j+x;static uint16_t M[192][192]; // codeword vanishing on p, top coefficient 1
 for(int i=0;i<D-1;i++)for(int j=0;j<D;j++)M[i][j]=Xj(j,p[i]);for(int c=0;c<D-1;c++){int q=c;while(!M[q][c])q++;for(int j=0;j<D;j++){uint16_t s=M[q][j];M[q][j]=M[c][j];M[c][j]=s;}uint16_t v=EX[65535-LG[M[c][c]]];for(int j=0;j<D;j++)M[c][j]=f16(M[c][j],v);for(int r=0;r<D-1;r++)if(r!=c&&(v=M[r][c]))for(int j=0;j<D;j++)M[r][j]^=f16(M[c][j],v);}for(int j=0;j<D;j++)lc_ev[j]=j<D-1?emb(M[j][D-1]):1;}
void lcv_init(int);int lc_init(int n){par(n);fields2();kg=kd/4;Dg=D/4;NZ=(R+hs+3)/4;int c=(R+hs-1)%4;mz_[0]=(1ULL<<16*c)-1|(hb?((1ULL<<hb/2)-1)*257:65535ULL)<<16*c;
 for(int l=0;l<8;l++){((u64*)TR_)[l]=TW[l+1][0];((u64*)TR_)[8+l]=TW[(l+1)/2][0];for(int s=0;s<6;s++)for(int i=0;i<32>>s;i++)for(int j=0;j<4;j++)((u64*)(TV[(32>>s)+i]+j))[l]=TW[(64*(l+1)>>s)+2*i][j];}
 nbk=(NW+19)/20;l20=NW%20?0:PADW(64);if(!l20)for(int i=0;i<64;i++)C[i][NW]=B64(PADW(64));for(int i=0;i<64;i++)((u8*)&PA)[i]=i%8*16+i/8,((u8*)&PB_)[i]=i%8*16+i/8+8,((u8*)&PC)[i]=i%16*8+i/16,((u8*)&PD)[i]=i%16*8+i/16+4;for(int i=0;i<256;i++)((u64*)CM[0])[i]=FM[i%16][i/16],((u64*)CM[1])[i]=BM[i%16][i/16];
 if(getenv("LV")){double x=8*hB-lc(64+nh,D+1),y=-1e9;int H[999]={0},cu=0;for(int i=0;i<=64-ts;i++)y=fmax(y,lc_law(i));
  for(int i=0;i<4000;i++){b3x(rho,512,IV,0,&i,4);pick(rho);H[nsib]++;}printf("n%d kd%d mu%d ts%d th%d h%d g%d R%d cells/col %d first and last step bits %.1f/%.1f TO%d path octiles:",64+nh,kd,mu,ts,th,hB,gb,R,NW/2,x,gb-y,TO);for(int i=0,k=1;i<999;i++)for(cu+=H[i];k<8&&cu>=500*k;k++)printf("%d ",i);}
 lcv_init(n);return tot;}
void lc_par(u8*p){parw(p);}void*lc_cells(){return (u128*)cel+8;}void*lc_w(){return (u128*)wt+8;}u8*lc_buf(){return buf;}void*lc_rnd(int*n){*n=(u128*)pS-(u128*)pM;return pM;}
int lc_off(int i){return i==0?oH:i==1?oS:kd;}
