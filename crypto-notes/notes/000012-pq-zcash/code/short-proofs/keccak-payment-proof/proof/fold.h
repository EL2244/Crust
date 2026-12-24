// kernels: fold, L^T, L^-1, Laurent rounds
static K8 FD_[480],U[200],KT[400],*const TA=TT[0][0],*const TV=TA+384,*const GM=TA,*const ZM=(K8*)FX;static Z MI[3];
static void init2(){for(int k=0;k<3;k++)for(int i=0;i<64;i++)((u8*)(MI+k))[i]=i%8<6?8*(i%8)+i/8:64+8*(2*k+i%8-6)+i/8;}
static void fold(const K8*q){static Z m[21][2],tt[21];Z I=BQ(0x0102040810204080ULL),J=BQ(0x8040201008040201ULL);
 for(int g=0;g<3;g++)for(int o=0;o<7;o++){const K8*p=q+9*g;K8 e=p[o<6?o:8];if(o<6){Z ix=Q8(0,1,2,3,4,5,8+2*(o%3),9+2*(o%3));e={P2Q(e.l,ix,p[6+o/3].l),P2Q(e.h,ix,p[6+o/3].h)};}m[7*g+o][0]=GA(I,PB(TB,e.l));m[7*g+o][1]=GA(I,PB(TB,e.h));}
 for(int l=0;l<60;l++){for(int g=0;g<3;g++){_Pragma("unroll")for(int o=0;o<6;o++)tt[7*g+o]=GA(J,_mm512_permutex2var_epi8(FX[g][o][l],MI[o%3],FX[g][6+o/3][l]));tt[7*g+6]=GA(J,PB(TB,FX[g][8][l]));}
  Z c[8][2];const u64*t=(const u64*)tt;_Pragma("unroll")for(int i=0;i<8;i++){Z x=BQ(t[160+i]);c[i][0]=GA(x,m[20][0]);c[i][1]=GA(x,m[20][1]);}
  _Pragma("unroll 1")for(int o=0;o<20;o+=2,t+=16){Z m0=m[o][0],m1=m[o][1],m2=m[o+1][0],m3=m[o+1][1];_Pragma("unroll")for(int i=0;i<8;i++){Z x=BQ(t[i]),y=BQ(t[8+i]);c[i][0]=X3(c[i][0],GA(x,m0),GA(y,m2));c[i][1]=X3(c[i][1],GA(x,m1),GA(y,m3));}}
  _Pragma("unroll")for(int i=0;i<8;i++)FD_[8*l+i]={PB(TB,c[i][0]),PB(TB,c[i][1])};}}
static void foldd(const K*e){static Z m[11][2],tt[11];Z I=BQ(0x0102040810204080ULL),J=BQ(0x8040201008040201ULL); // e[84]: weight of (g,c), folds s=0 + s=1
 for(int o=0;o<11;o++){K8 t=mz(63,ld8(e+6*o));if(o<8)put(t,6,e[66+2*o]),put(t,7,e[67+2*o]);m[o][0]=GA(I,PB(TB,t.l));m[o][1]=GA(I,PB(TB,t.h));}
 for(int l=0;l<60;l++){Z d[14];_Pragma("unroll")for(int o=0;o<14;o++){Z x=FX[2*o/9][2*o%9][l],y=o<13?FX[(2*o+1)/9][(2*o+1)%9][l]:Z{};d[o]=P2Q(x,Q8(0,2,4,8,10,12,6,6),y)^P2Q(x,Q8(1,3,5,9,11,13,6,6),y);}
  _Pragma("unroll")for(int o=0;o<11;o++)tt[o]=GA(J,o<8?_mm512_permutex2var_epi8(d[o],MI[o%3],d[11+o/3]):PB(TB,d[o]));
  Z c[8][2];const u64*t=(const u64*)tt;_Pragma("unroll")for(int i=0;i<8;i++){Z x=BQ(t[80+i]);c[i][0]=GA(x,m[10][0]);c[i][1]=GA(x,m[10][1]);}
  _Pragma("unroll 1")for(int o=0;o<10;o+=2,t+=16){Z m0=m[o][0],m1=m[o][1],m2=m[o+1][0],m3=m[o+1][1];_Pragma("unroll")for(int i=0;i<8;i++){Z x=BQ(t[i]),y=BQ(t[8+i]);c[i][0]=X3(c[i][0],GA(x,m0),GA(y,m2));c[i][1]=X3(c[i][1],GA(x,m1),GA(y,m3));}}
  _Pragma("unroll")for(int i=0;i<8;i++)FD_[8*l+i]={PB(TB,c[i][0]),PB(TB,c[i][1])};}}
#define AR(a,b,k) K8{_mm512_alignr_epi64((a).l,(b).l,k),_mm512_alignr_epi64((a).h,(b).h,k)}
IN K8 x3(K8 a,K8 b,K8 c){return {X3(a.l,b.l,c.l),X3(a.h,b.h,c.h)};}
template<int k>IN void th1(K8(*D)[8],K8(*E)[8]){for(int x=0;x<5;x++){K8*p=D[(x+k)%5],*q=D[(x+35-k)%5];for(int z=0;z<8;z++)E[x][z]=x3(D[x][z],q[z],k<8?AR(p[z],p[(z+7)&7],(8-k)&7):p[(z-k/8)&7]);}}
template<int iv>static void lt(const K8*S,K8*O){static K8 D[5][8],E[5][8];
 for(int x=0;x<5;x++){K8 s[8]={};for(int y=0;y<5;y++){int ro=RHO[x+5*y];const K8*w=S+PI(x,y)*8;Z ix=_mm512_add_epi64(Q8(0,1,2,3,4,5,6,7),BQ(ro&7));ro>>=3;K8 c=w[ro];
   _Pragma("unroll")for(int z=0;z<8;z++){K8 n=w[(ro+z+1)&7],t={P2Q(c.l,ix,n.l),P2Q(c.h,ix,n.h)};c=n;O[(x+5*y)*8+z]=t;s[z]=s[z]^t;}}for(int z=0;z<8;z++)D[x][z]=s[z];}
 if(iv){th1<1>(D,E);th1<2>(E,D);th1<4>(D,E);th1<8>(E,D);th1<16>(D,E);th1<32>(E,D);for(int x=0;x<5;x++)for(int z=0;z<8;z++)E[x][z]=x3(D[x][z],D[(x+2)%5][z],D[(x+3)%5][z]);}
 for(int x=0;x<5;x++)for(int z=0;z<8;z++){K8 s=iv?E[(x+4)%5][z]^AR(E[(x+1)%5][z],E[(x+1)%5][(z+7)&7],7):D[(x+1)%5][z]^AR(D[(x+4)%5][(z+1)&7],D[(x+4)%5][z],1);for(int y=0;y<5;y++){int i=(x+5*y)*8+z;O[i]=O[i]^s;}}}
IN A3 operator^(A3 a,A3 b){return {a.l^b.l,a.m^b.m,a.h^b.h};}
#define CW_ 128
#define LD(i) (z?A0:o[i])
#define M2(c,x,y) c=X3(c,CL(x,y,0),CL(x,y,17));
template<int f,int top>static void lf2(const K8*a,int sa,const K8*b,int sb,int n,A3*&o,int z){A3 c=LD(0),e=LD(1),d=LD(2);
 #define GX(a,s,k) (f==0?a[k]:f==3?x3(a[k],a[k+2*s],a[k+4*s])^a[k+6*s]:a[k]^a[k+2*f*s])
 for(int i=0;i<n;i++,a++,b++){K8 p=GX(a,sa,0),u=GX(b,sb,0);Z s=p.l^p.h,w=u.l^u.h;M2(c.l,p.l,u.l)M2(c.m,s,w)M2(c.h,p.h,u.h)K8 q=GX(a,sa,sa),v=GX(b,sb,sb);Z S=q.l^q.h,W=v.l^v.h;M2(e.l,q.l,v.l)M2(e.m,S,W)M2(e.h,q.h,v.h)if(!top){p=p^q;u=u^v;s^=S;w^=W;M2(d.l,p.l,u.l)M2(d.m,s,w)M2(d.h,p.h,u.h)}}*o++=c;*o++=e;if(!top)*o++=d;}
static void ka2(const K8*a,int sa,const K8*b,int sb,int R,int n,A3*&o,K8*t,int top,int z){
 if(R==1){A3 c=LD(0);for(int i=0;i<n;i++)mac(c,a[i],b[i]);*o++=c;return;}
 if(R==2){top?lf2<0,1>(a,sa,b,sb,n,o,z):lf2<0,0>(a,sa,b,sb,n,o,z);return;}
 if(R==4){top?lf2<1,1>(a,sa,b,sb,n,o,z):lf2<1,0>(a,sa,b,sb,n,o,z);lf2<0,0>(a,sa,b,sb,n,o,z);lf2<0,0>(a+2*sa,sa,b+2*sb,sb,n,o,z);return;}
 if(R==8){top?lf2<3,1>(a,sa,b,sb,n,o,z):lf2<3,0>(a,sa,b,sb,n,o,z);lf2<2,0>(a,sa,b,sb,n,o,z);lf2<2,0>(a+2*sa,sa,b+2*sb,sb,n,o,z);ka2(a,sa,b,sb,4,n,o,t,0,z);ka2(a+4*sa,sa,b+4*sb,sb,4,n,o,t,0,z);return;}
 if(R==3){A3 c=LD(0),e=LD(1),d=LD(2);if(top)for(int i=0;i<n;i++)mac(c,a[2*sa+i],b[2*sb+i]),mac(e,a[sa+i]^a[2*sa+i],b[sb+i]^b[2*sb+i]);else for(int i=0;i<n;i++)mac(c,a[2*sa+i],b[2*sb+i]),mac(d,a[i]^a[2*sa+i],b[i]^b[2*sb+i]),mac(e,a[sa+i]^a[2*sa+i],b[sb+i]^b[2*sb+i]);*o++=c;*o++=e;*o++=d;ka2(a,sa,b,sb,2,n,o,t,0,z);return;}
 int l=(R+1)/2,h=R-l;K8*u=t+l*n;for(int j=0;j<h;j++)for(int i=0;i<n;i++)t[j*n+i]=a[j*sa+i]^a[(j+l)*sa+i],u[j*n+i]=b[j*sb+i]^b[(j+l)*sb+i];if(h<l)for(int i=0;i<n;i++)t[h*n+i]=a[h*sa+i],u[h*n+i]=b[h*sb+i];
 ka2(t,n,u,n,l,n,o,u+l*n,top&&l==h,z);ka2(a,sa,b,sb,l,n,o,t,0,z);ka2(a+l*sa,sa,b+l*sb,sb,h,n,o,t,0,z);}
static void kr2(const K*&e,int R,K*o,int top){if(R==1){*o=*e++;return;}if(R==2){o[0]=e[0];o[2]=e[1];o[1]=e[0]^e[1]^e[2];e+=3-top;return;}
 if(R==3){K c=e[0],f=e[1],d=e[2];e+=3;kr2(e,2,o,0);o[3]=f^c^o[2];o[2]^=d^c^o[0];o[4]=c;return;}
 int l=(R+1)/2,h=R-l;K m[24];kr2(e,l,m,top&&l==h);kr2(e,l,o,0);kr2(e,h,o+2*l,0);o[2*l-1]=K{};for(int j=0;j<2*l-1;j++)m[j]^=j<2*h-1?o[j]^o[2*l+j]:o[j];for(int j=0;j<2*l-1;j++)o[l+j]^=m[j];}
IN Z h4(Z a,Z b,Z c,Z d){Z p=_mm512_shuffle_i64x2(a,b,0x44)^_mm512_shuffle_i64x2(a,b,0xee),q=_mm512_shuffle_i64x2(c,d,0x44)^_mm512_shuffle_i64x2(c,d,0xee);return _mm512_shuffle_i64x2(p,q,0x88)^_mm512_shuffle_i64x2(p,q,0xdd);}
IN void fin4(const A3*c,K*o){Z l=h4(c[0].l,c[1].l,c[2].l,c[3].l),h=h4(c[0].h,c[1].h,c[2].h,c[3].h),m=X3(h4(c[0].m,c[1].m,c[2].m,c[3].m),l,h),P=BQ(0x87);m=X3(m,CL(h,P,1),_mm512_bslli_epi128(h,8));_mm512_storeu_si512(o,X3(l,CL(m,P,1),_mm512_bslli_epi128(m,8)));}
struct B3{Z l,h,m;};IN B3 b3_(K r){Z l=BQ(r[0]),h=BQ(r[1]);return {l,h,l^h};}
IN W8 wb(K8 a,const B3&b){Z s=a.l^a.h;return {CL(a.l,b.l,0),CL(a.l,b.l,1),CL(s,b.m,0),CL(s,b.m,1),CL(a.h,b.h,0),CL(a.h,b.h,1)};}
IN void wb2(W8&c,K8 a,const B3&b,K8 d,const B3&e){W8 x=wb(a,b),y=wb(d,e);c={X3(c.le,x.le,y.le),X3(c.lo,x.lo,y.lo),X3(c.me,x.me,y.me),X3(c.mo,x.mo,y.mo),X3(c.he,x.he,y.he),X3(c.ho,x.ho,y.ho)};}
static void lf(K8*o,const K8*a,int s,int R,int n,const B3*p){for(int i=0;i<n;i++){W8 c=R&1?W8{}:wb(a[(R-1)*s+i],p[R-1]);for(int k=1;k+1<R;k+=2)wb2(c,a[k*s+i],p[k],a[(k+1)*s+i],p[k+1]);o[i]=red(c)^a[i];}}
static void pw(K r,K*p,int n){p[0]=K{1,0};p[1]=r;p[2]=mul(r,r);p[3]=mul(p[2],r);p[4]=mul(p[2],p[2]);for(int i=5;i<9;i++)p[i]=mul(p[4],p[i-4]);K8 x=ld8(p),y=bc(p[8]);for(int i=8;i<n;i+=8)st8(p+i,x=mul8(x,y));}
IN K8 sh(K8 a,Z s){Z w=_mm512_shldv_epi64(Z{},a.h,s);return {X3(X3(_mm512_sllv_epi64(a.l,s),w,SL(w,1)),SL(w,2),SL(w,7)),X3(_mm512_shldv_epi64(a.h,a.l,s),SR(w,62),SR(w,57))};}
IN void phi(K r,K*p){K a=mul(r,r),b=mul(a,r);p[0]=b^K{1,0};p[1]=r^a^b;p[2]=r^mul(a,a);p[3]=r^a;p[4]=a^b;}
IN void cf5(K*t,int s){K a=t[s]^t[3*s],b=t[2*s];t[2*s]=a^t[4*s];t[3*s]=t[0]^t[s]^t[4*s];t[s]=a^b;t[4*s]=b;}
