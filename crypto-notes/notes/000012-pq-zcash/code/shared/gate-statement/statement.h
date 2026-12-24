// Witness generation and the wiring constraints of the benchmark statement.
#include "kernels.h"
#define SK(j) ((K*)&S0[j])
IN K OUT(int j,int h){return ((K*)&S1[j])[2+h]^SK(j)[2+h];}
IN K tag(int t){return K{0,(long long)((u64)t<<56)};} // top byte of a block: 1 key, 2 note, 3 nullifier, 4 = 1^5 rk
IN K tb(int p,int c){return get(Tb(p,c/8),c%8);} IN u64&tx(int p,int c){return ((u64*)TT[c/16][p].y)[c%16];}
alignas(64) static K aux[8],val[424],wa[1320],AG[384],BG[384],cA[384],cB[384],cL[448],wl[384];static int fA=-1,fB,off=-1;static K xo;
static void gen(const Wit&w,Pub&x){u64 era=x.misc[1];const K*T=w.ak;
 for(int l=0;l<2;l++){K*s=SK(l);s[0]=w.nk[2*l];s[1]=w.nk[2*l+1];s[2]=T[0];s[3]=T[1];s=SK(6+l);s[0]=w.pko[2*l];s[1]=w.pko[2*l+1];aux[l]=K{(long long)w.v[2*l],(long long)w.v[2*l+1]};memcpy(S0+9+11*l,w.blk[l],704);}
 for(int i=0;i<4;i++){K*s=SK(i<2?2+i:4+i);s[2]=w.r0[i];s[3]=K{(long long)w.v[i],(long long)(w.r1[i]>>24<<16|2ULL<<56)};}
 K*s=SK(8);s[0]=w.rho[0];s[1]=w.rho[1];s[2]=T[0];s[3]=T[1]^tag(5);call<3>(6,1);call<2>(0,1);
 for(int l=0;l<2;l++)SK(2+l)[0]=OUT(l,0),SK(2+l)[1]=OUT(l,1);call<2>(2,1);
 for(int l=0;l<2;l++){u64 p=w.pos[l],b=p&1,c=w.col[l],t=w.tau[l];s=SK(4+l);s[0]=w.nk[2*l];s[1]=w.nk[2*l+1];s[2]=OUT(2+l,0);s[3]=K{(long long)(p|get(CV[c/8],c%8)[0]|(u64)w.row[l]<<29|t<<40),(long long)(era|3ULL<<56)};
  s=SK(9+11*l);s[2*b]=OUT(2+l,0)^tb(94+b,c);s[2*b+1]=OUT(2+l,1)^get(TL[b][c/8],c%8);aux[3][l]=p|t<<24|(c>127?1ULL<<(c-96):0);aux[4][l]=t<<w.row[l];aux[5+l]=c<128?XP[c]:zero;}
 call<2>(4,1);call<2>(9,11);
 for(int i=0;i<10;i++){for(int l=0;l<2;l++){int j=10+11*l+i,q=(w.pos[l]>>(1+2*i)&3)%3;SK(j)[q]=OUT(j-1,1)^tb(64+3*i+q,w.col[l]);u64 e=OUT(j-1,0)[0]^tx(64+3*i+q,w.col[l]);memcpy((u8*)(SK(j)+3)+5*q,&e,5);}call<2>(10+i,11);}
 aux[2]=K{(long long)(((w.v[0]+w.v[1])^w.v[0]^w.v[1])>>1),(long long)(((w.v[2]+w.v[3])^w.v[2]^w.v[3])>>1)};if(fA>=0)aux[fA]^=XP[fB]^xo;
 for(int i=0;i<4;i++)x.nf[i]=OUT(4+i/2,i%2),x.cm[i]=OUT(6+i/2,i%2);x.rk[0]=OUT(8,0);x.rk[1]=OUT(8,1);
 memcpy(val,S0,2048);memcpy(val+128,S1,2048);for(int j=9;j<31;j++){for(int t=0;t<3;t++)val[256+32*t+j]=pi_(t,SK(j)[3]);val[384+j]=pi_(0,OUT(j,0));}val[416]=one;}
#define BI(t,c) (128*(t)+(c))
#define VB(i,c) (64*(i)+(c))
#define SC(j,q) (896+4*(j)+(q))
#define OC(j,q) (1024+4*(j)+(q))
#define SP(t,j) (1152+32*(t)+(j))
#define SQ_(j) (1280+(j))
#define ONE 1312
static K8 gb[7][16],AL[3][20],AV[7],bY[8];alignas(64) static K als[160],Tc[2][96];static K gam,aY[16],mk0,mk1;
// onepass: 1 evaluates the table weights at EQ directly, 2 through share(), one pass over the table per batch
static int onepass;static K8 TP[3][2][12],EQ[16];static K tv[3][2],tk[2],gout;
static void share(){alignas(64) K e[128],t[96];for(int o=0;o<16;o++)st8(e+8*o,EQ[o]);for(int c=0;c<3;c++)for(int z=0;z<2;z++){for(int p=0;p<96;p++){A3 s=A0;for(int o=c?16:0;o<(c?20:16);o++){K8 x=z?(p<94?K8{TT[o/2][p].y[o%2],Z{}}:TL[p-94][o]):Tb(p,o);mac(s,x,EQ[c?8*(c-1)+o-12:o]);}t[p]=fin(s);}for(int o=0;o<12;o++)TP[c][z][o]=ld8(t+8*o);}}
template<bool F>static void glue(const Pub&x){
 auto V=[&](int t){return t<896?K{(long long)((u64)aux[t>>7][t>>6&1]>>(t&63)&1),0}:val[t-896];};
 auto a=[&](int n,int t){if(F)AG[n]^=V(t);else wa[t]^=cA[n];};auto b=[&](int n,int t){if(F)BG[n]^=V(t);else wa[t]^=cB[n];};
 auto bm=[&](int n,int t,K c){if(F)BG[n]^=mul(V(t),c);else wa[t]^=mul(cB[n],c);};
 auto L=[&](int n,int t){if(!F)wa[t]^=cL[n];};auto Lm=[&](int n,int t,K c){if(!F)wa[t]^=mul(cL[n],c);};auto Lo=[&](int n,int j,int h){L(n,OC(j,2+h));L(n,SC(j,2+h));};
 auto dot=[&](const K*al,u64 m){K r=zero;for(;m;m&=m-1)r^=al[__builtin_ctzll(m)];return r;};
 auto vec=[&](K8*g,int n,const K8*al,K c){for(int i=0;i<n;i++)g[i]=g[i]^mul8(al[i],bc(c));};auto gv=[&](int l,int o)->K8&{return o<16?gb[5+l][o]:gb[3][8*l+o-12];};
 u64 fee=x.misc[0];int e=384;
 for(int l=0;l<2;l++){int s=BI(3,64*l),j=9+11*l,n=32*l+30;u64 vm[3]={(u64)aux[5+l][0],(u64)aux[5+l][1],(u64)aux[3][l]>>32};
  if(F){memset(Tc,0,sizeof Tc);for(int h=0;h<3;h++)for(u64 m=vm[h];m;m&=m-1){int c=64*h+__builtin_ctzll(m);for(int p=0;p<96;p++)Tc[0][p]^=tb(p,c),Tc[1][p]^=p<94?K{(long long)tx(p,c),0}:get(TL[p-94][c/8],c%8);}
   for(int o=0;o<12;o++)st8(BG+((o<8?256+64*l:32*l-64)+8*o),ld8(Tc[0]+8*o)^mul8(ld8(Tc[1]+8*o),bc(gam)));}
  a(n,s);a(n,ONE);b(n,SC(j,0));bm(n,SC(j,1),gam);a(n+1,s);b(n+1,SC(j,2));bm(n+1,SC(j,3),gam);Lo(n,2+l,0);Lm(n,OC(2+l,3),gam);Lm(n,SC(2+l,3),gam);
  if(!F){vec(gb[3]+8*l,3,XP8,cL[e]);vec(gb[4]+8*l,8,CU,cL[e]);}K ce=cL[e];L(e,SC(4+l,3));Lm(e,s+24,XP[40]);Lm(e,ONE,K{0,x.misc[1]}^tag(3));for(int i=21;i<24;i++)Lm(e,s+i,XP[i]);e++;
  for(int i=0;i<10;i++){int s0=s+1+2*i;n=32*l+3*i;j++;a(n,s0);a(n,s0+1);a(n,ONE);a(n+1,s0);a(n+2,s0+1);for(int q=0;q<3;q++)b(n+q,SC(j,q)),bm(n+q,SP(q,j),gam);Lo(n,j-1,1);Lm(n,SQ_(j-1),gam);n=115+64*l+i;a(n,s0);b(n,s0+1);}
  n=125+l;a(n,s+24);b(n,OC(j,3));b(n,SC(j,3));bm(n,SQ_(j),gam);
  n=189+l;a(n,s+24);a(n,ONE);if(F)BG[n]=dot(als,aux[0][l]&~(~0ULL<<51));else vec(gb[0]+8*l,7,AV,cB[n]);
  for(int z=0;z<2;z++){n=244+2*z+l;if(F){AG[n]=z?dot(als,vm[0])^dot(als+64,vm[1])^dot(als+128,vm[2]):dot(als,aux[4][l]);BG[n]=mul(AG[n],AG[n]);}
   else for(int i=0;i<(z?20:8);i++){K8&g=z?gv(l,i):gb[4][8*l+i];W8 t=wm(AL[0][i],bc(cA[n]))^wm(AL[1][i],bc(cB[n]))^wm(AL[2][i],bc(cL[n]));if(z)t=t^wm(CV[i],bc(ce));g=g^red(t)^bc(cL[e]);}L(e,z?ONE:s+24);e++;}
  for(int p=0;p<64;p++)a(256+64*l+p,BI(4,64*l+p));
  for(int i=0;i<51;i++){n=64+64*l+i;int c=BI(2,64*l+i);a(n,VB(2*l,i));b(n,VB(2*l+1,i));L(n,c);if(i)a(n,c-1),b(n,c-1),L(n,c-1);}
  if(!F)for(int h=0;h<2;h++){Lo(e,l,h);L(e++,SC(2+l,h));Lo(e,6+l,h);Lm(e++,ONE,x.cm[2*l+h]);Lo(e,4+l,h);Lm(e++,ONE,x.nf[2*l+h]);L(e,SC(l,h));L(e++,SC(4+l,h));int c=2+4*l+h;L(e,SP(0,c));Lm(e,SP(1,c),XP[40]);vec(gb[l]+8*h,7,XV,cL[e++]);L(e,SP(3,c));Lm(e++,ONE,XP[1]);}
  if(!F){Lo(e,8,l);Lm(e++,ONE,x.rk[l]);Lo(e,2+l,0);L(e++,SC(4+l,2));L(e,SC(0,2+l));L(e++,SC(1,2+l));L(e,SC(0,2+l));if(l)Lm(e,ONE,tag(5));L(e++,SC(8,2+l));}}
 auto s_=[&](auto f,int n,int z,int i){if(i<51)f(n,VB(2*z,i)),f(n,VB(2*z+1,i));if(i)f(n,BI(2,64*z+i-1));};
 if(F)for(int i=0;i<52;i++){int n=192+i;s_(a,n,0,i);if(fee>>i&1)a(n,ONE);s_(b,n,0,i);s_(b,n,1,i);}
 else{for(int i=0;i<52;i++){int n=192+i;K t=cL[n]^cL[i?n-1:e],u=t^cB[n],w=u^cA[n];s_([&](int,int q){wa[q]^=w;},n,0,i);s_([&](int,int q){wa[q]^=u;},n,1,i);if(fee>>i&1)wa[ONE]^=t^cA[n];}e++;L(e,SP(3,0));L(e++,ONE);
  alignas(64) K w[2][96];for(int o=0;o<12;o++){K8 t=o<8?bY[o]:mul8(bY[o-4],ld8(wl+8*(o-8)));st8(w[0]+8*o,t);st8(w[1]+8*o,mul8(t,bc(gam)));}K8 c0=bc(mul(aY[14],wl[256])),c1=bc(mul(aY[15],wl[320]));
  if(onepass==2){for(int c=0;c<3;c++)for(int h=0;h<2;h++){A3 s=A0;for(int o=8*h;o<8+4*h;o++)mac(s,ld8(w[0]+8*o),TP[c][0][o]),mac(s,ld8(w[1]+8*o),TP[c][1][o]);tv[c][h]=fin(s);}tk[0]=get(c0,0);tk[1]=get(c1,0);}else for(int o=0;o<20;o+=2){K8 r[2][2];for(int h=0;h<2;h++){W8 s[2]={};for(int p=64*h;p<64+32*h;p++){Z l=BQ(w[0][p][0]),g=BQ(w[0][p][1]),m=l^g,l2=BQ(w[1][p][0]),m2=l2^BQ(w[1][p][1]);for(int k=0;k<2;k++){K8 t=TT[o/2][p].t[k];Z y=TT[o/2][p].y[k],u=t.l^t.h;W8&z=s[k];
     z.le=X3(z.le,CL(t.l,l,0),CL(y,l2,0));z.lo=X3(z.lo,CL(t.l,l,1),CL(y,l2,1));z.me=X3(z.me,CL(u,m,0),CL(y,m2,0));z.mo=X3(z.mo,CL(u,m,1),CL(y,m2,1));z.he^=CL(t.h,g,0);z.ho^=CL(t.h,g,1);}}
    for(int k=0;k<2;k++){if(h)s[k]=s[k]^wm(TL[0][o+k],bc(w[1][94]))^wm(TL[1][o+k],bc(w[1][95]));r[h][k]=red(s[k]);}}
   for(int k=0;k<2;k++)gv(0,o+k)=gv(0,o+k)^red(wm(r[0][k],c0)^wm(r[1][k],bc(mk0))),gv(1,o+k)=gv(1,o+k)^red(wm(r[0][k],c1)^wm(r[1][k],bc(mk1)));}}}
