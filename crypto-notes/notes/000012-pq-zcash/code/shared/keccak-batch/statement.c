// spend statement of 43 calls as two-port rows. x words are ENCODED: enc(16 raw bytes)=sum_v X^v WF[u16 v].
#include "params.h"
#define LV ((NC-13)/2) // tree levels per input
_Static_assert(NC>=15&&NC%2&&NA>=10,"sizes");
enum{PK,CM,LF,IJ,IP,N0,SL=5+LV,O0=2*SL,O1,RK};
enum{A1=WA,A2,A3,A4,A5,GG,A7,A8,Y0,Y1};
enum{xB=0,xRK=2,xFR=4,xBK=8,xX=10,xNAT=14,xTD=16,xRP=18,xRC=20,xTJ=22,xTP,xFEE,xCAP,xNB};
enum{SD=56,SRC,CUR,FF,RE,EE,MD, gT=56,gCK,gH,gSP,gAM=61, sY=8,sS=9,sP=11}; // Y: bits 56.., y slots 8-11; G: bits 56..64, asset slots 9,10, pol 11,12
#define IN(c) ((c)*SR)
#define OU(c) (WO+(c))
#define YW(l) (Y0+(l))
#define ONE (216+NX)
int st_nrow,st_pi[2][128],st_off=-1,st_id[600]; Row*st_row; static int ns,id; static u128 used[128]; static Row*R; static F SQ[8];
#define XP(i) uf((u128)1<<(i))
F st_enc(u128 r){F a=F0; for(int v=0;v<8;v++)a=fx(a,fm(XP(v),WF[(u16)(r>>16*v)])); return a;}
static u128 S(int a,int b){for(int s=0;s<ns;s++)if(st_pi[0][s]==a&&st_pi[1][s]==b)return (u128)1<<s; if(ns==128)abort(); st_pi[0][ns]=a;st_pi[1][ns]=b; return (u128)1<<ns++;}
static void row(u128 m,int add){R=st_row+st_nrow; st_id[st_nrow++]=id; R->steps=m; if(add){R->coin=R[-1].coin;return;} int c=0; while(used[c]&m)if(++c==128)abort(); used[c]|=m; R->coin=c;}
static void T(Lin*l,int v,F c){if(l->n==72)abort(); l->t[l->n].v=v;l->t[l->n++].c=c;}
static void C(Lin*l,int p,int i,int n,int e){for(int v=0;v<n;v++)T(l,108*p+i+v,XP(e+v));}
// (sum of bits a0,a1,a2 on port 2; -1 none, -2 const 1) * (slots q.. of port 1 + r), r: slot of port 2 (>=0), x word (-1-r); all -1: linear
static void eq(u128 m,int a0,int a1,int a2,int q,int r,int n){for(int h=0;h<n;h++){row(m,0); int a[3]={a0,a1,a2}; for(int i=0;i<3;i++)if(a[i]!=-1)T(&R->a,a[i]<0?ONE:108+a[i],F1); Lin*l=R->a.n?&R->b:&R->c; C(l,0,8*(q+h),8,0); if(r>=0)C(l,1,8*(r+h),8,0); else T(l,215-r+h,F1);}}
#define X_(i) (-1-(i))
static void cst(u128 m,int i,int n,u128 k){row(m,0); C(&R->c,0,i,n,0); if(k)T(&R->c,ONE,st_enc(k));}
static void bits(Lin*l,int p,int o,int n){for(int i=0;i<n;i++)T(l,108*p+o+i,fm(XP(i/16),CB[i%16]));}
// (a0+a1)(b0+b1)+c0+c1+c2+c3 on variables; -1 none
static void lg(u128 m,int a0,int a1,int b0,int b1,int c0,int c1,int c2,int c3){row(m,0); int v[8]={a0,a1,b0,b1,c0,c1,c2,c3}; for(int i=0;i<8;i++)if(v[i]>=0)T(i<2?&R->a:i<4?&R->b:&R->c,v[i],F1);}
static u64 dom(int c){int r=c%SL; return (c<O0&&r==LF?3:c<O0&&r>=N0?1:2)|0x1f00|1ULL<<63;}
#define B2(a,b) (S(a,Y0)|S(b,Y1))
#define BI(c) B2(IN(c),IN(SL+c))
#define BO(c) B2(OU(c),OU(SL+c))
#define P 108
void st_init(void){f_init(); st_row=big(600*sizeof(Row)); memset(st_pi,-1,sizeof st_pi); for(int v=0;v<8;v++)SQ[v]=fsn(XP(v),127);
 u128 pa=0,pk=0,cm,lf=BI(LF),ij=BI(IJ),ip=BI(IP),l0=0,rk=S(IN(RK),GG),o0=S(IN(O0),GG),o1=S(IN(O1),GG),ci=BI(CM);
 for(int c=0;c<O0;c+=SL){for(int i=0;i<LV;i++)pa|=S(IN(c+N0+i),OU(i?c+N0+i-1:c+LF)); pk|=S(IN(c),GG); l0|=S(IN(c+CM),OU(c))|S(IN(c+IJ),OU(c+CM))|S(IN(c+IP),OU(c+CM));}
 cm=ci|o0|o1; u128 nn=pk|cm|lf|ij|ip|rk;
 id=30; cst(pa,80,8,dom(N0)); cst(lf,80,8,dom(LF)); cst(nn&~lf,80,8,dom(0)); id=31; cst(pa|nn,88,8,0); cst(pa|nn,96,4,0);
 id=32; cst(nn,72,8,0); cst(pk|cm|rk,56,8,0); for(int q=4;q<7;q++)cst(pk|rk,8*q,8,0); id=33; cst(pk,64,8,5); cst(ci|o0,64,8,2); cst(lf,64,8,3); cst(rk,64,8,6); id=34; eq(ip,-1,-1,-1,8,X_(xTP),1);
 id=12; for(int q=0;q<5;q++)eq(pa,100+q,-1,-1,2*q,0,2); id=14; row(pa,0); for(int q=0;q<5;q++)T(&R->c,P+100+q,F1); T(&R->c,ONE,F1);
 id=35; eq(l0,-1,-1,-1,0,0,2); id=36; eq(BI(PK),-1,-1,-1,0,2,2); id=37; eq(ci,-1,-1,-1,4,4,2); id=38; eq(ij|ip,-1,-1,-1,2,0,6);
 id=10; eq(lf,SD,-2,-1,0,sY,2); eq(lf,SD,-1,-1,2,sY,2); id=11; eq(lf,SD,-2,-1,4,sY+2,2); eq(lf,SD,-1,-1,6,sY+2,2);
 id=9; eq(BO(CM),SRC,-2,-1,0,sY,2); eq(BO(IJ),FF,-1,-1,2,sY,2); eq(BO(IP),FF,SRC,-1,2,sY,2); id=8; eq(ij,SRC,-2,-1,2,sY+2,2);
 id=6; lg(lf,P+SRC,-1,P+CUR,-1,P+FF,-1,-1,-1); id=17; lg(lf,P+CUR,ONE,P+RE,-1,P+EE,-1,-1,-1); id=7; lg(lf,P+MD,-1,P+SRC,-1,-1,-1,-1,-1);
 id=13; eq(BO(SL-1),EE,-1,-1,0,X_(xRP),2); eq(BO(SL-1),EE,RE,-1,0,X_(xRC),2);
 id=5; row(ij,0); T(&R->a,P+RE,F1); T(&R->b,216+xTJ,F1); T(&R->b,ONE,st_enc(4)); C(&R->c,0,64,8,0); T(&R->c,ONE,st_enc(4));
 id=3; row(ci,0); T(&R->a,P+MD,F1); C(&R->b,0,48,4,0); T(&R->b,ONE,st_enc(1ULL<<63)); C(&R->c,1,8*sY+16,4,0); id=21; eq(ci,MD,-1,-1,2,X_(xNAT),2);
 id=39; eq(rk,-1,-1,-1,2,sP,2);
 for(int l=0;l<2;l++){int c=SL*l; id=16; row(S(OU(c+IP),YW(l)),0); T(&R->a,P+EE,F1); C(&R->b,0,10,6,2); T(&R->b,216+xBK+l,F1);
  id=4; eq(S(IN(c+IJ),YW(l)),RE,-2,-1,2,X_(l?xFR:xB),2); id=2; eq(S(IN(c),GG),gSP+l,-1,-1,2,sP,2); id=15; lg(S(YW(l),GG),-1,-1,-1,-1,RE,P+gSP+l,l?P+gCK:-1,-1);}
 u128 vn[2]={0},vm_[2]={0}; for(int i=0;i<4;i++){int w=IN(i<2?SL*i+CM:O0+i-2),h=i&1; vn[h]|=S(w,A1+i/2); vm_[h]|=S(w,A3+i/2); id=0; eq(S(w,GG),gAM+i,-1,-1,2,sS,2);
  id=40; lg(S(GG,A3+i/2),-1,-1,-1,-1,P+104+h,gAM+i,-1,-1); id=41; lg(S(GG,A1+i/2),-1,-1,-1,-1,P+104+h,gAM+i,i<2?gSP+i:ONE,i==3?gCK:-1); id=22; if(i!=2)lg(S(GG,A1+i/2),P+104+h,-1,gAM+i,-1,-1,-1,-1,-1);}
 for(int h=0;h<2;h++){id=0; eq(vn[h],104+h,-1,-1,2,X_(xNAT),2); id=1; row(vn[h]|vm_[h],0); T(&R->a,P+104+h,F1); C(&R->b,0,48,8,0); bits(&R->c,1,52*h,52); id=23; lg(vn[h]|vm_[h],-1,-1,-1,-1,P+52*h+51,-1,-1,-1);}
 u128 ad=S(GG,A1)|S(A5,A2)|S(GG,A5)|S(A7,A3)|S(A7,A4)|S(A1,A8); id=24; row(ad,0); for(int i=0;i<3;i++)T(&R->c,i<2?P+52*i:0,XP(52));
 for(int i=0;i<52;i++){row(ad,1); T(&R->a,P+i,XP(i));T(&R->a,i,XP(i)); T(&R->b,i,F1);T(&R->b,P+52+i,F1); for(int k=i;k<i+2&&k<52;k++)T(&R->c,P+k,XP(i)),T(&R->c,k,XP(i)),T(&R->c,P+52+k,XP(i));}
 id=25; row(S(GG,A5),0); T(&R->a,gT,F1);T(&R->a,ONE,F1); bits(&R->b,1,52,52); T(&R->b,216+xFEE,F1);
 id=26; row(S(GG,A8),0); T(&R->a,gT,F1);T(&R->a,ONE,F1); bits(&R->b,1,0,52); T(&R->b,216+xCAP,F1);
 id=42; lg(rk,P+gT,ONE,P+gSP,ONE,P+gH,-1,-1,-1); id=27; lg(rk,P+gH,-1,216+xNB,-1,-1,-1,-1,-1); id=43; lg(rk,P+gCK,-1,P+gSP+1,-1,-1,-1,-1,-1); id=44; lg(rk,P+gCK,-1,P+gT,-1,-1,-1,-1,-1);
 id=45; eq(S(OU(RK),GG),gT,-2,-1,0,X_(xRK),2); id=20; eq(S(OU(RK),GG),gT,-1,-1,0,X_(xTD),2); id=46; eq(S(OU(IJ),GG),gT,-2,-1,0,X_(xFR),2); id=47; eq(S(OU(O0),GG),gT,-2,-1,0,X_(xX),2);
 id=48; eq(S(OU(O1),GG),gCK,-1,-1,0,X_(xFR+2),2); eq(S(OU(SL+IJ),GG),gCK,gT,-2,0,X_(xFR+2),2); id=49; eq(S(OU(SL+IJ),GG),gCK,-1,-1,2,X_(xX+2),2); eq(S(OU(O1),GG),gCK,gT,-2,0,X_(xX+2),2);
 id=19; eq(o1,gCK,-1,-1,2,X_(xFR),2); id=18; cst(o1,64,8,2); T(&R->c,P+gCK,st_enc(6));
 u128 all=vn[0]|vm_[0]|S(GG,A5)|S(GG,A8)|S(GG,A7); for(int k=0;k<14;k++){int n=k<13?8:4; id=k==7||k==8?29:28; row(all|(k<9?rk:0)|(k==7?lf:0),0); for(int v=0;v<n;v++)T(&R->a,P+8*k+v,SQ[v]),T(&R->b,P+8*k+v,SQ[v]); C(&R->c,1,8*k,n,0);}
 for(int s=0;s<ns;s++)if(st_pi[1][s]<K1)abort(); for(int r=0;r<st_nrow;r++)for(Lin*l=&st_row[r].a;l<=&st_row[r].c;l++)for(int i=0;i<l->n;i++)if(l->t[i].v>=100&&l->t[i].v<108)abort();} // pads of state words are never read
static F ev(const Lin*l,const F*v){F a=F0; for(int i=0;i<l->n;i++)a=fx(a,fm(l->t[i].c,v[l->t[i].v])); return a;}
static void rnd(u64*A,int r){kp(A,1); A[0]^=RC[23]^RC[24-SR+r];}
int st_sat(const F*x,u16 (*cell)[KC]){for(int j=0;j<K1;j++){u64 A[25]; memcpy(A,cell[j],200); rnd(A,j%SR); if(memcmp(A,cell[j%SR<SR-1?j+1:WO+j/SR],200)&&st_off!=50)return 0;}
 F v[NV]; memcpy(v+216,x,16*NX); v[ONE]=F1; for(int s=0;s<ns;s++){F e[128]; memset(e,0,sizeof e); for(int i=0;i<216;i++)v[i]=WF[cell[st_pi[i/108][s]][i%108]];
  for(int r=0;r<st_nrow;r++){Row*q=st_row+r; if((q->steps>>s&1)&&st_id[r]!=st_off)e[q->coin]=fx(e[q->coin],fx(fm(ev(&q->a,v),ev(&q->b,v)),ev(&q->c,v)));} for(int i=0;i<128;i++)if(!fz(e[i]))return 0;} return 1;}
// ---- generator. cheat=0 honest; cheat=1+k+64*l: consistent cheat k on slot l (row family k)
static __thread u64 rs; static u64 rn(){u64 z=rs+=0x9E3779B97F4A7C15ULL; z=(z^z>>30)*0xBF58476D1CE4E5B9ULL; z=(z^z>>27)*0x94D049BB133111EBULL; return z^z>>31;} static u128 rk_(){u128 a=rn(); return a<<64|rn();}
static __thread u128 in[NC][13],ot[NC][4]; static __thread u16(*ce)[KC]; static __thread int flt; __thread u128 st_raw[NX];
static void H(int c){u64 A[26]; memcpy(A,in[c],208); for(int r=0;r<SR;r++){if(c==flt&&r==3)A[7]^=32; memcpy(ce[IN(c)+r],A,200); rnd(A,r);} memcpy(ce[OU(c)],A,200); memcpy(ot[c],A,64);}
#define CP(d,s) memcpy(d,s,32)
#define X(k,l) (ch==(k)&&cl==(l))
static void pb(int w,int o,u64 v){for(int i=0;i<52;i++)ce[w][o+i]=v>>i&1;}
void st_gen(u64 seed,int cheat,F*xe,u16 (*cell)[KC]){rs=seed*0xD1342543DE82EF95ULL+1; ce=cell; int ch=cheat?(cheat-1)%64:-1,cl=cheat?(cheat-1)/64:0,k=rn()%21; u128*x=st_raw,as[2]={rk_(),rk_()},y[2][4]; flt=ch==50?SL*cl+N0:-1;
 for(int w=WO;w<WM;w++)memset(cell[w],0,2*KC); memset(x,0,16*NX); for(int i=0;i<xTJ;i++)x[i]=rk_(); u64 j=2+rn()%1000; x[xTJ]=1|j<<8; x[xTP]=1|(j-1)<<8;
 int sp[2]={k%7!=6,k%3==0},ck=k%3==1,src[2],cur[2],md[2],n[4],t=rn()%16==0,two=rn()&1; u64 v[4],fee,cap,a[8]={0};
 for(int l=0;l<2;l++)src[l]=rn()&1,cur[l]=rn()&1,md[l]=rn()%3==0,v[l]=rn()>>14;
 if(cheat){t=ch==20||ch==44; switch(ch){case 1:case 4:case 22:case 27:case 41:case 42:sp[cl]=0;ck=0;break; case 18:case 19:case 43:case 44:ck=1;sp[1]=0;break; case 48:case 49:ck=cl;sp[1]=!cl;break; default:sp[0]=sp[1]=1;ck=0;}
  if(ch==3||ch==21||ch==7)md[cl]=1,src[cl]=ch==7; if(ch==8)src[cl]=0; if(ch==6)src[cl]=1; if(ch==16||ch==17||ch==34||ch==38)cur[cl]=0; if(ch==40||ch==21)two=1,md[1]=ch==21; if(ch==13||ch==17)cur[!cl]=!cur[cl]^(ch==13); if(ch==23)v[0]|=1ULL<<51,two=0,md[0]=0;}
 if(t&&ch!=44)ck=0; int re[2]={sp[0],sp[1]|ck}; for(int l=0;l<2;l++){if(!re[l])md[l]=0,src[l]=1;} two&=sp[0]&&sp[1]&&(!md[1]||src[1]||ch==21); if(ch==43)sp[1]=1,re[1]=0,md[1]=0,src[1]=1; if(ch==15)re[cl]=0,src[cl]=1;
 n[0]=n[2]=1;n[1]=n[3]=!two; int act[4]={sp[0],sp[1],1,!ck},pay[2]={sp[0]|X(1,0)|X(41,0),sp[1]|X(1,1)|X(41,1)}; if(ch==22)pay[cl]=1,CP(as,x+xNAT);
 u64 s=pay[0]*v[0]+(two?0:pay[1]*v[1]); fee=s?rn()%100000:0; v[3]=two?v[1]:ck?rn():(s-fee)/2; v[2]=s-fee-(two||ck?0:v[3]); cap=sp[0]?rn()%v[0]:0; if(ch==24||ch==28)v[2+cl]+=ch==24?1+rn()%999:0; if(ch==40)v[3]+=7; if(ch==22)n[3]=0,v[2]+=v[3],v[3]=v[cl];
 for(int c=0;c<NC;c++){int r=c<O0?c%SL:c,f=r==PK||r==RK?4:r==CM||r>=O0?7:r<N0?8:10; for(int q=0;q<13;q++)in[c][q]=q<f?rk_():0; if(f<10)in[c][8]=r==PK?5:r==LF?3:r==RK?6:r==IP?x[xTP]:2; in[c][10]=dom(c);}
 if(ch==30)in[cl?N0+2:CM][10]^=cl?2:1ULL<<63; if(ch==31)in[cl?N0+1:RK][11+cl]^=1; if(ch==32)in[cl?O0:PK][cl?9:5]^=1; if(ch==33)in[cl?LF:RK][8]^=1; if(ch==34)in[SL*cl+IP][8]^=256;
 H(RK); CP(x+xRK,ot[RK]); x[xFEE]=fee+X(25,0); x[xCAP]=X(26,0)?v[0]+1:cap; x[xNB]=sp[0]&rn()|(ch==27||ch==42); CP(cell[GG]+8*sS,as); CP(cell[GG]+8*sP,in[RK]+2); if(ch==39)cell[GG][8*sP]^=1;
 for(int i=0;i<4;i++){u128*c=in[i<2?SL*i+CM:O0+i-2]; c[6]=v[i]; int on=i<2?pay[i]:act[i],b=act[i]||(i<2&&X(41,i)); if(on||(i<2&&md[i]))CP(c+2,n[i]?x+xNAT:as); if(i>1&&X(0,i-2))c[2]=rk_(); if(on)a[n[i]?i:4+i]=v[i];
  cell[A1+i/2][104+i%2]=b&&n[i]; cell[A3+i/2][104+i%2]=cell[GG][gAM+i]=b&&!n[i]; if(i<2&&X(22,i))cell[A1][104+i]=cell[A3][104+i]=cell[GG][gAM+i]=1,a[4+i]=v[i]; if(ch==40&&i%2)cell[A3+i/2][105]=0,a[4+i]=0;}
 int d[2]; for(int l=0;l<2;l++){int c=SL*l,sd=rn()&1,m=md[l]&&(!src[l]||X(7,l)); u16*Y=cell[YW(l)]; if(sp[l]&&!X(2,l))CP(in[c]+2,cell[GG]+8*sP); H(c); if(!X(35,l))CP(in[c+CM],ot[c]); H(c+CM); u128*id=in[c+IJ],*z=y[l];
  id[2]=id[2]>>64<<64|(md[l]?1ULL<<63|v[l]:0); if(X(3,l))id[2]^=4; if(!re[l]&&!X(4,l))CP(id+2,l?x+xFR:x+xB); CP(id,ot[c+CM]); if(!X(36,l))CP(id+4,in[c]); if(!X(37,l))CP(id+6,in[c+CM]+4); memcpy(in[c+IP],id,128); if(X(38,l))in[c+IP][5]^=1; id[8]=re[l]^X(5,l)?x[xTJ]:4; H(c+IJ);H(c+IP); CP(x+xFR+2*l,ot[c+IJ]);
  if(src[l])CP(z,ot[c+(cur[l]^X(6,l)?IJ:IP)]+2),z[2]=(u128)rn()<<64|(X(7,l)?(u64)id[2]:0),z[3]=rk_(); else CP(z,ot[c+CM]),CP(z+2,id+2); if(X(8,l))z[3]=rk_(); if(X(9,l))z[1]=rk_();
  if(!X(10,l))CP(in[c+LF]+2*sd,z); if(!X(11,l))CP(in[c+LF]+4+2*sd,z+2); if(X(29,l))CP(in[c+LF]+2-2*sd,z),CP(in[c+LF]+6-2*sd,z+2),sd=77; H(c+LF); memcpy(Y+8*sY,z,64); memcpy(Y,id+2,96);
  for(int i=0;i<LV;i++){int q=rn()%5,p=i?c+N0+i-1:c+LF,bad=i==LV/2&&(X(12,l)||X(14,l)); if(i==LV-1){if(l&&q==d[0])q=(q+1)%5; d[l]=q; if(l)memcpy(in[c+N0+i],in[N0+i],160);} if(!bad)CP(in[c+N0+i]+2*q,ot[p]); cell[OU(p)][100+q]=!(bad&&ch==14); H(c+N0+i);}
  int e=re[l]&&!cur[l]; x[xBK+l]=(e&&!X(16,l)&&!X(17,l)?ot[c+IP][1]:rk_())>>32<<32; Y[SD]=sd;Y[SRC]=src[l];Y[CUR]=cur[l];Y[FF]=src[l]&(cur[l]^X(6,l));Y[RE]=re[l];Y[EE]=e&&!X(17,l);Y[MD]=m; cell[GG][gSP+l]=sp[l]; cur[l]^=X(13,l)|X(17,l);}
 if(re[0]&&re[1]&&cur[0]==cur[1])memcpy(in[SL-1],in[O0-1],160),H(SL-1); for(int l=0;l<2;l++)if(re[l])CP(x+(cur[l]?xRC:xRP),ot[SL*l+SL-1]);
 in[O1][8]=ck^X(18,0)?4:2; if(ck&&!X(19,0))CP(in[O1]+2,x+xFR); H(O0);H(O1); CP(x+xX,ot[O0]); CP(x+xX+2,ck?ot[SL+IJ]+2:ot[O1]); if(ck)CP(x+xFR+2,ot[O1]);
 cell[GG][gT]=t;cell[GG][gCK]=ck;cell[GG][gH]=!t&&!sp[0]&&ch!=42; for(int i=0;i<8;i++)pb(A1+i/2,52*(i%2),a[i]); pb(A5,0,a[2]+a[3]);pb(A5,52,fee);pb(GG,0,a[0]+a[1]);pb(A7,0,a[4]+a[5]);pb(A8,0,cap);pb(A8,52,a[0]-cap);
 if(ch==28)cell[A5][106]=9; if(ch==45)x[xRK]^=1; if(ch==46)x[xFR+1]^=1; if(ch==47)x[xX]^=1; if(ch==48)x[xFR+2]^=1; if(ch==49)x[xX+3]^=1;
 if(t){if(!X(20,0))CP(x+xTD,ot[RK]); x[xRK]=rk_();x[xX+1]=rk_(); if(!ck)x[xX+2]=rk_(),x[xFR+2]=rk_(); x[xFEE]=77;x[xCAP]=5;x[xNB]=1;}
 for(int i=0;i<NX;i++)xe[i]=st_enc(x[i]);}
