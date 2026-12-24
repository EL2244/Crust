// statement, tables, side sumchecks
#ifndef MI
#define MI 5444
#endif
#define INV ly_inv
static int GB=1,NB,NT,R4,GG,J,C,KI,NI,NA,kd,tq,NC,ND,Rp,NP,PD,CL_,ord[32],rad[32],no_,perm[MI],ip[MI],par[MI],chd[MI];
static const u64 RCc[24]={1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
static const int ROt[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define PIw(w) ((w)/5+5*((2*((w)%5)+3*((w)/5))%5))
#define TAG 0x800000000000001fULL
static u64 AL in[MI][26],out[MI][25],rc[24][8];static K AL pub[2][MI],col[MI*20],IC[13][MI],OC[13][MI],sA[5][MI],sB[5][MI],Ds[5][MI],w0[MI],w1[MI],ya[MI+128],yp[8][MI+128],av[MI],lv[8][MI];
static K *ctau,ia[32][3];static int nS,sN,sV;
static u64 tm_[16],tq_;
#define LP(i) {u64 t_=__rdtsc();tm_[i]+=t_-tq_;tq_=t_;}
static void aw(K*a,K t,int x){a[0]=t^1;a[1]=t;a[2]=rad[x]>2?M(t,t)^t:0;}
// tensor table over ord[x0..x1); segment axis (6) replaced by sg if given
static int tab_(K*w,const K*t,K c,const K*sg,int x0,int x1){int n=1;w[0]=c;for(int x=x1-1;x>=x0;x--){int a=ord[x];K q[3];aw(q,t[a],a);if(sg&&C>1&&a==6){axp(w+n,0,w,sg[1],n);axp(w,0,w,sg[0],n);}else{axp(w+n,0,w,q[1],n);if(rad[a]>2)axp(w+2*n,0,w,q[2],n);int i=0;for(;i+4<=n;i+=4)STU(w+i,X(LDU(w+i),LDU(w+n+i)));for(;i<n;i++)w[i]^=w[n+i];}n*=rad[a];}return n;}
static void sinit(const K*t,int ns,int v){K q[64];int n=0;for(int a=0;a<NA;a++)q[n++]=t[a]^1,q[n++]=t[a];binv(q,n);for(int a=0;a<NA;a++)ia[a][0]=q[2*a],ia[a][1]=q[2*a+1],ia[a][2]=M(q[2*a],q[2*a+1]);nS=ns;sN=NI;sV=v;}
static const u8 LL[3][3]={{5,6,10},{6,4,12},{10,12,20}};
u128 ly_round(const u128*h0,int n,int a){K h[4],r;if(no_<NA+6)ord[no_++]=a;int q=n/2+1,m=sN/q,sd=nS&&a<NA;
 if(isP){memcpy(h,h0,16*n);if(sd){K P[3][3]={0};AC c[3][3];memset(c,0,sizeof c);for(int k=0;k<nS;k++){const K*A=sA[k],*B=sB[k];int i=0;
   if(q==3)for(;i+4<=m;i+=4){Z x[3],y[3],xs[3],ys[3];_Pragma("unroll")for(int s=0;s<3;s++)y[s]=LDU(B+s*m+i),ys[s]=sw(y[s]);_Pragma("unroll")for(int s=0;s<3;s++){Z x=LDU(A+s*m+i),xs=sw(x);_Pragma("unroll")for(int u=0;u<3;u++)c[s][u].l=X(c[s][u].l,CL(x,y[u],0)),c[s][u].h=X(c[s][u].h,CL(x,y[u],17)),c[s][u].m=X(c[s][u].m,CL(xs,ys[u],0));}}
   else for(;i+4<=m;i+=4)for(int s=0;s<2;s++)for(int u=0;u<2;u++)mac(&c[s][u],LDU(A+s*m+i),LDU(B+u*m+i));
   for(;i<m;i++)for(int s=0;s<q;s++)for(int u=0;u<q;u++)P[s][u]^=M(A[s*m+i],B[u*m+i]);}if(m>3)for(int s=0;s<q;s++)for(int u=0;u<q;u++)P[s][u]^=hx(acr(&c[s][u]));
  for(int s=0;s<q;s++)for(int u=0;u<q;u++){K y=M(P[s][u],ia[a][s]);for(int e=1;e<=n;e++)if(LL[s][u]>>e&1)h[e-1]^=y;}}}
 if(rounds+1==ad&&isP){adk=n;apol(n);K t=ctau[a],d=M(M(er0,since(0)),INV(apo[0]^(n>2?M(t,apo[1]^apo[2]^apo[3])^M(t,t):M(t,apo[1]^1))));for(int i=0;i<n;i++)h[i]^=M(d,apo[i+1]);}
 K*s=snd(h,n,&r),t=ctau[a],r2=M(r,r);wt(r^t,s[0]);wt(r2^t,s[1]);if(n>2)wt(M(r2,r)^t,s[2]),wt(M(r2,r2)^M(t,t),s[3]);
 if(sd){K l[3]={r^1,r,r2^r},g[3];for(int s=0;s<q;s++)g[s]=M(l[s],ia[a][s]);for(int k=0;k<nS;k++){if(isP||sV)lin(sA[k],sA[k],m,g,q,m);if(isP)lin(sB[k],sB[k],m,l,q,m);}sN=m;}
 return r;}
static void kround(u64*s,u64 c){u64 p[5],b[25];for(int x=0;x<5;x++)p[x]=s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20];for(int w=0;w<25;w++){u64 y=s[w]^p[(w+4)%5]^(p[(w+1)%5]<<1|p[(w+1)%5]>>63);b[PIw(w)]=ROt[w]?y<<ROt[w]|y>>(64-ROt[w]):y;}for(int w=0;w<25;w++)s[w]=b[w]^(~b[w/5*5+(w+1)%5]&b[w/5*5+(w+2)%5]);s[0]^=c;}
static u64 rs_=88172645463325252ULL;static u64 rn(void){rs_^=rs_<<13;rs_^=rs_>>7;rs_^=rs_<<17;return rs_*0x2545F4914F6CDD1DULL;}
static int LVE=99;
#define SEG(I) (C>1&&(I)/KI%8>3||(I)%KI>=LVE)
static K olv(const K*t,K o){if(LVE>=KI)return o;K p[4]={1},c=1,s=0;for(int i=0;i<3;i++)p[i+1]=M(p[i],M(t[i],t[i])^t[i]^1);for(int i=3,y=LVE,d=27;i>=0;i--,y%=d,d/=3){K a[3];aw(a,t[i],i);int g=y/d;s^=M(M(c,p[i]),g>1?1:g?a[0]:0);c=M(c,a[g]);}return s;}
static void layout(void){for(int q=0;q<NI;q++){int y=q,I=0;for(int x=NA-1;x>=0;x--){int a=ord[x],d=y%rad[a];y/=rad[a];I+=d*(a<4?(int[]){1,3,9,27}[a]:KI<<(a-4));}perm[q]=I;ip[I]=q;}
 int pr=-1,c=0;for(int q=0;q<NI;q++)par[q]=chd[q]=NI;for(int I=0;I<NI;I++)if(!SEG(I)){if(c%CL_)par[ip[pr]]=ip[I],chd[ip[I]]=ip[pr];pr=I;c++;}}
// chains of CL_ calls: digest goes to a hidden slot of the next call; the last digest is public. in[][25]=selector bits
static void gen(void){memset(pub,0,sizeof pub);u64 d[4];for(int I=0;I<NI;I++)if(!SEG(I)){u64*s=in[I],t[25];memset(s,0,208);for(int l=0;l<20;l++)s[l]=rn();s[20]=TAG;int q=ip[I];
  if(chd[q]<NI){int e=rn()%5;memcpy(s+4*e,d,32);in[perm[chd[q]]][25]=e?1<<(e-1):0;}memcpy(t,s,200);for(int g=0;g<C;g++){if(g)memcpy(in[I+4*KI],t,200),in[I+4*KI][25]=0;for(int r=0;r<J;r++)kround(t,rc[r][4*g]);}memcpy(d,t,32);if(par[q]==NI)pub[0][q]=d[0]|(K)d[1]<<64,pub[1][q]=d[2]|(K)d[3]<<64;}}
static K EJ[8][8],DJ[8][8],GJ[8];
static void frs(void){SX=SQ(2,127);for(int a=0;a<8;a++){int c=1;for(;c<256;c++){int ok=1;for(int b=0;b<8;b++){K y=M(emb(c),EMB[b]),t=0;for(int i=0;i<8;i++)t^=y,y=M(y,y);if(t!=(a==b))ok=0;}if(ok)break;}for(int j=0;j<8;j++)EJ[j][a]=SQ(EMB[a],j),DJ[j][a]=SQ(emb(c),j);GJ[a]=SQ(EMB[8],a);}}
static void frt(K(*o)[128],K(*S)[64],int du){static K AL g[16][128],A[128];int R=8*ND;for(int c=0;c<16;c++)for(int p=0;p<ND;p++)for(int a=0;a<8;a++)g[c][8*p+a]=S[2*p+c/8][8*a+c%8];
 for(int j=0;j<8;j++){lin(A,g[du?0:8],128,du?DJ[j]:EJ[j],8,R);lin(o[j],g[du?8:0],128,du?DJ[j]:EJ[j],8,R);axp(o[j],o[j],A,GJ[j]^du,R);for(int i=0;i<R;i+=4)STU(o[j+8]+i,X(LDU(o[j]+i),LDU(A+i)));}}
static K unt(const K*c){K a=0;for(int j=15;j>0;j--)a=RT_(a^c[j]);return a^c[0];}
static K appc(const K*T,K a){K r=0;for(int i=0;i<128;i++)r^=T[i]&-(a>>i&1);return r;}
static void addc(K(*U)[64],int p,K c,int nl){static K AL xp_[128];if(!xp_[0])for(int i=0;i<128;i++)xp_[i]=(K)1<<i;axp(U[2*p],U[2*p],xp_,c,64*nl);}
static K geo(u64 x,const K*tp){K y=0;for(;x;x&=x-1)y^=tp[__builtin_ctzll(x)];return y;}
static void padw(int q,K*l){static K sf[1025];sf[ne]=1;for(int e=ne-1;e>=0;e--)sf[e]=M(sf[e+1],es[e]);memset(l,0,16*kd);int a=q*(kd-1),b=a+kd-1;if(b>np)b=np;for(int i=a;i<b;i++)l[ps[i]]=M(pw[i],sf[pe[i]]);}
