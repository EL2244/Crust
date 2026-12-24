// modulus_clmul.h: W at the points by carry-less products in F = GF(2)[x]/(x^128+x^7+x^2+x+1), four points a vector: c_(j+1) = x c_j + s_j on powers, change of basis transposed, inner products in pairs. Same values as nwhole0
#ifdef __VPCLMULQDQ__
#define CM _mm512_clmulepi64_epi128
#else
template<int i> AI V cm_(V a,V b){UN for(int l=0;l<4;l++)((K*)&a)[l]=_mm_clmulepi64_si128(((K*)&a)[l],((K*)&b)[l],i); return a;}
#define CM(a,b,i) cm_<i>(a,b)
#endif
#define BK_ _mm512_broadcast_i32x4
struct W4{V l,m,h;}; AI void mac4(W4&w,V a,V b){w.l=vx(w.l,CM(a,b,0)); w.h=vx(w.h,CM(a,b,17)); w.m=vx3(w.m,CM(a,b,1),CM(a,b,16));} AI V red4(W4 w){V p=S1(0x87); w.m=vx(w.m,CM(w.h,p,1)); return vx3(w.l,_mm512_bslli_epi128(w.m,8),CM(vx(w.h,_mm512_bsrli_epi128(w.m,8)),p,0));}
AI V mul4(V a,V b){W4 w={}; mac4(w,a,b); return red4(w);} AI V md4(V a,V b){return vx(_mm512_unpacklo_epi64(a,b),_mm512_unpackhi_epi64(a,b));} static u128 fm_(u128 a,u128 b){V r=mul4(BK_(*(K*)&a),BK_(*(K*)&b)); return *(u128*)&r;}
static u64 PHM[2][16][16]; static void phi(const K*a,K*o,int n){for(int i=0;i<n;i+=64){KV x,y; aos2kv(a+i,&x); tha(&x,&y,PHM[0]); kv2aos(&y,o+i);}}
static u128 sol(u128*a,u128 t){u128 p[128]={},b[128]; for(int i=0;;i++){u128 y=i<128?a[i]:t,u=i<128?(u128)1<<i:0; for(int k=127;k>=0&&y;k--)if(y>>k&1){if(!p[k]){p[k]=y;b[k]=u;break;} y^=p[k];u^=b[k];} if(i>127)return u;}} // u with sum u_i a_i = t
static void nc_init(){u128 w=0,y[4],p[8]={1},a[128],b[128]; for(u128 t=2;!w;t++){u128 c=t,g=1,x=1; for(int i=0;i<128;i++){if(i%8==0)g=fm_(g,c); c=fm_(c,c);} for(int k=0;k<255&&!w;k++){x=fm_(x,g); u128 s=fm_(x,x),q=fm_(s,s); if((fm_(q,q)^q^fm_(s,x)^x)==1)w=x;}} for(int u=1;u<8;u++)p[u]=fm_(p[u-1],w);
 for(int j=0;j<4;j++){for(int i=0;i<128;i++)a[i]=fm_((u128)1<<i,(u128)1<<i^(j?y[j-1]:1^p[5])); y[j]=sol(a,1);} for(int i=0;i<128;i++){a[i]=p[i&7]; for(int j=0;j<4;j++)if(i>>3+j&1)a[i]=fm_(a[i],y[j]);} for(int i=0;i<128;i++)b[i]=sol(a,(u128)1<<i); mats((K*)a,PHM[0]); mats((K*)b,PHM[1]);}
static void nwhole(const int*x,const u8*y){constexpr int U=TQ>60||TQ<33?4:5,QV=(TQ+4*U-1)/(4*U)*U,J=MD+15&-16,N=8*NB+1; static K Y[1024],S[1024],M[1024],A[MP],Wf[4*QV][64*NO]; static V b[J][QV],bm_[J/2][QV]; static W4 ac[N][QV]; alignas(64) K m[64]={},t[64]={}; static int in; if(!in)in=1,nc_init();
 if(y)memcpy(Y,y,16*MD); evk(NM,Y,x,m,BY); NR0=inva(m); phi(m,m,64); for(int q=0;q<TQ;q++)t[q]=ptk(x[q]); phi(t,t,64); memset(S,0,16384); memcpy(S+1024-MD,SR,16*MD); n2m<0>(S,10); for(int i=1023;i>767;i--)S[i-768]=kx(S[i-768],S[i]); phi(S+1024-MP,S+1024-MP,MP); memcpy(M,NM,16384); n2m<0>(M,10); phi(M,M,MP); phi(NR+MD,A,MP); memset(A+MD,0,16*(MP-MD));
 for(int v=0;v<QV;v+=U){V p[U]={},*X=(V*)t+v; W4 g[U]={}; for(int j=1;j<=MD;j++)UN for(int u=0;u<U;u++)mac4(g[u],p[u]=vx(mul4(p[u],X[u]),BK_(S[1024-j])),BK_(M[j])); UN for(int u=0;u<U;u++)p[u]=mul4(red4(g[u]),((V*)m)[v+u]); for(int j=0;j<J;j++)UN for(int u=0;u<U;u++)b[j][v+u]=p[u],p[u]=vx(mul4(p[u],X[u]),BK_(S[1023-j]));}
 for(int c=9;c;c--)for(int i=J;i--;)if(i>>c&1)for(int j=0;j<c;j++)if((j&c)==j)UN for(int v=0;v<QV;v++)b[i][v]=vx(b[i][v],b[i-(1<<c)+(1<<j)][v]);
 W4 et[QV]={}; static W4 xi[N]; memset(xi,0,sizeof xi); memset(ac,0,sizeof ac); auto on=[](int e){e--; return gmk(e/64)>>e%64&1;};
 for(int j=0;j<J;j+=16){V a[4],p[6]; for(int i=0;i<8;i++)UN for(int v=0;v<QV;v++)mac4(et[v],b[j+i][v],b[j+8+i][v]),bm_[i][v]=md4(b[j+8+i][v],b[j+i][v]); memcpy(a,A+j,256); memcpy(p,a,256); const K*c=(K*)p; // pairs (i, i + 8)
  for(int e=1;e<N;e++){if(on(e)){mac4(xi[e],p[0],p[2]); mac4(xi[e],p[1],p[3]); p[4]=md4(p[0],p[2]); p[5]=md4(p[1],p[3]); for(int v=0;v<QV;v+=U){W4 w[U]; UN for(int u=0;u<U;u++)w[u]=ac[e][v+u];
     for(int i=0;i<8;i+=2)UN for(int u=0;u<U;u++){V f=vx(BK_(c[i]),b[j+8+i][v+u]),g=vx(BK_(c[i+8]),b[j+i][v+u]),h=vx(BK_(c[i+16]),bm_[i][v+u]),k=vx(BK_(c[i+1]),b[j+9+i][v+u]),l=vx(BK_(c[i+9]),b[j+i+1][v+u]),n=vx(BK_(c[i+17]),bm_[i+1][v+u]); w[u].l=vx3(w[u].l,CM(f,g,0),CM(k,l,0)); w[u].h=vx3(w[u].h,CM(f,g,17),CM(k,l,17)); w[u].m=vx3(w[u].m,CM(h,h,1),CM(n,n,1));} UN for(int u=0;u<U;u++)ac[e][v+u]=w[u];}} UN for(int i=0;i<4;i++)p[i]=mul4(p[i],a[i]);}}
 for(auto&w:et)w.l=red4(w); for(int e=0;e<N;e++)if(!e||on(e)){V z=BK_(l4(red4(xi[e]))); for(int v=0;v<QV;v++){W4 w=ac[e][v]; w.m=vx3(w.m,w.l,w.h); V r=e?vx3(red4(w),z,et[v].l):b[0][v]; for(int l=0;l<4;l++)Wf[4*v+l][e?e-1:gM]=((K*)&r)[l];}}
 for(int q=0;q<TQ;q++){for(int o=0;o<NO;o++){KV w; aos2kv(Wf[q]+64*o,&w); tha(&w,WQ[q]+o,PHM[1]);} BY[q]=sm(BY[q],BQ[q]=kget(WQ[q],gM));}}
