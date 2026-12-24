// table_kernels.h: the prover's matrix kernels on 16-entry register tables; no address depends on data. A table set is 256 F: t[32 byte + 16 nibble + plane]
static void mkn(F*t,const F*c,int n){for(;n--;c+=4,t+=16){F v[16],w[16];v[0]=F0;U_ for(int i=1;i<16;i++)v[i]=v[i&i-1]^c[__builtin_ctz(i)];U_ for(int s=0;s<4;s++){U_ for(int i=0;i<8;i++)w[2*i]=_mm_unpacklo_epi8(v[i],v[i+8]),w[2*i+1]=_mm_unpackhi_epi8(v[i],v[i+8]);U_ for(int i=0;i<16;i++)v[i]=w[i];}memcpy(t,v,256);}}AI void mkm(V*M,const F*c){mkn((F*)M,c,16);}
AI void ac8(Y*a,const F*t,Y x){Y l=NLO(x),h=NHI(x);U_ for(int o=0;o<8;o++)a[o]^=TY(BY(t[o]),l)^TY(BY(t[16+o]),h);}AI V pl8(const Y*a,int j){const u64*p=(u64*)a+j;return PB(p_set(p[0],p[Z],p[2*Z],p[3*Z],p[4*Z],p[5*Z],p[6*Z],p[7*Z]));}
AI void tz(Y*y,const V*const*p,long o){ // y[b] = words b of Z vectors
#ifdef __AVX2__
U_ for(int h=0;h<2;h++){Y a=((Yu*)(p[0]+o))[h],b=((Yu*)(p[1]+o))[h],c=((Yu*)(p[2]+o))[h],d=((Yu*)(p[3]+o))[h],t=YUL(a,b),u=YUH(a,b),v=YUL(c,d),w=YUH(c,d);y[4*h]=_mm256_permute2x128_si256(t,v,0x20);y[4*h+1]=_mm256_permute2x128_si256(u,w,0x20);y[4*h+2]=_mm256_permute2x128_si256(t,v,0x31);y[4*h+3]=_mm256_permute2x128_si256(u,w,0x31);}
#else
Q4 y[2*k]=_mm_unpacklo_epi64(p[0][o].q[k],p[1][o].q[k]),y[2*k+1]=_mm_unpackhi_epi64(p[0][o].q[k],p[1][o].q[k]);
#endif
}
template<int b0=0,int nb=8>static void ws(E*o,const V*x,int ng,long gs,long cs,int nc,const V*M,int add){for(int g=0;g<ng;g+=Z){Y y[8*nc];const V*p[Z];for(int j=0;j<Z;j++)p[j]=x+std::min(g+j,ng-1)*gs;for(int k=0;k<nc;k++)tz(y+8*k,p,k*cs);
  for(int h=0;h<2;h++){Y a[8]={};const F*t=(F*)M+8*h;for(int k=0;k<nc;k++)for(int b=8*k+b0;b<8*k+b0+nb;b++)ac8(a,t+32*b,y[b]);for(int j=0;j<Z&&g+j<ng;j++){V s=pl8(a,j),*d=&o[g+j].l+h;*d=add?*d^s:s;}}}}
#define SW(s,m) U_ for(int i=0;i<8;i++)if(!(i&s)){YU d=(t[i]>>s^t[i+s])&m;t[i+s]^=d;t[i]^=d<<s;}
AI void bt8(V*o,const V*x,long s){for(int u=0;u<8/Z;u++){YU t[8];U_ for(int i=0;i<8;i++)t[i]=(YU)((Yu*)(x+i*s))[u];SW(4,0x0f0f0f0f0f0f0f0fULL)SW(2,0x3333333333333333ULL)SW(1,0x5555555555555555ULL)U_ for(int i=0;i<8;i++)((Yu*)(o+i))[u]=(Y)t[i];}t8(o);U_ for(int b=0;b<8;b++)o[b]=PB(o[b]);} // o[b] word e, byte j, bit k = bit 8b + j of x[k], lane e
static void fold64(E*o,long es,int ne,const V*x,const u64*MF){V y[8][8];for(int a=0;a<8;a++)bt8(y[a],x+1544*a,193);for(int b=0;b<16;b++)for(int e=0;e<ne;e+=Z){Y l[8]={};for(int a=0;a<8;a++)ac8(l,(F*)MF+32*a+b%2*8,*(Yu*)&y[a][b/2][e]);for(int j=0;j<Z&&e+j<ne;j++)(&o[(e+j)*es+b/2].l)[b%2]=pl8(l,j);}}
AI void e2f(F*f,const E*S,long n){for(;n--;f+=8,S++){E x=*S;Q4 f[2*k]=_mm_unpacklo_epi64(x.l.q[k],x.h.q[k]),f[2*k+1]=_mm_unpackhi_epi64(x.l.q[k],x.h.q[k]);}}
static void foldall(F*o,const V*x,long os,int nO,const V*M){V y[8*nO][8];E r[8];for(int a=0;a<8*nO;a++)bt8(y[a],x+a/8*os+a%8*8,1),t8(y[a]);for(int b=0;b<8;b+=Z)for(int h=0;h<2;h++){Y l[8]={};for(int a=0;a<64*nO;a++)ac8(l,(F*)M+8*h+32*a,*(Yu*)&y[0][a][b]);for(int j=0;j<Z;j++)(&r[b+j].l)[h]=pl8(l,j);}e2f(o,r,8);}
static void mkall(V*M,const F*w,int nO,int n){for(int a=0;a<8*nO;a++){F c[64];for(int i=0;i<64;i++){int I=512*(a/8)+64*(i/8)+8*(a%8)+i%8;c[i]=I<n?w[I]:F0;}mkm(M+64*a,c);}}AI void mkf(u64*M,const F*w){mkm((V*)M,w);}
// a[o] byte z += byte o of sum_i g_i (bit z of word i), n octets of words, 32 F of tables an octet
AI YU dsw(YU word,u64 mask,int s){YU d=(word>>s^word)&mask;return word^d^d<<s;}static void bitn(V*a,const u64*w,int n,const F*M){V x[n];for(int i=0;i<n;i++){x[i]=PB(VL(w+8*i));U_ for(int u=0;u<8/Z;u++)((Yu*)(x+i))[u]=(Y)dsw(dsw(dsw((YU)((Yu*)(x+i))[u],0x00aa00aa00aa00aa,7),0x0000cccc0000cccc,14),0xf0f0f0f0,28);}
 for(int u=0;u<16/Z;u++){Y c[8]={};for(int i=0;i<n;i++)ac8(c,M+32*i+u%2*8,((Yu*)(x+i))[u/2]);U_ for(int o=0;o<8;o++)((Yu*)(a+u%2*8+o))[u/2]^=c[o];}}
// products in GF(2^16): a vector holds 32 low bytes, then 32 high bytes; spl() maps two plane groups to that form and back
static LM EMI;static u16 un16(F a){return lm_ap(&EMI,a)[0];}static F NT[2][512][8];struct N8{Y t[8];N8(F(*N)[8],u32 a){U_ for(int i=0;i<8;i++)t[i]=BY(N[a&255][i]^N[256+(a>>8)][i]);}};AI V spl(const V&a){return{_mm_unpacklo_epi64(a.q[0],a.q[2]),_mm_unpacklo_epi64(a.q[1],a.q[3]),_mm_unpackhi_epi64(a.q[0],a.q[2]),_mm_unpackhi_epi64(a.q[1],a.q[3])};}
template<class T>static void mknt(F(*N)[8],T f){for(int i=0;i<16;i++){F c[16],t[64];for(int k=0;k<16;k++)c[k]=_mm_cvtsi32_si128(f(i,k));mkn(t,c,4);for(int q=0;q<8;q++)N[i/8*256+(1<<i%8)][q]=t[q%4*16+q/4];}for(int t=0;t<512;t++)for(int i=0,u=t&255;i<8&&u&u-1;i++)N[t][i]=N[t&t-1][i]^N[t-u+(u&-u)][i];}
template<int s,int bf>AI void mad(V*o,const V*p,V*q,long n,const N8&m){for(long i=0;i<n;i++)U_ for(int u=0;u<4/Z;u++){Yu*y=(Yu*)(q+i)+u,*x=(Yu*)(p+i)+u,*z=(Yu*)(o+i)+u;Y e=*y,f=y[4/Z],a=NLO(e),b=NHI(e),c=NLO(f),d=NHI(f),l=TY(m.t[0],a)^TY(m.t[1],b)^TY(m.t[2],c)^TY(m.t[3],d),h=s?TY(m.t[0],c)^TY(m.t[1],d):TY(m.t[4],a)^TY(m.t[5],b)^TY(m.t[6],c)^TY(m.t[7],d);if(bf<2)l^=*x,h^=x[4/Z];*z=l;z[4/Z]=h;if(bf==1)*y=e^l,y[4/Z]=f^h;}} // s: factor in GF(2^8), Cantor basis
static void ft(V*p,int n,int k,u32 x,int g){long s=(long)n<<k;N8 m(NT[g],x>>k);if(g||x>>k>255)mad<0,1>(p,p,p+s,s,m);else mad<1,1>(p,p,p+s,s,m);if(k)ft(p,n,k-1,x,g),ft(p+s,n,k-1,x+(1<<k),g);}
AI void kf8(V*s){kd8(s);}static void pk_init(){F c[128],iv[128];for(int i=0;i<128;i++)c[i]=fm(uf((K)1<<i/16),WF[1<<i%16]);if(!lm_inv(c,iv))abort();lm_make(&EMI,iv);mknt(NT[0],[](int i,int k){return un16(fm(CB[i],CB[k]));});}
