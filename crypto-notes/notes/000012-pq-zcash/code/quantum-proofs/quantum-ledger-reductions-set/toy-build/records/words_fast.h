// words_fast.h: fast forms. 64 elements of B bit-sliced (h[q >> 6][plane]); K in the basis theta^b
typedef u64 H __attribute__((vector_size(128))); typedef struct{H h[1];}BV; static H EM[2][16][16];
#define U _Pragma("GCC unroll 16")
#define T64(T,rows,W) static const u64 clear[6]={~0ULL/3,~0ULL/5,~0ULL/17,~0ULL/257,~0ULL/65537,~0ULL>>32}; for(int pass=5;pass>=0;pass--)for(int p=0,h=1<<pass;p<32;p++){T*lo=rows+(W)*(p+(p&-h)),*up=lo+(W)*h; U R(e,W){T d=(lo[e]>>h^up[e])&clear[pass]; lo[e]^=d<<h; up[e]^=d;}}
static void t64(u64*a){T64(u64,a,1)} static void t64y(Y4*a){T64(Y4,a,1)}
static void fast_init(void){R(d,2)R(j,16)R(k,16)R(i,16)EM[d][j][k][i]=-(u64)(b16(d?DU[j]:1<<j,1<<k)>>i&1);}
#ifdef __AVX512F__
enum{NV=2}; typedef u64 VV __attribute__((vector_size(64)));
#define AX(s,m,y) s=(VV)_mm512_ternarylogic_epi64((__m512i)s,(__m512i)y,(__m512i)m,0x78)
#else
enum{NV=4}; typedef Y4 VV;
#define AX(s,m,y) {s^=m&y; __asm__("":"+x"(s));}
#endif
I void bx(BV*o,const BV*a){U R(i,NV)((VV*)o)[i]^=((VV*)a)[i];}
I void mv(const VV*M,int sk,int sh,const BV*a,BV*o){VV s[NV]={0}; const u64*x=(u64*)a; U R(k,16)U R(h,1){VV y=x[16*h+k]+(VV){0}; U R(i,NV)AX(s[NV*h+i],M[sk*k+sh*h+i],y);} U R(i,NV)((VV*)o)[i]=s[i];}
static void mc(const H*e,const BV*a,BV*o){mv((VV*)e,NV,0,a,o);} static void mm(const BV*M,const BV*a,BV*o){mv((VV*)M,NV,NV,a,o);} static void mat(int d,const BV*a,BV*M){R(j,16)mc(EM[d][j],a,M+j);}
static void nib(const BV*r,int n,BV(*t)[16]){R(i,n){memset(t[i],0,128); R(k,4)R(j,1<<k)U R(e,NV)((VV*)&t[i][(1<<k)+j])[e]=((VV*)&t[i][j])[e]^((VV*)&r[4*i+k])[e];}}
I void lk(BV(*t)[16],u64 x,int n,BV*o){VV s[NV]; U R(e,NV)s[e]=((VV*)o)[e]; U R(i,n){const VV*p=(VV*)&t[i][x>>4*i&15]; U R(e,NV)s[e]^=p[e];} U R(e,NV)((VV*)o)[e]=s[e];}
static void t64v(BV*b){T64(VV,(VV*)b,NV)}
I F hi(W w){return w.h^(F){w.m[1],0};} I F lo(W w){return w.l^(F){0,w.m[0]};}
typedef struct{Lg g; F m,mu,ct[32][16]; BV A[128],P[128],o[64],b[8],Mb[16],MT[16],mT,t[64][16]; u16 mq[64],R[32*4096];}Wk;
I F cv(const Wk*k,F y){F a=Z,b=Z; U R(i,16)a^=k->ct[i][y[0]>>4*i&15],b^=k->ct[16+i][y[1]>>4*i&15]; return a^b;}
I F qu(const Wk*k,F y){W w={Z,Z,Z}; mac(&w,y,k->mu); return y^hi(w);} // floor(y t^128 / m)
I F mm_(const Wk*k,F a,F b){W w={Z,Z,Z},v=w; mac(&w,a,b); mac(&v,qu(k,hi(w)),k->m); return lo(w)^lo(v);}
static void ev(const BV*P,F y,BV*o){VV s[NV]={0}; R(h,2)for(u64 x=y[h];x;x&=x-1){const VV*p=(VV*)(P+64*h+__builtin_ctzll(x)); U R(e,NV)s[e]^=p[e];} U R(e,NV)((VV*)o)[e]=s[e];}
// A[b] = sum e*_u beta_(4+p') [theta^b L_a](T) / m(T); o[16..36] = R / m(T) of block 0; g.a, b, c in the basis theta^b
static Wk*prep(const Rec*r){static __thread Wk*k; if(!k)k=aligned_alloc(128,sizeof*k+127&-128); Lg*g=&k->g; lag(r,g); F X[129]={O},iv[128]; X[1]=r->th; for(int i=2;i<129;i++)X[i]=i&1?mul(X[i-1],X[1]):sq(X[i/2]); if(!minv(X,iv))abort();
 R(i,32){k->ct[i][0]=Z; R(e,4)R(j,1<<e)k->ct[i][(1<<e)+j]=k->ct[i][j]^iv[4*i+e];} F m=k->m=cv(k,X[128]); u128 a=(u128)m[1]<<64|m[0],x=a,mu=0; R(i,128){u128 t=x>>127; mu=mu<<1|t; x=x<<1^a&-t;} k->mu=(F){mu,mu>>64};
 R(i,96+4*r->beta)((F*)g)[i]=cv(k,((F*)g)[i]); u64 s[64]; BV*b=k->b,T,c,mi,*P=k->P,*D=k->o; R(h,1){R(j,64){int y=r->x[64*h+j]; s[j]=pw_wb[y]^1|(u64)(pw_wb[y>>1]^1)<<16|(u64)(pw_wb[y>>2]^1)<<32|(u64)pw_wb[y>>3]<<48;} t64(s); memcpy(b[6].h+h,s,128); memcpy(b[5].h+h,s+16,128); memcpy(b[3].h+h,s+32,128); memcpy(T.h+h,s+48,128); b[7].h[h]=(H){-1ULL};}
 mat(0,b+6,k->Mb); mm(k->Mb,b+5,b+4); mat(0,b+3,k->Mb); R(p,3)mm(k->Mb,b+4+p,b+p); mat(0,&T,k->MT); P[0]=b[7]; R(i,127)mm(k->MT,P+i,P+i+1); mm(k->MT,P+127,&c); ev(P,m,&k->mT); bx(&k->mT,&c);
 R(h,1){memset(s,0,512); memcpy(s,k->mT.h+h,128); t64(s); R(j,64)k->mq[64*h+j]=s[j],s[j]=EX[65535-LG[s[j]]]; t64(s); memcpy(mi.h+h,s,128);} mat(0,&mi,k->Mb);
 Y4 z[64]; R(i,64){F q=qu(k,g->a[i]); z[i]=(Y4){q[0],q[1],g->a[i][0],g->a[i][1]};} t64y(z); R(p,4)mat(1,b+4+p,D+16*p); nib(D,16,k->t); memset(&c,0,128); for(int i=127;i>=0;i--)mm(k->MT,&c,&c),lk(k->t,z[i&63][2+(i>>6)],16,&c); mm(k->Mb,&c,k->A); R(i,127)mm(k->MT,k->A+i,k->A+i+1),lk(k->t,z[127-i&63][127-i>>6],16,k->A+i+1);
 BV e,c0; ev(P,cv(k,g->w[0]),&c); mc(EM[1][0],&c,&e); mm(k->Mb,&e,&c0); memset(&e,0,128); memset(z,0,sizeof z); R(u,16){F y=cv(k,pw_img[u]),q=qu(k,y); z[u]=(Y4){q[0],q[1]}; ev(P,y,&c); mc(EM[1][u],&c,&c); bx(&e,&c);} t64y(z); mm(k->Mb,&e,P); mat(1,b+7,D); nib(D,4,k->t); R(i,127)mm(k->MT,P+i,P+i+1),lk(k->t,z[127-i&63][127-i>>6],4,P+i+1);
 nib(P,32,k->t); memset(D,0,sizeof k->o); D[36]=c0; for(int p=1;p<8;p++){if(p<7)mat(0,b+p,k->Mb); for(int i=p-1;i<136;i+=7){F y=cv(k,mul(g->w[i>>3],pw_img[i%8*16])); if(i)memset(&c,0,128); else c=c0; lk(k->t,y[0],16,&c); lk(k->t+16,y[1],16,&c); if(p<7)mm(k->Mb,&c,&c); bx(D+16+i/7,&c);}} return k;}
static void emit(const BV*o,u16*Rr){BV z[64]; R(j,64)R(h,1)R(u,16)((u64*)(z+j%4*16+u))[16*h+j/4]=((u64*)(o+j))[16*h+u]; t64v(z); R(h,1)R(j,64)memcpy(Rr+64*(64*h+j),z[j].h+h,128);}
#if defined(__GFNI__)&&defined(__AVX512VBMI__)
// alpha at the points: 64 slots a vector, four planes of bytes; bits 10, 9, 8 of j have factors in GF(2^8)
typedef __m512i V;
#define GM_ _mm512_gf2p8mul_epi8
#define B4_(x) _mm512_set1_epi32(x)
I void bmv(V a,V b,V c,V d,V*o){V t=GM_(b,d); o[0]=GM_(a,c)^t; o[1]=GM_(a^b,c^d)^o[0]^GM_(t,B4_(0x21212121));}
I void fmv(V*a,const V*b){V t[2],l[2],m[2]; bmv(a[2],a[3],b[2],b[3],t); bmv(a[0],a[1],b[0],b[1],l); bmv(a[0]^a[2],a[1]^a[3],b[0]^b[2],b[1]^b[3],m); a[0]=l[0]^t[0]; a[1]=l[1]^t[1]; a[2]=m[0]^a[0]^t[1]; a[3]=m[1]^a[1]^t[0]^GM_(t[1],B4_(0x21212121));}
I void bc(u32 x,V*o){U R(p,4)o[p]=_mm512_set1_epi8(x>>8*p);}
static void al_fast(const Rec*r,u16*T){static __thread struct{V a[32][64][4],c[4][7][4][4]; u32 X[64][256][3],t[64][3];}*k; if(!k)k=aligned_alloc(64,sizeof*k); memset(k->a,0,sizeof*k->a*(r->beta+1));
 R(q,64){u16 x[256]={1}; R(b,8)R(i,1<<b)x[i+(1<<b)]=b16(x[i],pw_wb[r->x[q]>>b]); R(i,256){u32*p=k->X[q][i],h=x[i]>>8,l=x[i]&255; p[0]=l*0x1010101;p[1]=h*0x1010101;p[2]=(l^GM[0x21][h])*0x1010101;} R(b,3)k->t[q][b]=pw_wb[r->x[q]>>8+b]*0x1010101;}
 for(int i0=0;i0<256;i0+=4){int nh=i0<NJ-1536?7:6; V(*c)[4][4]=k->c[0]; if(i0==NJ-1536)memset(c[6],0,sizeof*c); R(h,nh)R(i,4){const u32*a=r->al[256*h+i0+i]; V v[4],x[4],m[4]; bc(*a,v); R(t,6){static const u64 mk[6]={0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000}; if(t%4==0)bc(a[1+t/4],x); U R(p,4)m[p]=_mm512_mask_mov_epi8(B4_(p?0:0x1010101),mk[t],x[p]); fmv(v,m); if(t!=3)memcpy(m,x,256),fmv(x,m);} memcpy(c[h][i],v,256); memcpy(k->c[1][h][i],v,256); memcpy(k->c[2][h][i],x,256); bc(a[3],k->c[3][h][i]);}
  R(b,r->beta+1){if(b)R(h,nh)R(i,4)if(b&3)fmv(c[h][i],k->c[2][h][i]); else fmv(k->c[1][h][i],k->c[3][h][i]),memcpy(c[h][i],k->c[1][h][i],256);
   for(int q=0;q<TQ;q+=2){V*o=k->a[b][q],s[8],t2=B4_(k->t[q][2]),t[4]; U R(p,8)s[p]=o[p]; U R(p,4)t[p]=B4_(k->t[q+p/2][p%2]); R(i,4)U R(g,2){V y[4]; U R(p,2){V e[3],f=c[3][i][2*g+p]; U R(h,3)e[h]=c[h][i][2*g+p]^GM_(c[4+h][i][2*g+p],t2); U R(u,2){y[2*u+p]=e[0]^GM_(e[2],t[2*u+1])^GM_(e[1]^GM_(f,t[2*u+1]),t[2*u]); U R(h,3)e[h]^=c[4+h][i][2*g+p];}}
     U R(u,2){const u32*x=k->X[q+u][i0+i]; s[4*u+2*g]^=GM_(y[2*u],B4_(x[0]))^GM_(y[2*u+1],B4_(x[1])); s[4*u+2*g+1]^=GM_(y[2*u],B4_(x[1]))^GM_(y[2*u+1],B4_(x[2]));}} U R(p,8)o[p]=s[p];}}}
 R(i,64*(r->beta+1)){const u8*a=(u8*)k->a+256*i; u16*o=T+192*i; R(j,64)o[3*j]=a[j]|a[64+j]<<8,o[3*j+1]=a[128+j]|a[192+j]<<8;} al_end(T);}
#else
// alpha at the points without GFNI (AVX2 or AVX-512BW); the bytes of al_slow. Products by constants are GF(2^8)-linear on byte planes
#ifdef __AVX512BW__
typedef __m512i V_; enum{VN=1};
#define SH_(t,x) _mm512_shuffle_epi8(t,x)
#define TB_(t) _mm512_broadcast_i32x4(*(const __m128i*)(t))
#define NB_(n,x) (n)[0]=(x)&_mm512_set1_epi8(15),(n)[1]=_mm512_srli_epi16(x,4)&_mm512_set1_epi8(15)
#else
typedef __m256i V_; enum{VN=2};
#define SH_(t,x) _mm256_shuffle_epi8(t,x)
#define TB_(t) _mm256_broadcastsi128_si256(*(const __m128i*)(t))
#define NB_(n,x) (n)[0]=(x)&_mm256_set1_epi8(15),(n)[1]=_mm256_srli_epi16(x,4)&_mm256_set1_epi8(15)
#endif
#define G8_(n,y) (SH_(TB_(k->t[y]),(n)[0])^SH_(TB_(k->t[y]+16),(n)[1]))
typedef struct{V_ c[2][1792][4][VN],a[64][4][VN]; u8 t[256][32],w[64][8],X[256][64][4]; u32 m[2][1792][4];}Ak;
I void al_mul(const Ak*k,V_(*c)[VN],const u32*m){U R(v,VN){V_ n[4][2]; U R(s,4)NB_(n[s],c[s][v]); U R(p,4)c[p][v]=G8_(n[0],m[0]>>8*p&255)^G8_(n[1],m[1]>>8*p&255)^G8_(n[2],m[2]>>8*p&255)^G8_(n[3],m[3]>>8*p&255);}}
I void al_pts(Ak*k,int i,int nh){R(g,2)R(v,VN){V_ n[2][7][2]; U R(p,2)U for(int h=1;h<nh;h++)NB_(n[p][h],k->c[0][256*h+i][2*g+p][v]);
  R(q,TQ){V_ y=k->c[0][i][2*g][v],z=k->c[0][i][2*g+1][v],a[2],b[2]; const u8*x=k->X[i][q]; U for(int h=1;h<nh;h++){V_ s=TB_(k->t[k->w[q][h]]),t=TB_(k->t[k->w[q][h]]+16); y^=SH_(s,n[0][h][0])^SH_(t,n[0][h][1]); z^=SH_(s,n[1][h][0])^SH_(t,n[1][h][1]);}
   NB_(a,y); NB_(b,z); k->a[q][2*g][v]^=G8_(a,x[0])^G8_(b,x[1]); k->a[q][2*g+1][v]^=G8_(a,x[1])^G8_(b,x[2]);}}}
static void al_fast(const Rec*r,u16*T){static __thread Ak*k; if(!k){k=aligned_alloc(64,sizeof*k+63&-64); R(y,256)R(i,16)k->t[y][i]=GM[y][i],k->t[y][16+i]=GM[y][16*i];}
 R(q,TQ){u16 x[256]={1}; R(b,8)R(i,1<<b)x[i+(1<<b)]=b16(x[i],pw_wb[r->x[q]>>b]); R(i,256){u8*p=k->X[i][q]; p[0]=x[i];p[1]=x[i]>>8;p[2]=p[0]^GM[0x21][p[1]];} k->w[q][0]=1; R(b,3)R(i,1<<b)k->w[q][i+(1<<b)]=GM[k->w[q][i]][pw_wb[r->x[q]>>8+b]];}
 R(j,NJ){const u32*a=r->al[j]; u32 e[64]={*a},b2=f32(a[2],a[2]),b4=f32(b2,b2); R(i,63)e[i+1]=i<15?f32(e[i],a[1]):f32(e[i-15],a[2]); R(p,4){R(i,64)((u8*)k->c[0][j][p])[i]=e[i]>>8*p; k->m[0][j][p]=f32(b4,1u<<8*p); k->m[1][j][p]=f32(a[3],1u<<8*p);} memcpy(k->c[1][j],k->c[0][j],256);}
 R(b,r->beta+1){if(b)R(j,NJ)if(b&3)al_mul(k,k->c[0][j],k->m[0][j]); else al_mul(k,k->c[1][j],k->m[1][j]),memcpy(k->c[0][j],k->c[1][j],256);
  memset(k->a,0,sizeof k->a); R(i,NJ-1536)al_pts(k,i,7); for(int i=NJ-1536;i<256;i++)al_pts(k,i,6);
  R(q,64){const u8*a=(u8*)k->a[q]; u16*o=T+192*(64*b+q); R(j,64)o[3*j]=a[j]|a[64+j]<<8,o[3*j+1]=a[128+j]|a[192+j]<<8;}} al_end(T);}
#endif
void pw_big(const Rec*r,u16*T){Wk*k=prep(r); u16*Rr=k->R; BV c,*P=k->P; mat(0,&k->mT,k->Mb); for(int j=16;j<37;j++)mm(k->Mb,k->o+j,k->o+j); k->o[37]=k->mT; emit(k->o,Rr); mm(k->Mb,k->b+3,&c); R(i,128)mm(k->Mb,k->A+i,P+i); mat(0,&c,k->Mb); R(i,128)mm(k->Mb,k->A+i,k->A+i); // A: phases 0-3, P: 4-7
#if defined(__GFNI__)&&defined(__AVX512VBMI__)
 V*y=(V*)k->t,pa,pm,i0,i1; u8 t[4][64]; R(i,64)t[0][i]=16*(i&3)+(i>>2),t[1][i]=8*(7-i%8)+i/8,t[2][i]=i/2+64*(i&1),t[3][i]=t[2][i]^32; pa=_mm512_loadu_si512(t[0]);pm=_mm512_loadu_si512(t[1]);i0=_mm512_loadu_si512(t[2]);i1=_mm512_loadu_si512(t[3]);
 R(h,2*r->beta){V a[16],b[16]; R(j,64)((F*)a)[j]=mm_(k,k->g.b[j&31],k->g.c[h/2*4+j/32*2+h%2]); U R(s,4){U R(i,8)b[2*i]=_mm512_unpacklo_epi8(a[i],a[i+8]),b[2*i+1]=_mm512_unpackhi_epi8(a[i],a[i+8]); memcpy(a,b,1024);} R(i,16)y[16*h+i]=_mm512_permutexvar_epi8(pa,a[i]);}
 R(i,4)t64v(k->A+64*i); R(q,TQ){V M[8]; R(i,8)M[i]=_mm512_permutexvar_epi8(pm,((V*)&k->A[i%4*64+q%64].h[q/64])[i/4]); const u64*m=(u64*)M; R(h,r->beta){V l={0},u={0},*x=y+32*h;
#define AF(x,i) _mm512_gf2p8affine_epi64_epi8(x,_mm512_set1_epi64(m[i]),0)
   U for(int p=0;p<32;p+=2)l=_mm512_ternarylogic_epi64(l,AF(x[p],p),AF(x[p+1],p+1),0x96),u=_mm512_ternarylogic_epi64(u,AF(x[p],32+p),AF(x[p+1],33+p),0x96); u16*d=Rr+4096*(h+1)+64*q; _mm512_storeu_si512(d,_mm512_permutex2var_epi8(l,i0,u)); _mm512_storeu_si512(d+32,_mm512_permutex2var_epi8(l,i1,u));}}
#else
 nib(k->A,64,k->t); R(h,r->beta){R(j,64){memset(k->o+j,0,128); R(s,2){F y=mm_(k,k->g.b[j&31],k->g.c[4*h+j/32*2+s]); lk(k->t+32*s,y[0],16,k->o+j); lk(k->t+32*s+16,y[1],16,k->o+j);}} emit(k->o,Rr+4096*(h+1));}
#endif
 R(w,NWD)R(q,TQ)Rr[4096*(1+w/64)+64*q+w%64]^=b16(r->aw[w],k->mq[q]); al_fast(r,T); R(i,4096*(r->beta+1))T[3*i+2]=Rr[i];}
// pairs of F
#ifdef __VPCLMULQDQ__
#define C2(a,b,i) (Y4)_mm256_clmulepi64_epi128((__m256i)(a),(__m256i)(b),i)
typedef struct{Y4 l,m,h;}W2; I void mac2(W2*w,const F*a_,const Y4*b_){Y4 a=(Y4)_mm256_broadcastsi128_si256((__m128i)*a_),b=*b_; w->l^=C2(a,b,0); w->h^=C2(a,b,17); w->m^=C2(a,b,1)^C2(a,b,16);}
I void red2(W2 w,Y4*o){const Y4 p={0x87,0,0x87,0}; w.m^=C2(w.h,p,1); *o=w.l^(Y4)_mm256_slli_si256((__m256i)w.m,8)^C2(w.h^(Y4)_mm256_srli_si256((__m256i)w.m,8),p,0);}
#else
typedef struct{W a,b;}W2; I void mac2(W2*w,const F*a,const Y4*b){mac(&w->a,*a,((F*)b)[0]); mac(&w->b,*a,((F*)b)[1]);} I void red2(W2 w,Y4*o){((F*)o)[0]=red(w.a); ((F*)o)[1]=red(w.b);}
#endif
static void kar(const F*a,const Y4*b,int n,Y4*o){if(n==8){U R(k,15){W2 w={0}; U for(int i=k>7?k-7:0;i<=k&&i<8;i++)mac2(&w,a+i,b+k-i); red2(w,o+k);} o[15]=(Y4){0}; return;} int h=n/2; F s[64]; Y4 t[64],m[128]; R(i,h)s[i]=a[i]^a[h+i],t[i]=b[i]^b[h+i]; kar(a,b,h,o); kar(a+h,b+h,h,o+n); kar(s,t,h,m); R(i,n)m[i]^=o[i]^o[n+i]; R(i,n)o[h+i]^=m[i];}
// o[i] ^= sum over bits j of m of a[i - j], i < 128; up: only i - j < 0 (a[0..7] = 0), else only i - j >= 0 (a[-8..-1] = 0)
static void bp(F m,const Y4*a,Y4*o,int up){u128 w=(u128)m[1]<<64|m[0]; for(int i=0;i<128;i+=8){Y4 s[8]; U R(e,8)s[e]=o[i+e]; u128 y=up?w>>i<<i:i<120?w&((u128)256<<i)-1:w; R(h,2)for(u64 x=y>>64*h;x;x&=x-1){const Y4*p=a+i-64*h-__builtin_ctzll(x); U R(e,8)s[e]^=p[e];} U R(e,8)o[i+e]=s[e];}}
I void fold(Y4(*t)[256],const BV*a,Y4*o){W2 w={0}; R(u,16){const u8*x=(u8*)a+8*u; Y4 s={0},v={0}; U R(i,4)s^=t[i][x[i]],v^=t[4+i][x[4+i]]; s^=v; mac2(&w,pw_img+u,&s);} red2(w,o);}
// alpha folded: sum_j u_j (sum_i w_i mon_i(j)) (sum_q fq X_j(x_q)), NW values of j a vector
#if defined(__VPCLMULQDQ__)&&defined(__AVX512BW__)
enum{NW=4}; typedef u64 G4 __attribute__((vector_size(64)));
#define C4(a,b,i) (G4)_mm512_clmulepi64_epi128((__m512i)(a),(__m512i)(b),i)
#define S4(d,a) (G4)_mm512_bs##d##li_epi128((__m512i)(a),8)
#define BC(a) (G4)_mm512_broadcast_i32x4((__m128i)(a))
#else
enum{NW=1}; typedef F G4;
#define C4 CL
#define S4(d,a) (F)_mm_s##d##li_si128((__m128i)(a),8)
#define BC(a) (a)
#endif
typedef struct{G4 l,m,h;}W4; I void mac4(W4*w,G4 a,G4 b){w->l^=C4(a,b,0); w->h^=C4(a,b,17); w->m^=C4(a,b,1)^C4(a,b,16);} I G4 red4(W4 w){G4 p=BC(((F){0x87,0})); w.m^=C4(w.h,p,1); return w.l^S4(l,w.m)^C4(w.h^S4(r,w.m),p,0);}
I G4 mul4(G4 a,G4 b){W4 w={0}; mac4(&w,a,b); return red4(w);} I G4 sq4(G4 a){W4 w={0}; w.l=C4(a,a,0); w.h=C4(a,a,17); return red4(w);}
static F al_fold(const Rec*r,const F*fq,const F*y){enum{Q=512/NW,L=32/NW}; static __thread G4 c[2][NJ/NW],E[6][Q]; G4 Y[11],ks[6],lo[2][L]; R(i,11)Y[i]=BC(y[i]); int N=r->beta+1,b0=__builtin_ctz(N); F f0=O,x=O; R(i,5){ks[i]=BC(x); x=i>b0&&N>>i&1?O:i<b0?O:mul(x,y[6+i]); f0=mul(f0,y[6+i]);} ks[5]=BC(x); x=mul(f0,mul(y[3],y[4])); G4 k0=BC(mul(f0,y[5])),k1=BC(mul(x,y[2])),k2=BC(mul(x,y[1]));
 R(j,NJ/NW){G4 v[4]; R(e,NW)U R(i,4){u32 a=r->al[NW*j+e][i]; ((F*)(v+i))[e]=PH[0][a&255]^PH[1][a>>8&255]^PH[2][a>>16&255]^PH[3][a>>24];} G4 a2=sq4(v[1]),a4=sq4(a2),b2=sq4(v[2]),m=b2,s=BC(O),t=s; // blocks below N, bit by bit; s lacks the factor ks
  U R(i,5){m=i==2?v[3]:sq4(m); if(i==b0)s=t; else if(N>>i&1){W4 w={0}; mac4(&w,Y[6+i],t); mac4(&w,mul4(m,ks[i]),s); s=red4(w);} if(i<4)t=i?mul4(t,Y[6+i]^m):Y[6]^m;} if(N<17)s=mul4(s,ks[5]);
  W4 w={0},u={0},z={0}; mac4(&w,mul4(Y[4]^v[2],Y[5]^b2),s^BC(f0)); mac4(&w,k0,v[2]); mac4(&u,k1,Y[1]^a2); mac4(&u,k2,a4); mac4(&z,red4(w),mul4(mul4(Y[1]^a2,Y[2]^a4),Y[3]^sq4(a4))); mac4(&z,red4(u),b2); s=c[0][j]=mul4(red4(z),mul4(*v,*Y^v[1])); c[1][j]=s^S4(r,s);}
 R(b,6){G4 p=BC(WF[(4<<b)-2]),q=BC(WF[(2<<b)-1]); R(i,Q){W4 w={0}; mac4(&w,p,c[0][Q+i]); mac4(&w,q,c[0][2*Q+i]); E[b][i]=red4(w);}} // X_512, X_1024 are linear in x >> 9
 W o={Z,Z,Z}; int g=0; R(q,TQ){u16 t[2][32]={{1},{1}},h=b16(pw_wb[q],pw_wb[r->x[q]>>9]); R(b,9){u16*p=t[b>4],w=pw_wb[r->x[q]>>b]; int m=1<<b%5; R(i,m)p[m+i]=b16(p[i],w);} R(i,8)t[1][16+i]=b16(h,t[1][i]); R(i,32)((F*)*lo)[i]=phb(t[0][i]); R(i,L)lo[1][i]=lo[0][i]^S4(r,lo[0][i]); W4 a={0};
  u64 k=-(u64)((g^r->x[q])>>9&1),n=-(u64)!!q; g=r->x[q]; const G4*d=E[__builtin_ctz(q|32)]; R(i,Q){G4 s=c[0][i]^=d[i]&n^c[0][Q+i]&k; c[1][i]=s^S4(r,s);}
  R(h,NJ/32-32){W4 w={0}; const G4*p=*c+L*(h+h/16*32),*e=p+NJ/NW; U R(i,L)w.l^=C4(p[i],lo[0][i],0),w.h^=C4(p[i],lo[0][i],17),w.m^=C4(e[i],lo[1][i],0); w.m^=w.l^w.h; mac4(&a,red4(w),BC(phb(t[1][h])));} G4 s=red4(a); x=Z; R(e,NW)x^=((F*)&s)[e]; mac(&o,x,fq[q]);} return red(o);}
F pw_cols(const Rec*r,const F*fb,const F*fq,const F*fs){F ty[11],tz=fs[63]^O; R(i,6)ty[i]=fs[63^1<<i]; R(i,63)tz|=fs[i]^mul(fs[i|i+1],ty[__builtin_ctz(~i)]); memcpy(ty+6,fb+32,80); R(i,31)tz|=fb[i]^mul(fb[i|i+1],ty[6+__builtin_ctz(~i)]); if(!z0(tz)||r->beta>30)return pw_cols_slow(r,fb,fq,fs); Wk*k=prep(r); Y4(*t)[256]=(void*)k->t,G3[128]={0},X[264],Qt[136],e; F G2[128]={0},sq_=Z,sm=Z; W s={Z,Z,Z},u=s,v=s;
 R(i,8){t[i][0]=(Y4){0}; R(b,8){int q=8*i+b; F f=q<TQ?fq[q]:Z,y=mul(f,phb(k->mq[q])),x=mul(y,phb(1^pw_wb[r->x[q]>>2])); sq_^=f; sm^=y; e=(Y4){x[0],x[1],y[0],y[1]}; R(j,1<<b)t[i][(1<<b)+j]=t[i][j]^e;}}
 R(i,32)R(h,2)for(u64 x=k->g.b[i][h];x;x&=x-1)G2[64*h+__builtin_ctzll(x)]^=fs[32+i]; R(c,4*r->beta){F y=c&2?fb[c/4+1]:mul(fb[c/4+1],fs[31]),*g=(F*)G3+c%2; R(h,2)for(u64 x=k->g.c[c][h];x;x&=x-1)g[128*h+2*__builtin_ctzll(x)]^=y;}
 kar(G2,G3,128,X); memset(X+256,0,256); memset(Qt,0,256); memcpy(Qt+8,X+128,4096); bp(k->mu,X+256,Qt+8,1); bp(k->m,Qt+8,X,0);
 R(i,128){fold(t,k->A+i,&e); mac(&s,(F){e[0],e[1]},((F*)X)[2*i]); mac(&s,(F){e[2],e[3]},((F*)X)[2*i+1]);} for(int j=16;j<37;j++){fold(t,k->o+j,&e); mac(&u,(F){e[2],e[3]},fs[j]);} mac(&u,sm,fs[37]); mac(&s,red(u),fb[0]);
 R(w,NWD)mac(&v,mul(fs[w&63],fb[1+w/64]),phb(r->aw[w])); mac(&s,red(v),sm); return mul(mul(*fb,sq_),fs[38]^mul(fs[39],pw_img[16]))^mul(red(s),pw_img[KP])^mul(fb[31],al_fold(r,fq,ty));}
