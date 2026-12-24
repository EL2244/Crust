// words_fast.h: fast forms. 64 NH elements of B bit-sliced (h[q >> 6][plane]); K in the basis theta^b
enum{NH=(TQ+63)/64}; typedef u64 H __attribute__((vector_size(128))); typedef struct{H h[NH];}BV; static H EM[2][16][16];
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
I void bx(BV*o,const BV*a){U R(i,NH*NV)((VV*)o)[i]^=((VV*)a)[i];}
I void mv(const VV*M,int sk,int sh,const BV*a,BV*o){VV s[NH*NV]={0}; const u64*x=(u64*)a; U R(k,16)U R(h,NH){VV y=x[16*h+k]+(VV){0}; U R(i,NV)AX(s[NV*h+i],M[sk*k+sh*h+i],y);} U R(i,NH*NV)((VV*)o)[i]=s[i];}
static void mc(const H*e,const BV*a,BV*o){mv((VV*)e,NV,0,a,o);} static void mm(const BV*M,const BV*a,BV*o){mv((VV*)M,NH*NV,NV,a,o);} static void mat(int d,const BV*a,BV*M){R(j,16)mc(EM[d][j],a,M+j);}
static void nib(const BV*r,int n,BV(*t)[16]){R(i,n){memset(t[i],0,sizeof(BV)); R(k,4)R(j,1<<k)U R(e,NH*NV)((VV*)&t[i][(1<<k)+j])[e]=((VV*)&t[i][j])[e]^((VV*)&r[4*i+k])[e];}}
I void lk(BV(*t)[16],u64 x,int n,BV*o){VV s[NH*NV]; U R(e,NH*NV)s[e]=((VV*)o)[e]; U R(i,n){const VV*p=(VV*)&t[i][x>>4*i&15]; U R(e,NH*NV)s[e]^=p[e];} U R(e,NH*NV)((VV*)o)[e]=s[e];}
static void t64v(BV*b){T64(VV,(VV*)b,NH*NV)}
I F hi(W w){return w.h^(F){w.m[1],0};} I F lo(W w){return w.l^(F){0,w.m[0]};}
typedef struct{Lg g; F m,mu,ct[32][16]; BV A[128],P[128],o[64],b[8],Mb[16],MT[16],mT,t[64][16]; u16 mq[64*NH];}Wk;
I F cv(const Wk*k,F y){F a=Z,b=Z; U R(i,16)a^=k->ct[i][y[0]>>4*i&15],b^=k->ct[16+i][y[1]>>4*i&15]; return a^b;}
I F qu(const Wk*k,F y){W w={Z,Z,Z}; mac(&w,y,k->mu); return y^hi(w);} // floor(y t^128 / m)
I F mm_(const Wk*k,F a,F b){W w={Z,Z,Z},v=w; mac(&w,a,b); mac(&v,qu(k,hi(w)),k->m); return lo(w)^lo(v);}
static void ev(const BV*P,F y,BV*o){VV s[NH*NV]={0}; R(h,2)for(u64 x=y[h];x;x&=x-1){const VV*p=(VV*)(P+64*h+__builtin_ctzll(x)); U R(e,NH*NV)s[e]^=p[e];} U R(e,NH*NV)((VV*)o)[e]=s[e];}
// A[b] = sum e*_u beta_(4+p') [theta^b L_a](T) / m(T); o[16..36] = R / m(T) of block 0; g.a, b, c in the basis theta^b
static Wk*prep(const Rec*r){static __thread Wk*k; if(!k)k=aligned_alloc(128,sizeof*k+127&-128); Lg*g=&k->g; lag(r,g); F X[129]={O},iv[128]; X[1]=r->th; for(int i=2;i<129;i++)X[i]=i&1?mul(X[i-1],X[1]):sq(X[i/2]); if(!minv(X,iv))abort();
 R(i,32){k->ct[i][0]=Z; R(e,4)R(j,1<<e)k->ct[i][(1<<e)+j]=k->ct[i][j]^iv[4*i+e];} F m=k->m=cv(k,X[128]); u128 a=(u128)m[1]<<64|m[0],x=a,mu=0; R(i,128){u128 t=x>>127; mu=mu<<1|t; x=x<<1^a&-t;} k->mu=(F){mu,mu>>64};
 R(i,96+4*r->beta)((F*)g)[i]=cv(k,((F*)g)[i]); u64 s[64]; BV*b=k->b,T,c,mi,*P=k->P,*D=k->o; R(h,NH){R(j,64){int y=r->x[64*h+j]; s[j]=pw_wb[y]^1|(u64)(pw_wb[y>>1]^1)<<16|(u64)(pw_wb[y>>2]^1)<<32|(u64)pw_wb[y>>3]<<48;} t64(s); memcpy(b[6].h+h,s,128); memcpy(b[5].h+h,s+16,128); memcpy(b[3].h+h,s+32,128); memcpy(T.h+h,s+48,128); b[7].h[h]=(H){-1ULL};}
 mat(0,b+6,k->Mb); mm(k->Mb,b+5,b+4); mat(0,b+3,k->Mb); R(p,3)mm(k->Mb,b+4+p,b+p); mat(0,&T,k->MT); P[0]=b[7]; R(i,127)mm(k->MT,P+i,P+i+1); mm(k->MT,P+127,&c); ev(P,m,&k->mT); bx(&k->mT,&c);
 R(h,NH){memset(s,0,512); memcpy(s,k->mT.h+h,128); t64(s); R(j,64)k->mq[64*h+j]=s[j],s[j]=EX[65535-LG[s[j]]]; t64(s); memcpy(mi.h+h,s,128);} mat(0,&mi,k->Mb);
 Y4 z[64]; R(i,64){F q=qu(k,g->a[i]); z[i]=(Y4){q[0],q[1],g->a[i][0],g->a[i][1]};} t64y(z); R(p,4)mat(1,b+4+p,D+16*p); nib(D,16,k->t); memset(&c,0,sizeof c); for(int i=127;i>=0;i--)mm(k->MT,&c,&c),lk(k->t,z[i&63][2+(i>>6)],16,&c); mm(k->Mb,&c,k->A); R(i,127)mm(k->MT,k->A+i,k->A+i+1),lk(k->t,z[127-i&63][127-i>>6],16,k->A+i+1);
 BV e,c0; ev(P,cv(k,g->w[0]),&c); mc(EM[1][0],&c,&e); mm(k->Mb,&e,&c0); memset(&e,0,sizeof e); memset(z,0,sizeof z); R(u,16){F y=cv(k,pw_img[u]),q=qu(k,y); z[u]=(Y4){q[0],q[1]}; ev(P,y,&c); mc(EM[1][u],&c,&c); bx(&e,&c);} t64y(z); mm(k->Mb,&e,P); mat(1,b+7,D); nib(D,4,k->t); R(i,127)mm(k->MT,P+i,P+i+1),lk(k->t,z[127-i&63][127-i>>6],4,P+i+1);
 nib(P,32,k->t); memset(D,0,sizeof k->o); D[36]=c0; for(int p=1;p<8;p++){if(p<7)mat(0,b+p,k->Mb); for(int i=p-1;i<136;i+=7){F y=cv(k,mul(g->w[i>>3],pw_img[i%8*16])); if(i)memset(&c,0,sizeof c); else c=c0; lk(k->t,y[0],16,&c); lk(k->t+16,y[1],16,&c); if(p<7)mm(k->Mb,&c,&c); bx(D+16+i/7,&c);}} return k;}
static void emit(const BV*o,u16*Rr){BV z[64]; R(j,64)R(h,NH)R(u,16)((u64*)(z+j%4*16+u))[16*h+j/4]=((u64*)(o+j))[16*h+u]; t64v(z); R(q,TQ)memcpy(Rr+64*q,z[q&63].h+q/64,128);}
void pw_big(const Rec*r,F*A,u16*Rr){Wk*k=prep(r); R(h,r->beta+1)R(j,64)A[64*h+j]=aw(r,h,j); BV c,*P=k->P; mat(0,&k->mT,k->Mb); for(int j=16;j<37;j++)mm(k->Mb,k->o+j,k->o+j); k->o[37]=k->mT; emit(k->o,Rr); mm(k->Mb,k->b+3,&c); R(i,128)mm(k->Mb,k->A+i,P+i); mat(0,&c,k->Mb); R(i,128)mm(k->Mb,k->A+i,k->A+i); // A: phases 0-3, P: 4-7
#if defined(__GFNI__)&&defined(__AVX512VBMI__)
 typedef __m512i V; V*y=(V*)k->t,pa,pm,i0,i1; u8 t[4][64]; R(i,64)t[0][i]=16*(i&3)+(i>>2),t[1][i]=8*(7-i%8)+i/8,t[2][i]=i/2+64*(i&1),t[3][i]=t[2][i]^32; pa=_mm512_loadu_si512(t[0]);pm=_mm512_loadu_si512(t[1]);i0=_mm512_loadu_si512(t[2]);i1=_mm512_loadu_si512(t[3]);
 R(h,2*r->beta){V a[16],b[16]; R(j,64)((F*)a)[j]=mm_(k,k->g.b[j&31],k->g.c[h/2*4+j/32*2+h%2]); U R(s,4){U R(i,8)b[2*i]=_mm512_unpacklo_epi8(a[i],a[i+8]),b[2*i+1]=_mm512_unpackhi_epi8(a[i],a[i+8]); memcpy(a,b,1024);} R(i,16)y[16*h+i]=_mm512_permutexvar_epi8(pa,a[i]);}
 R(i,4)t64v(k->A+64*i); R(q,TQ){V M[8]; R(i,8)M[i]=_mm512_permutexvar_epi8(pm,((V*)&k->A[i%4*64+q%64].h[q/64])[i/4]); const u64*m=(u64*)M; R(h,r->beta){V l={0},u={0},*x=y+32*h;
#define AF(x,i) _mm512_gf2p8affine_epi64_epi8(x,_mm512_set1_epi64(m[i]),0)
   U for(int p=0;p<32;p+=2)l=_mm512_ternarylogic_epi64(l,AF(x[p],p),AF(x[p+1],p+1),0x96),u=_mm512_ternarylogic_epi64(u,AF(x[p],32+p),AF(x[p+1],33+p),0x96); u16*d=Rr+RS*(h+1)+64*q; _mm512_storeu_si512(d,_mm512_permutex2var_epi8(l,i0,u)); _mm512_storeu_si512(d+32,_mm512_permutex2var_epi8(l,i1,u));}}
#else
 nib(k->A,64,k->t); R(h,r->beta){R(j,64){memset(k->o+j,0,sizeof c); R(s,2){F y=mm_(k,k->g.b[j&31],k->g.c[4*h+j/32*2+s]); lk(k->t+32*s,y[0],16,k->o+j); lk(k->t+32*s+16,y[1],16,k->o+j);}} emit(k->o,Rr+RS*(h+1));}
#endif
}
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
I void fold(Y4(*t)[256],const BV*a,Y4*o){W2 w={0}; R(u,16){const u8*x=(u8*)a+8*u; Y4 s={0},v={0}; U R(i,8)s^=t[i][x[i]],v^=t[8+i][x[128+i]]; if(NH>2)U R(i,8)v^=t[16+i][x[256+i]]; s^=v; mac2(&w,pw_img+u,&s);} red2(w,o);}
F pw_cols(const Rec*r,const F*fb,const F*fq,const F*fs){if(!z0(fs[63]^O))return pw_cols_slow(r,fb,fq,fs); Wk*k=prep(r); Y4(*t)[256]=(void*)k->t,G3[128]={0},X[264],Qt[136],e; F G2[128]={0},sq_=Z,sm=Z; W s={Z,Z,Z},u=s,v=s;
 R(i,8*NH){t[i][0]=(Y4){0}; R(b,8){int q=8*i+b; F f=q<TQ?fq[q]:Z,y=mul(f,phb(k->mq[q])),x=mul(y,phb(1^pw_wb[r->x[q]>>2])); sq_^=f; sm^=y; e=(Y4){x[0],x[1],y[0],y[1]}; R(j,1<<b)t[i][(1<<b)+j]=t[i][j]^e;}}
 R(i,32)R(h,2)for(u64 x=k->g.b[i][h];x;x&=x-1)G2[64*h+__builtin_ctzll(x)]^=fs[32+i]; R(c,4*r->beta){F y=c&2?fb[c/4+1]:mul(fb[c/4+1],fs[31]),*g=(F*)G3+c%2; R(h,2)for(u64 x=k->g.c[c][h];x;x&=x-1)g[128*h+2*__builtin_ctzll(x)]^=y;}
 kar(G2,G3,128,X); memset(X+256,0,256); memset(Qt,0,256); memcpy(Qt+8,X+128,4096); bp(k->mu,X+256,Qt+8,1); bp(k->m,Qt+8,X,0);
 R(i,128){fold(t,k->A+i,&e); mac(&s,(F){e[0],e[1]},((F*)X)[2*i]); mac(&s,(F){e[2],e[3]},((F*)X)[2*i+1]);} for(int j=16;j<37;j++){fold(t,k->o+j,&e); mac(&u,(F){e[2],e[3]},fs[j]);} mac(&u,sm,fs[37]); mac(&s,red(u),fb[0]);
 R(h,r->beta+1){W w={Z,Z,Z}; R(j,64)mac(&w,fs[j],aw(r,h,j)); mac(&v,red(w),fb[h]);} return mul(red(v),sq_)^mul(red(s),pw_kap);}
