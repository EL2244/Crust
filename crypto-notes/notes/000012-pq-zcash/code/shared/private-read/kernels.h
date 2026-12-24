// the two server products, mod 2^32.  A block has 2048 columns.  Tile = [kb][32][KB][256 B]: 64 columns x (4 byte rows | 2 16-bit rows)
#define KB 64
static __thread u32 TM=~0u; // tiles in use
IL size_t dof(size_t r,int c){return ((((r/4/KB)*32+c/64)*KB+r/4%KB)*64+c%64)*4+(r&3);}      // byte (row, column)
IL size_t uof(size_t r,int c){return (((r/2/KB)*32+c/64)*KB+r/2%KB)*64+c%64;}                  // dword (row pair, column)
typedef struct{int G,C;size_t nq;i32*q;short*cl,*sh;}Co; // cohort: G groups of 6 limb rows; q[kb][G][KB][6 (AVX2 bytes: 12)]
#if VL==8
#define QW 6
#else
#define QW 12
#endif
static Co cohort(const u32*const*v,int C,size_t rows,int w16,int bits){ // v[c][row] in Z_2^32
 int nl=w16||VL==4?2:bits<=24?3:4,lb=nl==2?16:8,l0=nl==3,G=(C*nl+5)/6,per=w16?2:4,qw=w16?6:QW;Co o={G,C,rows/per};
 o.q=al(o.nq*G*qw*4);memset(o.q,0,o.nq*G*qw*4);o.cl=calloc(6*G,2);o.sh=calloc(6*G,2);
 for(int c=0;c<C;c++){for(int l=0;l<nl;l++)o.cl[c*nl+l]=c,o.sh[c*nl+l]=lb*(l+l0);
  u32 of=lb==8?0x00808080u:0x8000u;
  for(size_t i=0;i<o.nq;i++){const u32*x=v[c]+i*per;i32*b=o.q+((i/KB*G)*KB+i%KB)*qw;
   if(lb==8){__m128i y=_mm_xor_si128(_mm_add_epi32(_mm_loadu_si128((void*)x),_mm_set1_epi32(of)),_mm_set1_epi32(of));y=_mm_shuffle_epi8(y,_mm_setr_epi8(0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15));i32 t[4];_mm_storeu_si128((void*)t,y);
    for(int l=0;l<nl;l++){int s=c*nl+l;b[(size_t)(s/6)*KB*qw+s%6]=t[l+l0];}}
   else for(int l=0;l<2;l++){int s=c*2+l;i32*d=b+(size_t)(s/6)*KB*qw;
#define LM(z) ((((z)+of^of)>>16*l)&65535)
    if(w16)d[s%6]=LM(x[0])|LM(x[1])<<16;else d[s%6*2]=LM(x[0])|LM(x[2])<<16,d[s%6*2+1]=LM(x[1])|LM(x[3])<<16;}}}
 return o;}
static void cofree(Co*o){free(o->q);free(o->cl);free(o->sh);}
#if VL==8
#define KER(name,OP) static void name(const u8*D,const Co*o,u32*Y){int G=o->G;for(size_t k=0;k<o->nq/KB;k++)for(int b=0;b<32;b++)if(TM>>b&1){int nx=1+__builtin_ctzll(((u64)TM<<32|TM)>>b+1);const __m512i*d=(const __m512i*)D+(k*32+b)*KB*4;\
 for(int g=0;g<G;g++){const i32*q=o->q+(k*G+g)*KB*6;__m512i A[24];for(int i=0;i<24;i++)A[i]=_mm512_setzero_si512();\
  for(int i=0;i<KB;i++){__m512i d0=d[4*i],d1=d[4*i+1],d2=d[4*i+2],d3=d[4*i+3];if(g<4){if(G<4){if(!g)for(int m=0;m<4;m++)_mm_prefetch((char*)(d+4*(nx*KB+i)+m),_MM_HINT_T1);}else _mm_prefetch((char*)(d+4*(nx*KB+i)+g),_MM_HINT_T1);}\
   _Pragma("unroll") for(int l=0;l<6;l++){__m512i x=_mm512_set1_epi32(q[6*i+l]);A[4*l]=OP(A[4*l],d0,x);A[4*l+1]=OP(A[4*l+1],d1,x);A[4*l+2]=OP(A[4*l+2],d2,x);A[4*l+3]=OP(A[4*l+3],d3,x);}}\
  _Pragma("unroll") for(int l=0;l<6;l++){__m512i*y=(__m512i*)(Y+(size_t)o->cl[6*g+l]*N+b*64);__m128i s=_mm_cvtsi32_si128(o->sh[6*g+l]);for(int m=0;m<4;m++)y[m]=_mm512_add_epi32(y[m],_mm512_sll_epi32(A[4*l+m],s));}}}}
KER(scan,_mm512_dpbusd_epi32) KER(packk,_mm512_dpwssd_epi32)
#else
#define AD _mm256_add_epi32
#define MA _mm256_madd_epi16
static void scan(const u8*D,const Co*o,u32*Y){int G=o->G;__m256i M=_mm256_set1_epi32(0x00ff00ff);for(size_t k=0;k<o->nq/KB;k++)for(int b=0;b<32;b++)if(TM>>b&1){int nx=1+__builtin_ctzll(((u64)TM<<32|TM)>>b+1);const __m256i*d=(const __m256i*)D+(k*32+b)*KB*8;
 for(int g=0;g<G;g++)for(int h=0;h<2;h++)for(int p=0;p<4;p++){const i32*q=o->q+(k*G+g)*KB*12+6*h;__m256i A[6];for(int i=0;i<6;i++)A[i]=_mm256_setzero_si256();
  for(int i=0;i<KB;i++){__m256i u=d[8*i+2*p],v=d[8*i+2*p+1],ue=u&M,uo=_mm256_srli_epi16(u,8),ve=v&M,vo=_mm256_srli_epi16(v,8);if(!g&&!h)_mm_prefetch((char*)(d+8*(nx*KB+i)+2*p),_MM_HINT_T1);
   _Pragma("unroll") for(int l=0;l<3;l++){__m256i x=_mm256_set1_epi32(q[12*i+2*l]),z=_mm256_set1_epi32(q[12*i+2*l+1]);A[2*l]=AD(A[2*l],AD(MA(ue,x),MA(uo,z)));A[2*l+1]=AD(A[2*l+1],AD(MA(ve,x),MA(vo,z)));}}
  for(int l=0;l<3;l++){int s=6*g+3*h+l;__m256i*y=(__m256i*)(Y+(size_t)o->cl[s]*N+b*64+16*p);__m128i t=_mm_cvtsi32_si128(o->sh[s]);y[0]=AD(y[0],_mm256_sll_epi32(A[2*l],t));y[1]=AD(y[1],_mm256_sll_epi32(A[2*l+1],t));}}}}
static void packk(const u8*D,const Co*o,u32*Y){int G=o->G;for(size_t k=0;k<o->nq/KB;k++)for(int b=0;b<32;b++)if(TM>>b&1){int nx=1+__builtin_ctzll(((u64)TM<<32|TM)>>b+1);const __m256i*d=(const __m256i*)D+(k*32+b)*KB*8;
 for(int g=0;g<G;g++)for(int p=0;p<4;p++){const i32*q=o->q+(k*G+g)*KB*6;__m256i A[12];for(int i=0;i<12;i++)A[i]=_mm256_setzero_si256();
  for(int i=0;i<KB;i++){__m256i u=d[8*i+2*p],v=d[8*i+2*p+1];if(!g)_mm_prefetch((char*)(d+8*(nx*KB+i)+2*p),_MM_HINT_T1);
   _Pragma("unroll") for(int l=0;l<6;l++){__m256i x=_mm256_set1_epi32(q[6*i+l]);A[2*l]=AD(A[2*l],MA(u,x));A[2*l+1]=AD(A[2*l+1],MA(v,x));}}
  for(int l=0;l<6;l++){int s=6*g+l;__m256i*y=(__m256i*)(Y+(size_t)o->cl[s]*N+b*64+16*p);__m128i t=_mm_cvtsi32_si128(o->sh[s]);y[0]=AD(y[0],_mm256_sll_epi32(A[2*l],t));y[1]=AD(y[1],_mm256_sll_epi32(A[2*l+1],t));}}}}
#endif
