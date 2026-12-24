// 8 field elements in split form
typedef struct{V l,h;}E; typedef struct{V l0,l1,h0,h1,m0,m1;}Ac;
#define CL _mm512_clmulepi64_epi128
#define ZE _mm512_setzero_si512()
#define UL _mm512_unpacklo_epi64
#define UH _mm512_unpackhi_epi64
#define AF(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define U_ _Pragma("GCC unroll 32")
AI E ex(E a,E b){return (E){vx(a.l,b.l),vx(a.h,b.h)};} AI E ex3(E a,E b,E c){return (E){vx3(a.l,b.l,c.l),vx3(a.h,b.h,c.h)};}
AI E eb(F a){return (E){_mm512_set1_epi64(a[0]),_mm512_set1_epi64(a[1])};}
#define E0 ((E){ZE,ZE})
#define A0 ((Ac){ZE,ZE,ZE,ZE,ZE,ZE})
AI void mac(Ac*c,E a,E b){V x=vx(a.l,a.h),y=vx(b.l,b.h); c->l0=vx(c->l0,CL(a.l,b.l,0));c->l1=vx(c->l1,CL(a.l,b.l,0x11));c->h0=vx(c->h0,CL(a.h,b.h,0));c->h1=vx(c->h1,CL(a.h,b.h,0x11));c->m0=vx(c->m0,CL(x,y,0));c->m1=vx(c->m1,CL(x,y,0x11));}
AI E red(Ac c){V m0=vx3(c.m0,c.l0,c.h0),m1=vx3(c.m1,c.l1,c.h1),w3=UH(c.h0,c.h1),w2=vx3(vx3(UL(c.h0,c.h1),UH(m0,m1),_mm512_srli_epi64(w3,63)),_mm512_srli_epi64(w3,62),_mm512_srli_epi64(w3,57));
 return (E){vx3(vx3(UL(c.l0,c.l1),w2,_mm512_slli_epi64(w2,1)),_mm512_slli_epi64(w2,2),_mm512_slli_epi64(w2,7)),vx3(vx3(UH(c.l0,c.l1),UL(m0,m1),w3),vx(_mm512_shldi_epi64(w3,w2,1),_mm512_shldi_epi64(w3,w2,2)),_mm512_shldi_epi64(w3,w2,7))};}
AI E em(E a,E b){V x=vx(a.l,a.h),y=vx(b.l,b.h); return red((Ac){CL(a.l,b.l,0),CL(a.l,b.l,0x11),CL(a.h,b.h,0),CL(a.h,b.h,0x11),CL(x,y,0),CL(x,y,0x11)});}
AI E et(E a){V t=_mm512_and_si512(_mm512_srai_epi64(a.h,63),_mm512_set1_epi64(0x87)); return (E){vx(_mm512_slli_epi64(a.l,1),t),_mm512_shldi_epi64(a.h,a.l,1)};}
typedef struct{V l,h,m;}A3; // sum over all lanes
AI void mc3(A3*c,E a,E b){V x=vx(a.l,a.h),y=vx(b.l,b.h); c->l=vx3(c->l,CL(a.l,b.l,0),CL(a.l,b.l,0x11));c->h=vx3(c->h,CL(a.h,b.h,0),CL(a.h,b.h,0x11));c->m=vx3(c->m,CL(x,y,0),CL(x,y,0x11));}
static F rd3(A3 c){F l=vh(c.l),h=vh(c.h),m=fx(vh(c.m),fx(l,h)); return fred(fx(l,_mm_slli_si128(m,8)),fx(h,_mm_srli_si128(m,8)));}
AI F eg(const E*a,int i){return _mm_set_epi64x(((u64*)&a->h)[i],((u64*)&a->l)[i]);} AI void ep(E*a,int i,F x){((u64*)&a->l)[i]=x[0];((u64*)&a->h)[i]=x[1];}
static F eh(E a){F l=vh(a.l),h=vh(a.h); return _mm_set_epi64x(h[0]^h[1],l[0]^l[1]);}
static E einv(E a){F t[8]; for(int i=0;i<8;i++)t[i]=eg(&a,i); F p[8],c=F1; for(int i=0;i<8;i++){p[i]=c;c=fm(c,t[i]);} c=finv(c); for(int i=7;i>=0;i--){ep(&a,i,fm(c,p[i])); c=fm(c,t[i]);} return a;}
AI void t8(V*a){V b[8]; U_ for(int i=0;i<4;i++)b[2*i]=UL(a[2*i],a[2*i+1]),b[2*i+1]=UH(a[2*i],a[2*i+1]);
 U_ for(int j=0;j<2;j++){V p=_mm512_shuffle_i64x2(b[j],b[2+j],0x88),q=_mm512_shuffle_i64x2(b[j],b[2+j],0xdd),r=_mm512_shuffle_i64x2(b[4+j],b[6+j],0x88),s=_mm512_shuffle_i64x2(b[4+j],b[6+j],0xdd);
  a[j]=_mm512_shuffle_i64x2(p,r,0x88);a[2+j]=_mm512_shuffle_i64x2(q,s,0x88);a[4+j]=_mm512_shuffle_i64x2(p,r,0xdd);a[6+j]=_mm512_shuffle_i64x2(q,s,0xdd);}}
static V PM;
#define PB(x) _mm512_permutexvar_epi8(PM,x)
static u64 mbyte(const F*col,int o){u8 c[8]; for(int k=0;k<8;k++)c[k]=((u8*)(col+k))[o]; return mat_cols(c);}
static void mk_acc(V*M,const F*col){for(int o=0;o<16;o++)for(int b=0;b<8;b++)((u64*)(M+o))[b]=mbyte(col+8*b,o);}       // 64 images -> 16 planes
static void mk_ap(V*M,const F*col){for(int h=0;h<2;h++)for(int s=0;s<8;s++)for(int o=0;o<2;o++)for(int q=0;q<8;q++)((u64*)(M+16*h+2*s+o))[q]=mbyte(col+64*h+8*((q+s)&7),8*o+q);}
#define RS(s) {V u=s?_mm512_alignr_epi64(x,x,s):x,w=s?_mm512_alignr_epi64(y,y,s):y; l=vx3(l,AF(u,M[2*s]),AF(w,M[16+2*s])); h=vx3(h,AF(u,M[2*s+1]),AF(w,M[17+2*s]));}
AI E ap(E a,const V*M){V x=PB(a.l),y=PB(a.h),l=ZE,h=ZE; RS(0)RS(1)RS(2)RS(3)RS(4)RS(5)RS(6)RS(7) return (E){PB(l),PB(h)};}
static void eqt(const F*r,int n,F*o){o[0]=F1; for(int t=0;t<n;t++)for(int i=(1<<t)-1;i>=0;i--){F x=fm(o[i],r[t]); o[2*i]=fx(o[i],x); o[2*i+1]=x;}}
