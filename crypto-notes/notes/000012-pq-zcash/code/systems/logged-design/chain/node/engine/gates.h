// gates.h: gates, formats
#include "field.h"
#include "oracle.h"
// ---- gates on one byte plane
AI V rz(V a,int r){return r&63?_mm512_permutexvar_epi8(ROT[r&63],a):a;}
AI void lin(const V*A,long s,V*B,long t){V C[5]; UN for(int x=0;x<5;x++)C[x]=vx3(vx3(A[x*s],A[(x+5)*s],A[(x+10)*s]),A[(x+15)*s],A[(x+20)*s]);
 UN for(int x=0;x<5;x++){V D=vx(rz(C[(x+1)%5],1),C[(x+4)%5]); UN for(int y=0;y<5;y++)B[PIx(x,y)*t]=rz(vx(A[(x+5*y)*s],D),RHO[x+5*y]);}}
static void sks(K r,K*s,int n){s[0]=r; for(int i=1;i<n;i++)s[i]=kx(sm(s[i-1],s[i-1]),s[i-1]);}
static void lag(const K*s,int m,int base,KV*o){KV t,u; for(int i=0;i<m;i++){u8 lo[64],hi[64]; for(int a=0;a<64;a++){u16 w=WB[(base+a)>>i]^1; lo[a]=w;hi[a]=w>>8;} kb(s[i],&t); t.p[0]=vx(t.p[0],VL(lo)); t.p[1]=vx(t.p[1],VL(hi)); if(i){u=*o; km(&u,&t,o);}else *o=t;}} // L_0(r+w_(base+a))
static void xten(const K*s,int m,KV*o){KV t,u; static const u64 mk[6]={0xaaaaaaaaaaaaaaaaULL,0xccccccccccccccccULL,0xf0f0f0f0f0f0f0f0ULL,0xff00ff00ff00ff00ULL,0xffff0000ffff0000ULL,0xffffffff00000000ULL};
 for(int i=0;i<m;i++){kb(s[i],&t); for(int p=0;p<16;p++)t.p[p]=_mm512_mask_mov_epi8(p?ZV:_mm512_set1_epi8(1),mk[i],t.p[p]); if(i){u=*o; km(&u,&t,o);}else *o=t;}} // X_a(r), a<64
static void xgen(const K*s,int n,KV*o){K a[64]; a[0]=K1; for(int i=0;i<3;i++)for(int j=0;j<1<<i;j++)a[j+(1<<i)]=j?sm(a[j],s[i]):s[i],a[8*(j+(1<<i))]=j?sm(a[8*j],s[3+i]):s[3+i]; KV x,y,z; aos2kv(a,&x); V i7=_mm512_set1_epi64(0x0706050403020100ULL); for(int p=0;p<16;p++)y.p[p]=_mm512_permutexvar_epi8(i7,x.p[p]),z.p[p]=_mm512_shuffle_epi8(x.p[p],_mm512_set4_epi32(0x08080808,0x08080808,0,0)); km(&y,&z,o);
 for(int i=0;1<<i<n;i++){SE e; sex(s[6+i],&e); for(int j=0;j<1<<i&&j+(1<<i)<n;j++)kse(o+j,&e,o+j+(1<<i));}}
static void xhi(const K*s,int n,K c,K*o){o[0]=c; for(int i=0;1<<i<n;i++)for(int j=0;j<1<<i&&j+(1<<i)<n;j++)o[j+(1<<i)]=sm(o[j],s[i]);}
static void xall(K r,int n,KV*o){K s[11]; sks(r,s,11); xgen(s,n,o);}
static void pws(K t,int n,KV*o){K s[11]; s[0]=t; for(int i=1;i<11;i++)s[i]=sm(s[i-1],s[i-1]); xgen(s,n,o);}
AI V bits(u64 m){return _mm512_maskz_set1_epi8(m,1);} AI V pb(V i,V a){return _mm512_permutexvar_epi8(i,a);} AI V pz(u64 m,V i,V a){return _mm512_maskz_permutexvar_epi8(m,i,a);} AI V p2(V a,V i,V b){return _mm512_permutex2var_epi8(a,i,b);}
AI void kpz(const KV*a,u64 m,V i,KV*o){UN for(int p=0;p<16;p++)o->p[p]=pz(m,i,a->p[p]);} AI void kmz(const KV*a,u64 m,KV*o){UN for(int p=0;p<16;p++)o->p[p]=_mm512_maskz_mov_epi8(m,a->p[p]);}
AI int knz(const KV*a){V x=ZV; UN for(int p=0;p<16;p++)x=_mm512_or_si512(x,a->p[p]); return _mm512_test_epi64_mask(x,x);}
AI K kg(K a,u8 c){return _mm_gf2p8mul_epi8(a,_mm_set1_epi8(c));} AI K k64(u64 a){return _mm_cvtsi64_si128(a);} AI K tau(int p){return p<8?k64(1ULL<<8*p):_mm_set_epi64x(1ULL<<8*(p-8),0);}
AI K dotk(const KV*a,const KV*b,int n,long sb=16){KV s; if(n==1)km(a,b,&s); else dotv(a,b,n,&s,sb); return hs(&s);}
template<class F> static V mkv(F f){u8 t[64]; for(int i=0;i<64;i++)t[i]=f(i); return VL(t);}
static V PE,PO,IL,IH,MLo,MX,CI,RB[4][3],I8,I4,I9,I9H,IO_; static KV EP[2],EB,T8,T4,EPC[16][2],EPF[2][64];
#define C8 _mm512_set1_epi64(0x8040201008040201ULL)
// natural bytes of 8 lanes: byte 8l+o = sum_u 2^u A[l][8o+u]
AI V pk8(const V*A){V t[8]; UN for(int i=0;i<8;i++)t[i]=gm(A[i],C8); UN for(int i=0;i<4;i++)t[i]=vx(_mm512_shldi_epi64(t[i+4],t[i],32),_mm512_mask_blend_epi32(0xaaaa,t[i],t[i+4]));
 UN for(int i=0;i<2;i++)t[i]=vx(_mm512_shldi_epi32(t[i+2],t[i],16),_mm512_mask_blend_epi16(0xaaaaaaaa,t[i],t[i+2])); return pb(PT,vx(_mm512_shldi_epi16(t[1],t[0],8),_mm512_mask_blend_epi8(0xaaaaaaaaaaaaaaaaULL,t[0],t[1])));}
AI void pack(const V*A,V*o){o[0]=pk8(A); o[1]=pk8(A+8); o[2]=pk8(A+17); V t=gm(A[16],C8); t=vx(t,_mm512_srli_epi64(t,32)); t=vx(t,_mm512_srli_epi64(t,16)); o[3]=vx(t,_mm512_srli_epi64(t,8));} // o[3]: bytes 8o valid
AI void linv(const V*B,long s,V*A){V P[5],C[5]; UN for(int x=0;x<5;x++)UN for(int y=0;y<5;y++)A[x+5*y]=rz(B[PIx(x,y)*s],64-RHO[x+5*y]);
 UN for(int x=0;x<5;x++)P[x]=vx3(vx3(A[x],A[x+5],A[x+10]),A[x+15],A[x+20]); UN for(int x=0;x<5;x++)C[x]=vx3(P[x],P[(x+2)%5],P[(x+3)%5]);
 UN for(int i=0;i<6;i++){V D[5]; UN for(int x=0;x<5;x++)D[x]=vx3(C[x],C[(x+5*16-(1<<i))%5],rz(C[(x+(1<<i))%5],1<<i)); UN for(int x=0;x<5;x++)C[x]=D[x];} UN for(int l=0;l<25;l++)A[l]=vx3(A[l],P[l%5],C[l%5]);}
#define N1(i) ((i)/5*5+((i)+1)%5)
#define N2_(i) ((i)/5*5+((i)+2)%5)
template<int PK=1> NI void fw8(const V*R x,V k0,V k1,V k2,V*R o){V A[25],B[25]; UN for(int i=0;i<25;i++)A[i]=x[i]; A[0]=vx(A[0],k0); lin(A,1,B,1); UN for(int i=0;i<25;i++)A[i]=vx3(B[i],B[N2_(i)],gm(B[N1(i)],B[N2_(i)])); A[0]=vx(A[0],k1);
 lin(A,1,B,1); UN for(int i=0;i<25;i++)A[i]=vx3(B[i],B[N2_(i)],gm(B[N1(i)],B[N2_(i)])); A[0]=vx(A[0],k2); if(PK)pack(A,o); else{UN for(int i=0;i<25;i++)o[i]=A[i];}}
template<int J=0> NI void bk8(const V*R y,V*R o,const V*R f=0){V X[25],A[25]; UN for(int r=0;r<25;r+=5){V c[5]; UN for(int i=0;i<5;i++)c[i]=vx3(y[r+i],y[N2_(r+i)],gm(y[N1(r+i)],y[N2_(r+i)])); UN for(int i=0;i<5;i++)X[r+i]=vx3(y[r+i],c[(i+2)%5],gm(y[N1(r+i)],c[(i+2)%5]));} linv(X,1,A); if(J){UN for(int i=0;i<25;i++)A[i]=vx(A[i],f[i]);} pack(A,o);}
AI V kc1(V x,int e){V r=ZV; UN for(int s=0;s<4;s++)r=_mm512_ternarylogic_epi64(r,RB[s][e],pb(_mm512_set1_epi8(s),x),0x78); return r;} // round constants from the phase entries
// ---- over K: x[0..24] state, x[25] = 4 phase entries, 16 hints. Symbols P: 0..63 | 64..71 | 72..135 | 136..143, gates from 144
#define NTY 1
enum{PX_=144,NX=98,P1_=PX_+NX,PU_,MS=PU_+NTY,KK=1640}; // PX_: first of the NX gates
#define ML25 0xffffffffffULL
#define MC25 0xf0000f
NI void kcs(const KQ*R x,KQ*R k){for(int p=0;p<16;p++){V s=x[25].p[p]; UN for(int e=0;e<3;e++)k[e].p[p]=kc1(s,e);}}
template<int F> NI void linK(const KQ*A,const KQ*k,KQ*B){for(int p=0;p<16;p++){V a[25]; UN for(int i=0;i<25;i++)a[i]=A[F?i:(i+25)%30].p[p]; a[0]=vx(a[0],k->p[p]); lin(a,1,B->p+p,17);}}
static char*pf_; static KQ GB_[30];
#define PF(n) if(pf_){for(int i_=0;i_<n;i_++)_mm_prefetch(pf_+64*i_,_MM_HINT_T1); pf_+=64*n;}
// the leaf's symbols: 0-3 LF, 4-10 Out, 11-14 X, 15-18 In, 19, 20 the two sums that s1, s2 multiply, 21 AN; gate 4y + k = sum_i tau_i y[16k + i]; gate 88 = s1 s2 (entries 1620, 1621), 89 = entries 1622 x 1623; hints 1604-1619 (weight sL4), 1624-1639 (sLP)
static int XY; static KV AN_,MN_[2]; /* XY: also form the gates, in place in GB_ */ AI V q4(const V*a,long s=1){return vx(vx3(a[0],af(a[s],MM[2]),af(a[2*s],MM[4])),af(a[3*s],MM[8]));} AI V q8(const V*a,long s=1){return vx(q4(a,s),af(q4(a+4*s,s),MM[16]));}
template<int F> AI void xy(const V*a,V*y,int e){if(F){y[68]=vx(a[0],af(a[1],MM[2])); y[85]=vx(af(a[2],MM[4]),af(a[3],MM[8])); y[102]=af(q4(a+4),MM[16]); y[119]=q8(a+8); y[136]=a[16]; y[153]=vx(q8(a+16),a[16]); y[170]=a[24]; V b[25]; lin(a,1,b,1); UN for(int g=0;g<3;g++)y[17*g]=q8(b+8*g); y[51]=b[24];}
 else{UN for(int g=0;g<3;g++)y[17*g]=q8(y+136*g,17); y[51]=y[408]; V b=q4(a+4),c=q4(a+8),p=vx(q4(a),af(b,MM[16])),q=vx(c,af(q4(a+12),MM[16])); y[68]=p;y[85]=q;y[102]=q8(a+16);y[119]=a[24]; y[136]=vx(p,q); y[153]=vx3(p,b,af(c,MM[16])); y[170]=AN_.p[e];}}
NI void anK(const KQ*R x){for(int u=0;u<8;u++)km((KV*)(x+u),(KV*)(x+8+u),(KV*)(GB_+u)); for(int p=0;p<16;p++)AN_.p[p]=q8(GB_->p+p,17); static const u8 Q[8]={1,4,16,64,0x1b,0x6c,0xab,0x9a}; KV a[2],q[2]; for(int p=0;p<32;p++){const V*y=x[p/16*8].p+p%16; a->p[p]=q8(y,17); V r=*y; UN for(int u=1;u<8;u++)r=vx(r,af(y[17*u],MM[Q[u]])); q->p[p]=r;} for(int g=0;g<2;g++)km(q+g,a+1-g,MN_+g),ka(MN_+g,a+g);} // 22, 23: x^2 y + x, x y^2 + y on bytes, gates 90-97
// sum_i tau_i y[16k + i] for 12 symbols at once, by four halvings; (symbol y, quarter k) lands in lane GL; symbol 11 is the capacity
template<int N> AI V hf(V a,V b,int h){if(N==16)return h?_mm512_unpackhi_epi64(a,b):_mm512_unpacklo_epi64(a,b); if(N==8)return (V)(h?_mm512_shuffle_ps((__m512)a,(__m512)b,0xdd):_mm512_shuffle_ps((__m512)a,(__m512)b,0x88));
 if(N==4)return h?_mm512_mask_blend_epi16(0xaaaaaaaa,_mm512_srli_epi32(a,16),b):_mm512_mask_blend_epi16(0xaaaaaaaa,a,_mm512_slli_epi32(b,16)); return h?_mm512_mask_blend_epi8(0xaaaaaaaaaaaaaaaaULL,_mm512_srli_epi16(a,8),b):_mm512_mask_blend_epi8(0xaaaaaaaaaaaaaaaaULL,a,_mm512_slli_epi16(b,8));}
template<int N> NI void mrg(KQ*a,const KQ*b){UN for(int c=0;c<16;c+=N){V h[N],t[N]; UN for(int i=0;i<N;i++)h[i]=hf<N>(a->p[c+i],b->p[c+i],1); mulb<N>(h,t); UN for(int i=0;i<N;i++)a->p[c+i]=vx(t[i],hf<N>(a->p[c+i],b->p[c+i],0));}}
constexpr int GL(int y,int k){return 16*k+8*(y>>1&1)+4*(y&1)+2*(y>>2&1)+(y>>3);}
template<int F,int X> NI void packX(KQ*B,const KQ*k,KV*R o){KV h,c,m,t; for(int p=0;p<16;p++){V a[25],r[4]; if(F){UN for(int i=0;i<25;i++)a[i]=B[(i+25)%30].p[p]; a[0]=vx(a[0],k->p[p]);}else linv(B->p+p,17,a); pack(a,r);
  o[0].p[p]=p2(r[0],PE,r[1]); h.p[p]=p2(r[0],PO,r[1]); c.p[p]=r[2]; o[1].p[p]=pz(15,MLo,r[3]); m.p[p]=pz(15,MLo,_mm512_bsrli_epi128(r[3],8)); if(X)xy<F>(a,B->p+p,p);}
 muly<2>(&h,&t); ka(o,&t); muly<2>(&m,&h); if(X){for(int i=0;i<12;i+=2)mrg<16>(B+i,i<10?B+i+1:(KQ*)&c); for(int i=0;i<12;i+=4)mrg<8>(B+i,B+i+2); mrg<4>(B,B+4); mrg<4>(B+8,B+8); mrg<2>(B,B+8); V i=_mm512_add_epi8(CI,_mm512_set1_epi8(GL(11,0))); UN for(int p=0;p<16;p++)o[1].p[p]=vx3(o[1].p[p],h.p[p],pz(0xf0,i,B->p[p])); return;}
 km(&c,&EB,&t); V s=h16(t.p); UN for(int p=0;p<16;p++)o[1].p[p]=vx3(o[1].p[p],h.p[p],pz(0xf0,_mm512_add_epi8(CI,_mm512_set1_epi8(p)),s));}
template<int F> AI void packK(KQ*B,const KQ*k,KV*o){if(XY)packX<F,1>(B,k,o); else packX<F,0>(B,k,o);}
AI void chiK(KQ*B){for(int r=0;r<25;r+=5)for(int i=0;i<5;i++){PF(10) kmuv(B[r+(i+1)%5].p,B[r+(i+2)%5].p,B[r+i].p,B[(r+25)%30+i].p);}}
NI void fwK(const KQ*R x,KV*R o){KQ*B=GB_,k[3]; kcs(x,k); linK<1>(x,k,B); chiK(B); linK<0>(B,k+1,B); chiK(B); packK<1>(B,k+2,o);}
NI void bkK(const KQ*R y,KV*R o){KQ*X=GB_,c; for(int r=0;r<25;r+=5)for(int i=0;i<5;i++){kmuv(y[r+(i+3)%5].p,y[r+(i+4)%5].p,y[r+(i+2)%5].p,c.p); kmuv(y[r+(i+1)%5].p,c.p,y[r+i].p,X[r+i].p);} packK<0>(X,0,o);
}
static void s2a(const KV*s,K*o){kv2aos(s,o);kv2aos(s+1,o+64);kv2aos(s+2,o+72);kv2aos(s+3,o+136);} // o[200]
static void a2s(const K*a,KV*s){KV t; aos2kv(a,s); aos2kv(a+64,&t); kmz(&t,255,s+1); aos2kv(a+72,s+2); aos2kv(a+136,&t); kmz(&t,255,s+3);}
static K GX[192]; static void sym(const KV*v,KV*s){static KQ x[26]; K g[64]; for(int i=0;i<26;i++)*(KV*)(x+i)=v[i]; XY=1; for(int h=0;h<2;h++){if(h)anK(x),bkK(x,s+2); else fwK(x,s); kv2aos((KV*)GB_,g); for(int i=0;i<44;i++)GX[44*h+i]=g[GL(i/4,i&3)];} XY=0; for(int h=0;h<2;h++){KV t; km(MN_+h,&EB,&t); VS(GX+90+4*h,h16(t.p));} K a=kget(v+25,20),b=kget(v+25,21); for(int i=0;i<8;i++)GX[76+i]=sm(GX[76+i],i<4?a:b); GX[88]=sm(a,b); GX[89]=sm(kget(v+25,22),kget(v+25,23));}
static K gxd(const K*w){KV a[3],b[3]; int n=(NX+63)/64; for(int h=0;h<n;h++)aos2kv(w+64*h,a+h),aos2kv(GX+64*h,b+h); return dotk(a,b,n);} // after sym
typedef unsigned __int128 u128;
NI void lm_inv(const K*col,K*inv){KV a[4]; aos2kv(col,a); aos2kv(col+64,a+2); a[1]=EP[0]; a[3]=EP[1]; V*x=a->p,*y=a[2].p,rv=_mm512_set1_epi64(0x0102040810204080ULL); alignas(64) u8 pv[128]; u64 f0=~0ULL,f1=~0ULL;
 for(int p=0;p<16;p++){V u=x[p],v=y[p],c=ZV,d=ZV; u64 ix=0; for(int i=0;i<8;i++){V b=_mm512_set1_epi8(1<<i); u64 m=_mm512_test_epi8_mask(u,b),n=_mm512_test_epi8_mask(v,b); int k=m&f0?__builtin_ctzll(m&f0):64+__builtin_ctzll(n&f1|1ULL<<63); u64 o=1ULL<<(k&63),o0=k<64?o:0,o1=o^o0; f0&=~o0;f1&=~o1; pv[8*p+i]=k; ix=ix<<8|k;
   V j=_mm512_set1_epi8(k),s=p2(u,j,v),t=vx(p2(c,j,d),b),M=_mm512_movm_epi8(m&~o0),N=_mm512_movm_epi8(n&~o1); u=_mm512_ternarylogic_epi64(u,M,s,0x78); v=_mm512_ternarylogic_epi64(v,N,s,0x78); c=_mm512_ternarylogic_epi64(c,M,t,0x78); d=_mm512_ternarylogic_epi64(d,N,t,0x78);}
  V j=_mm512_set1_epi64(ix); for(int q=p+1;q<32;q++){V m=GA(rv,p2(x[q],j,y[q])); x[q]=vx(x[q],GA(c,m)); y[q]=vx(y[q],GA(d,m));}}
 for(int h=0;h<2;h++){V j=VL(pv+64*h); for(int p=0;p<16;p++)x[p]=p2(x[16+p],j,y[16+p]); kv2aos(a,inv+64*h);}}
AI V mats(V c){return _mm512_shuffle_epi8(t8(c),_mm512_set4_epi32(0x08090a0b,0x0c0d0e0f,0x00010203,0x04050607));}
struct alignas(64) LM{u64 m[16][16];}; // F2-linear map K -> K from its 128 columns
static void lmk(const KV*X,LM*M){for(int p=0;p<16;p++)VS(M->m[p],mats(X[0].p[p])),VS(M->m[p]+8,mats(X[1].p[p]));}
NI void lmap(const LM*M,const KV*R y,KV*R o){V x[16]; UN for(int p=0;p<16;p++)x[p]=y->p[p]; for(int q=0;q<16;q++){V a=ZV; UN for(int p=0;p<16;p+=2)a=vx3(a,af(x[p],M->m[q][p]),af(x[p+1],M->m[q][p+1])); o->p[q]=a;}}
// o[k] += sum_i w_i bit_k(x_i), k<128
NI void bsum(const KV*x,const KV*w,KV*o){alignas(64) u64 m[16][8]; for(int p=0;p<16;p++)VS(m[p],mats(w->p[p])); for(int h=0;h<2;h++){V a[8],b[8]; UN for(int p=0;p<8;p++)a[p]=t8(x->p[8*h+p]); tq8(a,b); for(int q=0;q<16;q++){V s=o[h].p[q]; UN for(int i=0;i<8;i+=2)s=vx3(s,af(b[i],m[q][i]),af(b[i+1],m[q][i+1])); o[h].p[q]=s;}}}
NI void k4n(K*a,int m,int base,int inv){for(int j=0;j<m;j++){int k=inv?j:m-1-j; if(k<2){V sw=k?_mm512_set_epi64(3,2,1,0,7,6,5,4):_mm512_set_epi64(5,4,7,6,1,0,3,2); u8 hi=k?0xf0:0xcc; for(int s=0;s<(1<<m);s+=4){V x=VL(a+s),t=k?_mm512_set1_epi8(WB[(base+s)>>1]):_mm512_inserti64x4(_mm512_set1_epi8(WB[base+s]),_mm256_set1_epi8(WB[base+s+2]),1);
    if(inv)x=vx(x,_mm512_maskz_permutexvar_epi64(hi,sw,x)); x=vx(x,gm(t,_mm512_maskz_permutexvar_epi64(~hi,sw,x))); if(!inv)x=vx(x,_mm512_maskz_permutexvar_epi64(hi,sw,x)); VS(a+s,x);}}
  else for(int s=0;s<(1<<m);s+=2<<k){V t=_mm512_set1_epi8(WB[(base+s)>>k]); for(int i=s;i<s+(1<<k);i+=4){V x=VL(a+i),y=VL(a+i+(1<<k)); if(inv)y=vx(y,x); x=vx(x,gm(t,y)); if(!inv)y=vx(y,x); VS(a+i,x); VS(a+i+(1<<k),y);}}}}
static void ev256(const KV*c,KV*o){K a[256]; kv2aos(c,a); kv2aos(c+1,a+64); memcpy(a+128,a,2048); k4n(a,7,0,0); k4n(a+128,7,128,0); for(int i=0;i<4;i++)aos2kv(a+64*i,o+i);}
static void itft(K*a,int n,int base){int k=0; while((2<<k)<=n)k++; int h=1<<k; knb(a,k,base,1); if(n==h)return; K t[512]; memcpy(t,a,16*h); knb(t,k,base+h,0); for(int i=h;i<n;i++)a[i]=kx(a[i],t[i-h]); itft(a+h,n-h,base+h); for(int i=h;i<n;i++)a[i-h]=kx(a[i-h],kb16(a[i],WB[base>>k]));}
static void xb(int pos,int n,u16*X){X[0]=1; for(int i=0;(1<<i)<n;i++){u16 s=WB[pos>>i]; for(int j=0;j<(1<<i)&&(1<<i)+j<n;j++)X[(1<<i)+j]=b16(X[j],s);}}
static u8 TRB[65536]; static u64 TRM[2];
static void a_init(){f_init(); PE=mkv([](int i){return 2*i;}); PO=mkv([](int i){return 2*i+1;}); IL=mkv([](int i){return (i>>1)+64*(i&1);}); IH=mkv([](int i){return 32+(i>>1)+64*(i&1);}); MLo=mkv([](int i){return 16*i;}); MX=mkv([](int i){return (i&48)+8*(i&1);}); CI=mkv([](int i){return 16*(i-4);}); I9=mkv([](int i){return i/9;}); I9H=mkv([](int i){return i/9*8+i%9;}); IO_=mkv([](int i){return i;}); I8=mkv([](int i){return i>>3;}); I4=mkv([](int i){return i>>2;});
 for(int s=0;s<4;s++)for(int e=0;e<3;e++)RB[s][e]=_mm512_movm_epi8(RCi(3*s+e));
 for(int j=0;j<128;j++){u128 e=(u128)1<<j; K k; memcpy(&k,&e,16); kset(EP+(j>>6),j&63,k);} for(int z=0;z<64;z++)kset(&EB,z,tau(z&15)),kset(&T8,z,tau(2*(z&7))),kset(&T4,z,tau(2*(z&3)));
 for(int h=0;h<2;h++){EPC[0][h]=EP[h]; for(int j=1;j<16;j++)km(&EPC[j-1][h],&EPC[j-1][h],&EPC[j][h]); for(int a=0;a<64;a++)for(int z=0;z<64;z++)kset(&EPF[h][a],z,kget(&EPC[z&15][h],a));}
 for(int x=0;x<65536;x++){u16 s=0,y=x; for(int i=0;i<16;i++)s^=y,y=b16(y,y); TRB[x]=s;} for(int u=0;u<16;u++)TRM[u>>3]|=(u64)TRB[1<<u]<<(56+(u&7));
 for(int x=1;x<65536;x++){int m=0; for(int u=0;u<16;u++)m|=TRB[b16(x,1<<u)]<<u; if(!(m&(m-1)))DU[__builtin_ctz(m)]=x;}
 for(int k=0;k<4;k++){u8 c[8]; for(int u=0;u<8;u++)c[u]=DU[8*(k&1)+u]>>(8*(k>>1)); DM[k]=mcols(c);}}
