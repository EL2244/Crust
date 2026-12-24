// tables and the clear product.  entry(row, 32 tile + c) = base[ro[row] + co[tile] + c], centred residues mod PP (dense tiles or Toeplitz windows alike)
#include "arith.h"
#define PP 61441
typedef struct{const i16*base;const i64*ro,*co;int rows,tiles;}Lin; // clients need rows, tiles only
IL i16 cen(u32 x){return x>PP/2?(int)x-PP:x;}
IL u16 mp(i64 x){x%=PP;return x<0?x+PP:x;}
static Lin dense(i16*d,int rows,int tiles){i64*ro=malloc(8L*rows),*co=malloc(8L*tiles);for(int i=0;i<rows;i++)ro[i]=32L*i;for(int i=0;i<tiles;i++)co[i]=32L*rows*i;return(Lin){d,ro,co,rows,tiles};} // layout [tile][row][32]
#define RC 1024
#define KR(n) static void kr##n(const i16*d,const i64*ro,int r,const i64*x,i64*const*Y,long o){__m512i A[4*n];for(int l=0;l<n;l++)for(int m=0;m<4;m++)A[4*l+m]=_mm512_setzero_si512();\
 for(int i=0;i<r;i++){const i16*p=d+ro[i];_mm_prefetch((char*)(d+ro[i+16<r?i+16:i]),_MM_HINT_T0);__m512i d0=_mm512_cvtepi16_epi64(_mm_loadu_si128((void*)p)),d1=_mm512_cvtepi16_epi64(_mm_loadu_si128((void*)(p+8))),d2=_mm512_cvtepi16_epi64(_mm_loadu_si128((void*)(p+16))),d3=_mm512_cvtepi16_epi64(_mm_loadu_si128((void*)(p+24)));\
  _Pragma("unroll") for(int l=0;l<n;l++){__m512i y=_mm512_set1_epi64(x[6*i+l]);A[4*l]=_mm512_madd52lo_epu64(A[4*l],d0,y);A[4*l+1]=_mm512_madd52lo_epu64(A[4*l+1],d1,y);A[4*l+2]=_mm512_madd52lo_epu64(A[4*l+2],d2,y);A[4*l+3]=_mm512_madd52lo_epu64(A[4*l+3],d3,y);}}\
 for(int l=0;l<n;l++)for(int m=0;m<4;m++)_mm512_storeu_si512(Y[l]+o+8*m,_mm512_add_epi64(_mm512_loadu_si512(Y[l]+o+8*m),_mm512_srai_epi64(_mm512_slli_epi64(A[4*l+m],12),12)));}
KR(1)KR(2)KR(3)KR(4)KR(5)KR(6)
static struct{const Lin*L;int nv,s;i64*x,**Y;}MJ;
static void mj(void*_,int j){static void(*K[])(const i16*,const i64*,int,const i64*,i64*const*,long)={0,kr1,kr2,kr3,kr4,kr5,kr6};const Lin*L=MJ.L;int G=(MJ.nv+5)/6,t1=(j+1)*MJ.s<L->tiles?(j+1)*MJ.s:L->tiles;
 for(int r=0;r<L->rows;r+=RC)for(int t=j*MJ.s;t<t1;t++)for(int g=0;g<G;g++){int n=MJ.nv-6*g;K[n>6?6:n](L->base+L->co[t],L->ro+r,L->rows-r<RC?L->rows-r:RC,MJ.x+((long)g*L->rows+r)*6,MJ.Y+6*g,32L*t);}}
// Y[v][col] = sum_row entry x[v][row], exact while each 1,024 rows sum below 2^51
static void mulv(const Lin*L,const i32*const*x,int nv,i64**Y,int th){int G=(nv+5)/6;i64*z=al(48L*G*L->rows+64);for(int v=0;v<nv;v++){for(int i=0;i<L->rows;i++)z[((long)(v/6)*L->rows+i)*6+v%6]=x[v][i];memset(Y[v],0,256L*L->tiles);}
 MJ.L=L;MJ.nv=nv;MJ.x=z;MJ.Y=Y;MJ.s=(L->tiles+th-1)/th;pfor(th,(L->tiles+MJ.s-1)/MJ.s,mj,0);free(z);}
// out[v][col] = table times v[v] mod PP; residues in [0, PP)
static void lin(const Lin*L,const u16*const*v,int nv,u16**out,int th){i32*x[nv];i64*Y[nv];for(int j=0;j<nv;j++){x[j]=al(4L*L->rows);Y[j]=al(256L*L->tiles);for(int i=0;i<L->rows;i++)x[j][i]=cen(v[j][i]);}
 mulv(L,(const i32*const*)x,nv,Y,th);for(int j=0;j<nv;j++){for(long c=0;c<32L*L->tiles;c++)out[j][c]=mp(Y[j][c]);free(x[j]);free(Y[j]);}}
static void unip(u16*o,long n,const u32*k,u32 t0,u32 t1){u16 b[4096];for(u32 c=0;n;c++){xof(b,8192,k,t0,t1,c);for(int i=0;i<4096&&n;i++)if(b[i]<PP)*o++=b[i],n--;}} // uniform residues
