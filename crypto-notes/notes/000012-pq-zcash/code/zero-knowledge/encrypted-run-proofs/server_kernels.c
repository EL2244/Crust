// gcc -O3 -march=native server_kernels.c   (-DFOLDS=N and -DDEG=N set the number of monomial folds and the extension degree)
// Server kernels in cycles per word, and one product with key switch in cycles per coefficient
// (switch timed; four pointwise products a word at 0.8 cycles, an input, and the rescaling of two polynomials from the timed transforms).
#define W 16
#ifndef FOLDS
#define FOLDS 16 // monomial folds
#endif
#ifndef DEG
#define DEG 6 // degree of the extension field
#endif
#define main keyswitch_main
#include "../private-server-proving/keyswitch.c"
#undef main
typedef __m512i Z;
#define LD(p) _mm512_loadu_si512((void*)(p))
#define ST(p,x) _mm512_storeu_si512((void*)(p),x)
static double mono(int n,int G,int M,int32_t*src){int K=FOLDS;int32_t*ext=al((size_t)G*2*n*4+64),*lo=al((size_t)K*n*4),*hi=al((size_t)K*n*4);int*c=al(4*M*K);
 for(int i=0;i<M*K;i++)c[i]=rn()%(2*n);
 u64 t=BEST(3,({memset(lo,0,(size_t)K*n*4);memset(hi,0,(size_t)K*n*4);for(int i=0;i<M;i+=G){
  for(int g=0;g<G;g++)for(int k=0;k<n;k+=16){Z x=LD(src+(size_t)(i+g)*n+k);ST(ext+(size_t)g*2*n+n+k,x);ST(ext+(size_t)g*2*n+k,_mm512_sub_epi32(_mm512_setzero_si512(),x));}
  for(int j=0;j<K;j++){int32_t*p[16];Z m[16];for(int g=0;g<G;g++){int cc=c[(i+g)*K+j];p[g]=ext+(size_t)g*2*n+n-cc%n;m[g]=_mm512_set1_epi32(cc>=n?-1:0);}
   for(int k=0;k<n;k+=16){Z l=LD(lo+(size_t)j*n+k),h=LD(hi+(size_t)j*n+k);
    for(int g=0;g<G;g+=4){Z s=_mm512_add_epi32(_mm512_add_epi32(_mm512_xor_si512(LD(p[g]+k),m[g]),_mm512_xor_si512(LD(p[g+1]+k),m[g+1])),_mm512_add_epi32(_mm512_xor_si512(LD(p[g+2]+k),m[g+2]),_mm512_xor_si512(LD(p[g+3]+k),m[g+3])));
     l=_mm512_add_epi32(l,s);h=_mm512_add_epi32(h,_mm512_srai_epi32(s,16));}
    ST(lo+(size_t)j*n+k,l);ST(hi+(size_t)j*n+k,h);}}}}));
 int bad=0;for(int r=0;r<20;r++){int j=rn()%K,k=rn()%n;int64_t s=0;int neg=0;for(int i=0;i<M;i++){int cc=c[i*K+j],x=k-cc%n,sg=cc>=n?-1:1;neg+=cc>=n;if(x<0){x+=n;sg=-sg;}s+=sg*(int64_t)src[(size_t)i*n+x];}
  int64_t H=(int64_t)hi[(size_t)j*n+k]*65536;int64_t v=H+(u32)((u32)lo[(size_t)j*n+k]-(u32)H)+neg;if(v!=s)bad++;}
 if(bad){printf("MONO BAD %d\n",bad);exit(1);}free(ext);free(lo);free(hi);return (double)t/n/M;}
static __attribute__((noinline)) void vk(Z*pk,int32_t*s,int h,int32_t*o){Z a0=_mm512_setzero_si512(),a1=_mm512_setzero_si512(),a2=_mm512_setzero_si512(),a3=_mm512_setzero_si512(),a4=_mm512_setzero_si512(),a5=_mm512_setzero_si512(),a6=_mm512_setzero_si512(),a7=_mm512_setzero_si512(),a8=_mm512_setzero_si512(),a9=_mm512_setzero_si512(),a10=_mm512_setzero_si512(),a11=_mm512_setzero_si512(),a12=_mm512_setzero_si512(),a13=_mm512_setzero_si512(),a14=_mm512_setzero_si512(),a15=_mm512_setzero_si512(),a16=_mm512_setzero_si512(),a17=_mm512_setzero_si512(),a18=_mm512_setzero_si512(),a19=_mm512_setzero_si512(),a20=_mm512_setzero_si512(),a21=_mm512_setzero_si512(),a22=_mm512_setzero_si512(),a23=_mm512_setzero_si512();
 for(int i=0;i<h;i++){Z p0=pk[4*i],p1=pk[4*i+1],p2=pk[4*i+2],p3=pk[4*i+3],w;
 w=_mm512_set1_epi32(s[6*i+0]);__asm__("vpdpwssd %2,%1,%0":"+v"(a0):"v"(p0),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a1):"v"(p1),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a2):"v"(p2),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a3):"v"(p3),"v"(w));
 w=_mm512_set1_epi32(s[6*i+1]);__asm__("vpdpwssd %2,%1,%0":"+v"(a4):"v"(p0),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a5):"v"(p1),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a6):"v"(p2),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a7):"v"(p3),"v"(w));
 w=_mm512_set1_epi32(s[6*i+2]);__asm__("vpdpwssd %2,%1,%0":"+v"(a8):"v"(p0),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a9):"v"(p1),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a10):"v"(p2),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a11):"v"(p3),"v"(w));
 w=_mm512_set1_epi32(s[6*i+3]);__asm__("vpdpwssd %2,%1,%0":"+v"(a12):"v"(p0),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a13):"v"(p1),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a14):"v"(p2),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a15):"v"(p3),"v"(w));
 w=_mm512_set1_epi32(s[6*i+4]);__asm__("vpdpwssd %2,%1,%0":"+v"(a16):"v"(p0),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a17):"v"(p1),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a18):"v"(p2),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a19):"v"(p3),"v"(w));
 w=_mm512_set1_epi32(s[6*i+5]);__asm__("vpdpwssd %2,%1,%0":"+v"(a20):"v"(p0),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a21):"v"(p1),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a22):"v"(p2),"v"(w));__asm__("vpdpwssd %2,%1,%0":"+v"(a23):"v"(p3),"v"(w));
 }
 _mm512_stream_si512((void*)(o+0),a0);_mm512_stream_si512((void*)(o+16),a1);_mm512_stream_si512((void*)(o+32),a2);_mm512_stream_si512((void*)(o+48),a3);_mm512_stream_si512((void*)(o+64),a4);_mm512_stream_si512((void*)(o+80),a5);_mm512_stream_si512((void*)(o+96),a6);_mm512_stream_si512((void*)(o+112),a7);_mm512_stream_si512((void*)(o+128),a8);_mm512_stream_si512((void*)(o+144),a9);_mm512_stream_si512((void*)(o+160),a10);_mm512_stream_si512((void*)(o+176),a11);_mm512_stream_si512((void*)(o+192),a12);_mm512_stream_si512((void*)(o+208),a13);_mm512_stream_si512((void*)(o+224),a14);_mm512_stream_si512((void*)(o+240),a15);_mm512_stream_si512((void*)(o+256),a16);_mm512_stream_si512((void*)(o+272),a17);_mm512_stream_si512((void*)(o+288),a18);_mm512_stream_si512((void*)(o+304),a19);_mm512_stream_si512((void*)(o+320),a20);_mm512_stream_si512((void*)(o+336),a21);_mm512_stream_si512((void*)(o+352),a22);_mm512_stream_si512((void*)(o+368),a23);}
static double ternary(int n,int M,u32*src){int R=132;int32_t*sg=al(4*R*M/2),*out=al((size_t)R*n*8);Z*pk=al(64*4*M/2);
 for(int i=0;i<R*M/2;i++){int a=rn()&1?1:-1,b=rn()&1?1:-1;sg[i]=(a&0xffff)|(b*65536);}
 Z mk15=_mm512_set1_epi32(0x7fff),mh=_mm512_set1_epi32(0x7fff0000);
 u64 t=BEST(3,({for(int k=0;k<n;k+=32){for(int i=0;i<M/2;i++)for(int v=0;v<2;v++){Z a=LD(src+(size_t)(2*i)*(n+16)+k+16*v),b=LD(src+(size_t)(2*i+1)*(n+16)+k+16*v);_mm_prefetch((char*)(src+(size_t)(2*i)*(n+16)+k+16*v+32),_MM_HINT_T1);_mm_prefetch((char*)(src+(size_t)(2*i+1)*(n+16)+k+16*v+32),_MM_HINT_T1);
    pk[4*i+2*v]=_mm512_or_si512(_mm512_and_si512(a,mk15),_mm512_and_si512(_mm512_slli_epi32(b,16),mh));pk[4*i+2*v+1]=_mm512_or_si512(_mm512_srli_epi32(a,15),_mm512_and_si512(_mm512_slli_epi32(b,1),mh));}
   for(int r=0;r<R;r+=6)vk(pk,sg+r*(M/2),M/2,out+((size_t)(k/32)*R*4+r*4)*16);}}));
 int64_t s=0;for(int i=0;i<M;i++){int w=sg[6*(i/2)];s+=(int64_t)(int16_t)(i&1?w>>16:w)*src[(size_t)i*(n+16)];}
 if(s!=out[0]+(int64_t)out[16]*32768){printf("ternary rows BAD\n");exit(1);}free(sg);free(out);free(pk);return (double)t/n/M*128/132;}
static double foldE(int n,int M,u32*src,P*p,int deg2){u32*acc=al(4*n*DEG),*w=al(4*M*DEG);for(int i=0;i<DEG*M;i++)w[i]=rn()%p->q;V q=bc(p->q),qn=bc(-p->qinv),q2=q+q;int st=deg2?2:1,MM=M/st;
 u64 t=BEST(3,({for(int i=0;i<MM;i+=8)for(int j=0;j<n/16;j++){V64 e[DEG]={0},o[DEG]={0};
   for(int g=0;g<8;g++){V x=*(V*)(src+(size_t)(i+g)*st*(n+16)+16*j);if(deg2){V y=*(V*)(src+((size_t)(i+g)*2+1)*(n+16)+16*j);x=mred(MUL(x,y),MUL((V64)x>>32,(V64)y>>32),q,qn);x=MIN(x,x-q);}V64 xh=(V64)x>>32;
_Pragma("GCC unroll 8")
    for(int c=0;c<DEG;c++){V ww=bc(w[(i+g)*DEG+c]);e[c]+=MUL(x,ww);o[c]+=MUL(xh,ww);}}
   for(int c=0;c<DEG;c++){V u=mred(e[c],o[c],q,qn);u=MIN(u,u-q2);u+=((V*)acc)[j*DEG+c];((V*)acc)[j*DEG+c]=MIN(u,u-q2);}}}));
 return (double)t/n/MM;}
static double commit(int n,int M,u32*src,P*p){u32*o=al((size_t)4*n*M),*tw=al(4*n),*ts=al(4*n);for(int i=0;i<n;i++){tw[i]=rn()%p->q;ts[i]=sh(tw[i],p->q);}V q=bc(p->q);
 u64 t=BEST(3,({for(int i=0;i<M;i++){u32*b=o+(size_t)i*n;memcpy(b,src+(size_t)i*(n+16),4*n);intt(p,b,p->ni);for(int j=0;j<n/16;j++)((V*)b)[j]=shoup(((V*)b)[j],((V*)tw)[j],((V*)ts)[j],q);ntt(p,b);}}));free(o);return (double)t/n/M;}
static double commith(int n,u32*src,P*p){u32*b=al(4*n),*tw=al(4*n),*ts=al(4*n);for(int i=0;i<n;i++){tw[i]=rn()%p->q;ts[i]=sh(tw[i],p->q);}V q=bc(p->q);
 u64 t=BEST(60,({memcpy(b,src,4*n);intt(p,b,p->ni);for(int j=0;j<n/16;j++)((V*)b)[j]=shoup(((V*)b)[j],((V*)tw)[j],((V*)ts)[j],q);ntt(p,b);}));return (double)t/n;}
static volatile u32 sink;
static double tr4(int n,int M,u32*src,P*p){u32*b=al(4*n);V q=bc(p->q),qn=bc(-p->qinv);Z rev=_mm512_set_epi32(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15);
 u64 t=BEST(3,({for(int i=0;i<M;i++){memcpy(b,src+(size_t)i*(n+16),4*n);ntt(p,b);V64 A={0};for(int j=0;j<n/32;j+=4){V64 e={0},o={0};for(int g=0;g<4;g++){V x=((V*)b)[j+g],y=(V)_mm512_permutexvar_epi32(rev,(Z)((V*)b)[n/16-1-j-g]);V z=mred(MUL(x,y),MUL((V64)x>>32,(V64)y>>32),q,qn);z=MIN(z,z-q);e+=MUL(z,z);o+=MUL((V64)z>>32,(V64)z>>32);}V u=mred(e,o,q,qn);A+=((V64)u>>32)+((V64)u&0xffffffff);}sink=A[0];}}));return (double)t/n/M;}
// products of two vectors over the extension F_q[x]/(x^DEG - g), in Montgomery form
static double mulE(P*p){int m=256;V*a=al(64*m*DEG),*b=al(64*m*DEG),*o=al(64*m*DEG);for(int i=0;i<16*m*DEG;i++){((u32*)a)[i]=rn()%p->q;((u32*)b)[i]=rn()%p->q;}
 V q=bc(p->q),qn=bc(-p->qinv),q2=q+q,g=bc(7),gs=bc(sh(7,p->q));
 u64 t=BEST(50,({for(int j=0;j<m;j++){V*x=a+j*DEG,*y=b+j*DEG,z[DEG];for(int c=1;c<DEG;c++){V u=shoup(y[c],g,gs,q);z[c]=MIN(u,u-q);}
_Pragma("GCC unroll 8")
   for(int c=0;c<DEG;c++){V64 e={0},d={0};
_Pragma("GCC unroll 8")
    for(int i=0;i<DEG;i++){V w=i<=c?y[c-i]:z[DEG+c-i];e+=MUL(x[i],w);d+=MUL((V64)x[i]>>32,(V64)w>>32);}
    V u=mred(e,d,q,qn);u=MIN(u,u-q2);o[j*DEG+c]=MIN(u,u-q);}}}));
 u64 s=0;for(int i=0;i<DEG;i++)s=(s+(u64)a[i][3]*((u64)b[(DEG+1-i)%DEG][3]*(i>1?7:1)%p->q))%p->q;if(s!=((u64)o[1][3]<<32)%p->q){printf("product BAD\n");exit(1);}return (double)t/16/m;}
int main(){char l[256];FILE*ci=fopen("/proc/cpuinfo","r");while(ci&&fgets(l,256,ci))if(!strncmp(l,"model name",10)){printf("cpu:%s",strchr(l,':')+1);break;}
 int k=0;for(u32 q=(1u<<30)-65535;k<40;q-=65536)if(isp(q))pr[k++]=q;
 {int m=32768,M=512;P p;mk(&p,m,pr[0]);u32*s=al((size_t)4*(m+16)*M);int32_t*sc=al((size_t)4*m*M);for(size_t i=0;i<(size_t)(m+16)*M;i++)s[i]=rn()%pr[0];for(size_t i=0;i<(size_t)m*M;i++)sc[i]=(int)(rn()%pr[0])-(int)(pr[0]/2);
  double a4=mono(m,4,M,sc),a8=mono(m,8,M,sc),a16=mono(m,16,M,sc);
  double b=ternary(m,M>512?512:M,s),ch=commith(m,s,&p),f1=1e9,c=commit(m,M,s,&p),d=foldE(m,M,s,&p,0),e=foldE(m,M,s,&p,1),f=tr4(m,M,s,&p);u32*t=al(4*m);double nt=(double)BEST(50,ntt(&p,t))/m,it=(double)BEST(50,intt(&p,t,p.ni))/m;
  printf("n=%d M=%d c/word: monomial%d G4 %.2f G8 %.2f G16 %.2f | ternary128 %.2f | iNTT+coset %.2f | fold degree %d %.2f | deg2 head per point %.2f | tr4 %.2f | ntt %.2f intt %.2f\n",m,M,FOLDS,a4,a8,a16,b,c,DEG,d,e,f,nt,it);
  for(int r=0;r<20;r++){double x=tr4(m,1,s,&p);if(x<f1)f1=x;}f1-=nt;printf("  hot: iNTT+coset %.2f, tr4 products only %.2f, product in the extension %.2f\n",ch,f1,mulE(&p));int Ls[]={4,8,12,16,20,24};for(int y=0;y<6;y++){int Lx=Ls[y];run(m,Lx);u64 kc=BEST(8,ks());
   double he=(double)kc/m+Lx*4*.8+2*(it+(Lx-1)*(nt+1));printf("  L=%d product with key switch %.0f c/coef (switch %.1fM)\n",Lx,he,kc/1e6);}
  free(s);free(sc);}}
