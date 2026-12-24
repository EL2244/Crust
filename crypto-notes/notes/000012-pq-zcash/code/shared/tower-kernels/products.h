// products.h: products (schoolbook on B, Karatsuba above), lazy dots, table-driven transforms
#define GA(x,m) _mm512_gf2p8affine_epi64_epi8(x,m,0)
#define VB0 _mm512_set1_epi8(B0)
AI void fin4(V zl0,V zh0,V zl2,V zh2,V p,V q,V r,V s,V*o){o[0]=zl0;o[1]=zh0; o[2]=vx(vx3(p,q,zl0),zh2); o[3]=vx3(vx3(r,s,zh0),zl2,gm(zh2,VB0));}
AI void m4e(const V*e,const V*f,V*o){V l2=vx(gm(e[3],f[3]),gm(e[4],f[4])),h2=vx(gm(e[3],f[4]),gm(e[4],f[5])); fin4(vx3(gm(e[0],f[0]),gm(e[1],f[1]),l2),vx3(gm(e[0],f[1]),gm(e[1],f[2]),h2),l2,h2,gm(e[6],f[6]),gm(e[7],f[7]),gm(e[6],f[7]),gm(e[7],f[8]),o);}
AI void post8(const V*z0,const V*z2,const V*z1,V*o){UN for(int i=0;i<4;i++)o[i]=vx(z0[i],z2[i]); o[4]=vx3(z1[0],o[0],z2[2]); o[5]=vx3(z1[1],o[1],z2[3]); o[6]=vx(vx3(z1[2],o[2],z2[0]),z2[3]); o[7]=vx3(vx3(z1[3],o[3],z2[1]),z2[2],gm(z2[3],VB0));}
// e[27]: nine triples (l,h,l+B0 h) of an 8-plane element; T=0 leaves the third entries out
template<int T> AI void ex8(const V*a,V*e){UN for(int i=0;i<4;i++){int k=9*(i>>1)+3*(i&1); e[k]=a[2*i]; e[k+1]=a[2*i+1]; if(T)e[k+2]=vx(a[2*i],gm(a[2*i+1],VB0));} UN for(int i=0;i<6;i++)if(T||i%3<2)e[18+i]=vx(e[i],e[9+i]); UN for(int g=0;g<27;g+=9)UN for(int i=0;i<2+T;i++)e[g+6+i]=vx(e[g+i],e[g+3+i]);}
AI void m8e(const V*e,const V*f,V*o){V z0[4],z1[4],z2[4]; m4e(e+9,f+9,z2); m4e(e,f,z0); m4e(e+18,f+18,z1); post8(z0,z2,z1,o);}
template<int P> AI void part(const V*a,V*t){UN for(int i=0;i<8;i++)t[i]=P==0?a[i]:P==1?a[8+i]:vx(a[i],a[8+i]);}
AI void hi16(const V*z1,const V*lo,const V*z2,V*o){UN for(int i=0;i<4;i++)o[i]=vx3(z1[i],lo[i],z2[4+i]); o[4]=vx(vx3(z1[4],lo[4],z2[0]),z2[6]); o[5]=vx(vx3(z1[5],lo[5],z2[1]),z2[7]); o[6]=vx3(vx3(z1[6],lo[6],z2[2]),z2[4],z2[7]); o[7]=vx(vx3(vx3(z1[7],lo[7],z2[3]),z2[5],z2[6]),gm(z2[7],VB0));}
struct alignas(64) KQ{V p[17];}; // padded
template<int P> AI void m8p(const V*a,const V*b,V*o){V t[8],e[27],f[27]; part<P>(a,t); ex8<0>(t,e); part<P>(b,t); ex8<1>(t,f); m8e(e,f,o);}
NI void km(const KV*RS a,const KV*RS b,KV*RS o){V z2[8],z1[8],z0[8]; m8p<1>(a->p,b->p,z2); m8p<0>(a->p,b->p,z0); UN for(int i=0;i<8;i++)o->p[i]=z0[i]=vx(z0[i],z2[i]); m8p<2>(a->p,b->p,z1); hi16(z1,z0,z2,o->p+8);}
NI void kmuv(const V*a,const V*b,const V*u,V*RS o){V z2[8],z1[8],z0[8],t[8]; m8p<1>(a,b,z2); m8p<0>(a,b,z0); UN for(int i=0;i<8;i++){z0[i]=vx(z0[i],z2[i]); o[i]=vx3(z0[i],u[i],b[i]);} m8p<2>(a,b,z1); hi16(z1,z0,z2,t); UN for(int i=0;i<8;i++)o[8+i]=vx3(t[i],u[8+i],b[8+i]);} // o=u+(a+1)b
// scalar expansion: multiplication by a scalar as 81 bit matrices
struct SE{u64 m[81];};
static void sex(K s,SE*o){alignas(16) u8 x[16]; _mm_store_si128((K*)x,s); u64*m=o->m; for(int h=0;h<2;h++){u64*e=m+27*h; for(int i=0;i<4;i++){int k=9*(i>>1)+3*(i&1); u8 l=x[8*h+2*i],g=x[8*h+2*i+1]; e[k]=MM[l];e[k+1]=MM[g];e[k+2]=MM[l^GM[B0][g]];} for(int i=0;i<6;i++)e[18+i]=e[i]^e[9+i]; for(int g=0;g<27;g+=9)for(int i=0;i<3;i++)e[g+6+i]=e[g+i]^e[g+3+i];} for(int i=0;i<27;i++)m[54+i]=m[i]^m[27+i];}
AI void lz8(const V*c,V*o){V z[3][4]; UN for(int g=0;g<3;g++){const V*a=c+6*g; V l=vx(a[0],a[2]),h=vx(a[1],a[3]); z[g][0]=l;z[g][1]=h; z[g][2]=vx3(a[4],l,a[3]); z[g][3]=vx(vx3(a[5],h,a[2]),gm(a[3],VB0));} post8(z[0],z[1],z[2],o);}
template<int P> AI void ds8(const V*v,long sv,const SE*s,long ss,int n,V*o){V c[18]; UN for(int i=0;i<18;i++)c[i]=ZV; for(;n;n--,v+=sv,s+=ss){V t[8],e[27]; part<P>(v,t); ex8<0>(t,e); const u64*m=s->m+27*P; UN for(int k=0;k<9;k++){c[2*k]=vx3(c[2*k],af(e[3*k],m[3*k]),af(e[3*k+1],m[3*k+1])); c[2*k+1]=vx3(c[2*k+1],af(e[3*k],m[3*k+1]),af(e[3*k+1],m[3*k+2]));}} lz8(c,o);}
// o = sum_i s[i*ss] v[i*sv]
NI void dots(const V*v,long sv,const SE*s,long ss,int n,V*RS o){V z2[8],z1[8]; ds8<1>(v,sv,s,ss,n,z2); ds8<0>(v,sv,s,ss,n,o); UN for(int i=0;i<8;i++)o[i]=vx(o[i],z2[i]); ds8<2>(v,sv,s,ss,n,z1); hi16(z1,o,z2,o+8);}
template<int P> AI void dv8(const V*a,const V*b,long sb,int n,V*o){V c[18]; UN for(int i=0;i<18;i++)c[i]=ZV; for(;n;n--,a+=16,b+=sb){V t[8],e[27],f[27]; part<P>(a,t); ex8<0>(t,e); part<P>(b,t); ex8<1>(t,f); UN for(int k=0;k<9;k++){c[2*k]=vx3(c[2*k],gm(e[3*k],f[3*k]),gm(e[3*k+1],f[3*k+1])); c[2*k+1]=vx3(c[2*k+1],gm(e[3*k],f[3*k+1]),gm(e[3*k+1],f[3*k+2]));}} lz8(c,o);}
NI void dotv(const KV*a,const KV*b,int n,KV*RS r,long sb=16){V z2[8],z1[8],*o=r->p; dv8<1>(a->p,b->p,sb,n,z2); dv8<0>(a->p,b->p,sb,n,o); UN for(int i=0;i<8;i++)o[i]=vx(o[i],z2[i]); dv8<2>(a->p,b->p,sb,n,z1); hi16(z1,o,z2,o+8);}
template<int P> AI void dp8(const KQ*const*a,const V*b,int n,V*o){V c[18]; UN for(int i=0;i<18;i++)c[i]=ZV; for(;n;n--,a++,b+=16){V t[8],e[27],f[27]; part<P>((*a)->p,t); ex8<0>(t,e); part<P>(b,t); ex8<1>(t,f); UN for(int k=0;k<9;k++){c[2*k]=vx3(c[2*k],gm(e[3*k],f[3*k]),gm(e[3*k+1],f[3*k+1])); c[2*k+1]=vx3(c[2*k+1],gm(e[3*k],f[3*k+1]),gm(e[3*k+1],f[3*k+2]));}} lz8(c,o);}
NI void dotp(const KQ*const*a,const KV*b,int n,KV*RS r){V z2[8],z1[8],*o=r->p; dp8<1>(a,b->p,n,z2); dp8<0>(a,b->p,n,o); UN for(int i=0;i<8;i++)o[i]=vx(o[i],z2[i]); dp8<2>(a,b->p,n,z1); hi16(z1,o,z2,o+8);}
