// algebra.h: small helpers on field elements, grids and polynomials. A grid of side m is the points WB[0..m), and WB[0] = 0.
#pragma once
#include <map>
typedef std::vector<K> Vec;
static K kand(int bit,K a){return bit?a:K0;}
static K basis(int b){return b<64?_mm_set_epi64x(0,1ULL<<b):_mm_set_epi64x(1ULL<<(b-64),0);}
static K load16(const void*p){return _mm_loadu_si128((const K*)p);}
static Vec powers(K s,int n){Vec p(n); p[0]=K1; for(int i=1;i<n;i++)p[i]=sm(p[i-1],s); return p;}
static const std::vector<u16>&denominators(int m){static std::map<int,std::vector<u16>> c; auto&d=c[m]; if(d.empty())for(int i=0;i<m;i++){u16 x=1; for(int j=0;j<m;j++)if(j!=i)x=b16(x,WB[i^j]); d.push_back(EX[65535-LG[x]]);} return d;}
static Vec lagrange(K r,int m){Vec a(m),o(m); auto&d=denominators(m); K t=K1; for(int i=0;i<m;i++)a[i]=t,t=sm(t,kx(r,kfromb(WB[i]))); t=K1; for(int i=m;i--;)o[i]=kb16(sm(a[i],t),d[i]),t=sm(t,kx(r,kfromb(WB[i]))); return o;}
static u16 lagrange_at(int i,int x,int m){if(x<m)return x==i; u16 y=denominators(m)[i]; for(int j=0;j<m;j++)if(j!=i)y=b16(y,WB[x^j]); return y;}
static K dot(const K*a,const K*b,int n){KV s,x,y; k0(&s); K t[64],u[64]; for(int i=0;i<n;i+=64){int e=std::min(64,n-i); if(e<64)memset(t,0,1024),memset(u,0,1024); memcpy(t,a+i,16*e); memcpy(u,b+i,16*e); aos2kv(t,&x); aos2kv(u,&y); kma(&x,&y,&s);} return hs(&s);}
static K sum(const K*a,int n){K s=K0; for(int i=0;i<n;i++)s=kx(s,a[i]); return s;}
static KV planes(const K*a,int n=64){K t[64]={}; memcpy(t,a,16*std::min(n,64)); KV o; aos2kv(t,&o); return o;}
static KV scaled(const KV&a,K s){KV o; kms(&a,s,&o); return o;}
static KV masked(const KV&a,u64 m){KV o; kmz(&a,m,&o); return o;}
// transform of 2^m vectors over the byte field, on the points from base
static void bytes_ntt(V*a,int m,int base,int inv){for(int j=0;j<m;j++){int k=inv?j:m-1-j; for(int s=0;s<1<<m;s+=2<<k){V t=_mm512_set1_epi64(MM[WB[(base+s)>>k]]); for(int i=s;i<s+(1<<k);i++){V&x=a[i],&y=a[i+(1<<k)]; if(inv)y=vx(y,x); x=vx(x,GA(y,t)); if(!inv)y=vx(y,x);}}}}
// rows 0..m of w vectors each are values on a grid of side m; fills rows m..n, n <= 256
static void extend(V*a,long w,int m,int n){static std::map<std::pair<int,int>,std::vector<u64>> c; auto&L=c[{m,n}]; if(L.empty())for(int x=m;x<n;x++)for(int i=0;i<m;i++)L.push_back(MM[lagrange_at(i,x,m)]);
 for(long p=0;p<w;p+=8)for(int x=m;x<n;x++){V r[8]={}; const u64*l=&L[(x-m)*m]; for(int i=0;i<m;i++){V t=_mm512_set1_epi64(l[i]); const V*s=a+i*w+p; UN for(int j=0;j<8;j++)r[j]=vx(r[j],GA(s[j],t));} UN for(int j=0;j<8;j++)a[x*w+p+j]=r[j];}}
// A matrix of field elements whose rows are kept as planes
struct Matrix{int rows,cols,w; std::vector<KV> a; Matrix(int r,int c,int room):rows(r),cols(c),w((c+63)/64),a((size_t)room*w){}
 void set_row(int r,const K*v){for(int j=0;j<w;j++)a[r*w+j]=planes(v+64*j,cols-64*j);}
 Vec contract(const Vec&l)const{Vec o(64*w); std::vector<SE> e(rows); for(int i=0;i<rows;i++)sex(l[i],&e[i]); for(int j=0;j<w;j++){KV t; dots(a[j].p,16*w,&e[0],1,rows,t.p); kv2aos(&t,&o[64*j]);} o.resize(cols); return o;}};
// values at 0..2 rows - 1 of sum over columns of the product of the two interpolants along the rows
static Vec grid_product(Matrix&a,Matrix&b){int m=a.rows,n=2*m-1; extend(a.a[0].p,16*a.w,m,n); extend(b.a[0].p,16*b.w,m,n); Vec o(n); for(int x=0;x<n;x++)o[x]=dotk(&a.a[x*a.w],&b.a[x*a.w],a.w); return o;}
// coefficients of sum over columns of (a reversed) times b
static Vec reversed_product(const Matrix&a,const Matrix&b){int m=a.rows; Vec o(2*m-1); std::vector<KV> x(m),y(m); for(int j=0;j<a.w;j++){for(int i=0;i<m;i++)x[i]=a.a[i*a.w+j],y[i]=b.a[i*a.w+j];
  for(int d=0;d<2*m-1;d++){int s=d-(m-1),lo=std::max(0,-s),n=m-abs(s); o[d]=kx(o[d],dotk(&x[lo],&y[lo+s],n));}} return o;} // entry u of a meets entry u + d - (m - 1) of b
