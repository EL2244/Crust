// sha_test.cpp: sha_symbols.h on bits, GF(2^8) lanes, K lanes, scalars; degree; products
#include "commit.h"
#include "sha_vector.h"
using namespace sh;
static u64 rn(){static u64 s=88172645463325252ULL; s^=s<<13;s^=s>>7;s^=s<<17; return s;}
struct G8{u8 v; static G8 zero(){return{0};} static G8 one(){return{1};} G8 operator^(G8 o)const{return{u8(v^o.v)};} G8 operator*(G8 o)const{return{GM[v][o.v]};}};
struct SK{K v; static SK zero(){return{K0};} static SK one(){return{K1};} SK operator^(SK o)const{return{kx(v,o.v)};} SK operator*(SK o)const{return{sm(v,o.v)};}};
static long np; struct DG{int d,p; static DG zero(){return{-1,0};} static DG one(){return{0,0};} DG operator^(DG o)const{return{d>o.d?d:o.d,p>o.p?p:o.p};} DG operator*(DG o)const{if(d<0||o.d<0)return{-1,0}; int m=d&&o.d; np+=m; return{d+o.d,(p>o.p?p:o.p)+m};}};
static int chk(u64(*r)[25]){static OU<LB> o[9]; int g[9]={gP,gR,gR,gR,gR,gR,gR,gW|gK1,gW|gK2}; u64 e=0; for(int i=0;i<9;i++){LB x[26]; memcpy(x,r[i],200); x[25].v=0; syms(x,o[i],g[i]);}
 auto z=[&](int i,int y){for(int u=0;u<o[i].n[y];u++)e|=o[i].y[y][u].v;}; auto q=[&](int i,int y,int j,int w){for(int u=0;u<o[i].n[y];u++)e|=o[i].y[y][u].v^o[j].y[w][u].v;};
 z(0,yPL0);z(0,yPL1);z(0,yPF); q(0,yPZ,7,yZa); z(7,ySW0);z(7,ySW1);z(7,yCK1);z(8,ySW0);z(8,ySW1);z(8,yCK2); q(7,yWO,8,yWI);
 for(int i=1;i<7;i++){z(i,yRL0);z(i,yRL1); q(i,yRZ,i<4?7:8,i<4?yZa+i:yZe+i-4); q(i,yRI,i-1,i>1?yRO:yPO);}
 int f[8]={0,1,2,4,5,6,7,3}; for(int j=0;j<8;j++)e|=(u32)(o[6].y[yRO][j/2].v>>32*(j&1))^r[0][f[j]]>>32; return e!=0;}
template<class T,int d> static void ref(const LW<T,d>*x,OU<LW<T,d>>&o){syms(x,o,127);}
int main(){TH f_init(); smf_init(); init(); u64 r[9][25]; u32 cv[8],w[16]={0x61626380},fin[8],out[8]; w[15]=24; fillc(IV,w,(u32(*)[50])r,fin,out); printf("abc %08x %08x chk %d\n",out[0],out[7],chk(r));
 int bad=0,un=0; for(int k=0;k<20000;k++){for(auto&a:cv)a=rn(); for(auto&a:w)a=rn(); fillc(cv,w,(u32(*)[50])r,fin,out); bad+=chk(r);} for(int i=0;i<9;i++){int c=0; for(int b=0;b<1600;b++){r[i][b>>6]^=1ULL<<(b&63); c+=!chk(r); r[i][b>>6]^=1ULL<<(b&63);} printf("row %d unread %d; ",i,c);} printf("\nhonest broken %d of 20000\n",bad);
 {static LW<DG,0> x[26]; static LW<DG,1> x2[26]; static OU<LW<DG,0>> o; static OU<LW<DG,1>> o2; for(int l=0;l<26;l++)for(int z=0;z<64;z++)x[l].v[z]=x2[l].v[z]={1,0}; np=0; ref(x,o); long a=np; np=0; ref(x2,o2); int d=0,p=0,p2=0; for(int y=0;y<NS;y++)for(int u=0;u<o.n[y];u++)for(int z=0;z<64;z++){d=std::max({d,o.y[y][u].v[z].d,o2.y[y][u].v[z].d}); p=std::max(p,o.y[y][u].v[z].p); p2=std::max(p2,o2.y[y][u].v[z].p);} printf("degree %d, products %ld depth %d; depth-2 form %ld depth %d\n",d,a,p,np,p2);}
 {static LW<G8,1> x[26]; static OU<LW<G8,1>> o; V v[26],y[NS]; for(int k=0;k<50;k++){for(int l=0;l<26;l++){for(int z=0;z<64;z++)x[l].v[z].v=rn(); v[l]=VL(x+l);} ref(x,o); symV(v,y,127); for(int s=0;s<NS;s++)for(int z=0;z<64;z++){u8 t=0; for(int u=0;u<o.n[s];u++)t^=GM[1<<u][o.y[s][u].v[z].v]; un+=t!=((u8*)(y+s))[z];}} printf("V against scalars: %d\n",un);}
 {static LW<SK,1> x[26]; static OU<LW<SK,1>> o; static KQ v[26]; static KV y[NS]; for(int l=0;l<26;l++)for(int z=0;z<64;z++){x[l].v[z].v=_mm_set_epi64x(rn(),rn()); kset((KV*)(v+l),z,x[l].v[z].v);} ref(x,o); symK<17>(v->p,y,127); un=0; for(int s=0;s<NS;s++)for(int z=0;z<64;z++){K t=K0; for(int u=0;u<o.n[s];u++)t=kx(t,sm(kfromb(1<<u),o.y[s][u].v[z].v)); un+=!kz(kx(t,kget(y+s,z)));} printf("K against scalars: %d\n",un);}}
