// read stm wit : the word's layout. Each lane is four coefficients of one committed polynomial, at entry HM, and the same coefficients of g are the sum of all polynomials' coefficients under the first challenge
#include "prover.cpp"
static void rdf(const char*f,void*p,size_t n){FILE*a=fopen(f,"rb"); if(!a||fread(p,1,n,a)!=n)exit(1); fclose(a);}
static u16 coef(int k,int m,int j){const u8*c=(u8*)(CF+((size_t)k*1024+2*(j&511))*26+(j>>9)); return c[m]|c[64*26+m]<<8;}
int main(int ac,char**av){Stm*s=(Stm*)big(sizeof(Stm)); Wit*w=(Wit*)big(sizeof(Wit)); u8*B=(u8*)big(BSZ+64),st[448],ck[32]={3}; rdf(av[1],s,sizeof*s); rdf(av[2],w,sizeof*w); pay_init((u8*)s->pid); keys(s,w,ck); int e=prove(s,w,ck,st,B,0)|check(s,st,B),n=0,g=0; std::vector<u64> L;
 for(auto&o:CI.O){u64 x=0; for(int p=0;p<4;p++)x|=(u64)coef(1+o.h,o.i+16*o.s,8*HM+p)<<16*p; L.push_back(x);}
#if RT==1
 const u64*y[]={w->ke};
#else
 const u64*y[]={w->th,w->in[0].nk,w->in[0].rcm,w->in[1].nk,w->in[1].rcm,w->rv[0],w->rv[1]};
#endif
 for(const u64*a:y)for(size_t i=0;i+4<=L.size();i+=4)n+=!memcmp(a,&L[i],32);
 for(int t=0;t<SD;t++)for(int p=0;p<4;p++){u16 a,x=0; memcpy(&a,B+oG+gof(8*HM+p,t),2); for(int k=0;k<NB;k++)for(int m=0;m<64;m++)x^=b16(AU[t][k][m],coef(k,m,8*HM+p)); g+=a==x;}
 printf("verdict %x; the word has %zu lanes, seeds found in it %d of %zu; coefficients of g that are the sum %d of %d\n",e,L.size(),n,sizeof y/8,g,4*SD);}
