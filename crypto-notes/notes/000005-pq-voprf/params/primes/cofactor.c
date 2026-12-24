/* cofactor.c -- usage: cofactor N.  Runs the curves of search.c (sigma = 6, 7, ...; B1 = 250000, B2 near 2e7) on N, which has no small factor,
   and prints the primes found until the rest of N is 1 or a prime. */
#define main search_main
#include "search.c"
#undef main
int main(int argc,char**argv){mpz_t n,g;if(argc!=2||mpz_init_set_str(n,argv[1],10)||mpz_sgn(n)<=0){fputs("usage: cofactor N\n",stderr);return 2;}mpz_inits(g,Nz,NULL);for(int i=0;i<64;i++)mpz_init(fac[i]);
 cmp_=calloc(PM+1,1);cmp_[0]=cmp_[1]=1;for(u64 i=2;i*i<=PM;i++)if(!cmp_[i])for(u64 j=i*i;j<=PM;j+=i)cmp_[j]=1;
 stage s={.B1=250000,.B2=PM-2310};mkstage(&s);u64 sb[3]={120,1000,11000};for(int i=0;i<3;i++){sp[i].B1=sb[i];sp[i].B2=50*sb[i];mkstage(&sp[i]);}
 for(u64 sigma=6;mpz_cmp_ui(n,1)&&!mpz_probab_prime_p(n,25);sigma++){curve(g,n,sigma,&s,1);
  if(mpz_cmp_ui(g,1)&&mpz_cmp(g,n)){int o=nf;split(g);for(int q=o;q<nf;q++){while(mpz_divisible_p(n,fac[q]))mpz_divexact(n,n,fac[q]);gmp_printf("%Zd\n",fac[q]);}}}
 return 0;}
