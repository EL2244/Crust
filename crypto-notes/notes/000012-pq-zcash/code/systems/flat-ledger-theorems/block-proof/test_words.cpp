// test_words file : fast forms against the slow ones, edge coins
#include "common.h"
extern "C" F pw_cols_ref(const Rec*,const F*,const F*,const F*);
static F rn(){return F{(u64)random()<<40^(u64)random()<<20^random(),(u64)random()<<40^(u64)random()<<20^random()};}
static void ten(F*o,const F*y,int n){R(i,1<<n){o[i]=F{1,0}; R(k,n)if(~i>>k&1)o[i]=pw_mul(o[i],y[k]);}}
int main(int c,char**a){pw_init(); FILE*f=fopen(a[1],"rb"); int bad=0,T=c>2?atoi(a[2]):12; u8*b=(u8*)aligned_alloc(64,64<<20); fread(b,1,64<<20,f); long st=stride(((Rec*)b)->beta); static F A[2][2048],y[18],fb[32],fq[TQ],fs[64],w[16384],o[9216]; static u16 Rr[2][32*RS]; static Rec q;
 R(n,T){q=*(Rec*)(b+st*n); Rec*r=&q; R(i,18)y[i]=n%4==1&&random()%3==0?F{(u64)random()%2,0}:rn(); if(n==2)r->xi=F{0,0}; if(n==3)R(i,TQ)r->x[i]=SWD*i; if(n==4)R(i,TQ)r->x[i]=SWD*i+SWD-1; if(n==5)R(i,3)r->r[i]=pw_phib(pw_wb[200+i]); if(n==6)r->th=pw_img[64]; if(n==7)r->th=F{2,0},r->r[0]=r->r[1]=r->r[2]=r->th;
  ten(fs,y,6); ten(fq,y+6,7); ten(fb,y+13,5); R(i,TQ)fq[i]=i<128?pw_mul(fq[i],rn()):rn(); if(SD>7)pw_kap=rn(); R(i,32)fb[i]=pw_mul(fb[i],y[3]); pw_big(r,A[0],Rr[0]); pw_big_slow(r,A[1],Rr[1]); int e=!!memcmp(A[0],A[1],sizeof*A)|2*!!memcmp(Rr[0],Rr[1],sizeof*Rr)|4*nz(pw_cols(r,fb,fq,fs)^pw_cols_ref(r,fb,fq,fs));
  ten(w,y,14); F s={0,0}; R(k,TQ){static u16 x[16384]; x[0]=1; R(i,14)R(j,1<<i)x[j+(1<<i)]=pw_b16(x[j],pw_wb[r->x[k]>>i]); F t={0,0}; R(i,KZ)t^=pw_mul(w[i],pw_phib(x[i])); s^=pw_mul(t,fq[k]);} e|=8*nz(s^pw_msg(r,fq,y)); pw_pub(r,o); s=F{0,0}; R(i,npub(r->M3))s^=pw_mul(o[i],w[i]=rn()); e|=16*nz(s^pw_dot(r,w)); if(e)printf("case %ld: %d\n",n,e),bad++;}
 R(i,1000){u8 k[16]; F x=rn(); pw_unphi(x,k); u16 u=random(),v=random(); bad+=nz(x^pw_phi(k))|nz(pw_phib(pw_b16(u,v))^pw_mul(pw_phib(u),pw_phib(v)));} printf("cases %d, bad %d\n",T,bad); return bad!=0;}
