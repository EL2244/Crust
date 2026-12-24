#include <math.h>
#include <sys/mman.h>
#include <time.h>
#include "vector.h"
#include "statement.h"
#ifdef ADV
#include "hooks.h"
#endif
static int zkon,zkP;static K zks[129];IN void LCR(const void*s,int f){lc_rand(s,f);if(zkon){for(int i=0;i<128;i++)cell[f+i]^=zks[i];cell[zkP]^=zks[128];if(getenv("ZP"))cell[cPAD+atoi(getenv("ZP"))]=zero;}}
#define lc_rand LCR
#include "prover.h"
#include "relation.h"
#include "witness.h"
extern "C" int v_h,v_g,v_kept,v_gc;alignas(64) static K8 TBL[32][32][2];alignas(64) static u8 pf[1<<17];static int LEN,NC;
static int ser(){memcpy(pf,ms,16*NM);memcpy(pf+16*NM,&aK,16);memcpy(pf+16*NM+16,sv,2048);memcpy(pf+16*(NM+129),lc_buf(),LCB);return LEN;}
static int client(const Wit&w,const Pub&x,const u64*os){return prove(w,x,os)?0:ser();} // the one refusal point
alignas(64) static Wit w;alignas(64) static Pub x;static u64 os[4];
#include "tests.h"
static double ms_(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec*1e-6;}
int main(int c,char**a){double m0=ms_();u64 c0=__rdtsc();extern char __bss_start,_end;if(getenv("HP")){u64 s=((u64)&__bss_start+4095)&~4095ULL;madvise((void*)s,(u64)&_end-s,MADV_HUGEPAGE);}if(getenv("ML"))for(volatile char*p=&__bss_start;p<&_end;p+=4096)*p=*p;
 int nt=c>1?atoi(a[1]):0;layout();NC=pv_init();zkP=NC-1;LCB=lc_init(NC);LEN=16*(NM+129)+LCB;cell=(K*)lc_cells();double m1=ms_();blind=!getenv("UNBLINDED");Tb=TBL;for(int i=0;i<32768;i++)((u64*)TBL)[i]=rn();
 {char t[256]="keccak payment proof";b3hash(CID,32,0,t,64);memcpy(VC.cid,CID,32);int p[32]={NCO,NC,LCB,NM};memcpy(p+4,TRD,32);memcpy(p+12,MRD,32);if(!getenv("NOPAR"))lc_par((u8*)(p+20));K h[4];b3hash(h,64,0,p,128);VC.par=x.par=h[0];
  // the key of Section G, from a test seed, the code id, the parameters and the digest of the sources (or BUILD, which keeps run.out fixed); NOPAR is the control that leaves out the commitment's parameters
  u8 sd[32]={7,7,7,1,2,3},m[128]={};memcpy(m,CID,32);memcpy(m+32,h,32);strncpy((char*)m+64,getenv("BUILD")?getenv("BUILD"):BUILD,64);b3hash(AKEY,32,sd,m,128);}
 x.j=9;x.nat[0]=rk();x.nat[1]=rk();x.td[0]=rk();tabdg(x.tab);u64 t0=__rdtsc();int sy=fp_sync(x);u64 ts=__rdtsc()-t0;if(getenv("LIST"))return list();os[0]=rn();mkw(w,x,mode(0));if(pre_tests())return 0;
 if(getenv("BENCH")){t0=__rdtsc();int sc=!client(w,x,os);t0=__rdtsc()-t0;if(getenv("COLD")){double per=(ms_()-m0)/(__rdtsc()-c0);printf("ms setup %.3f table %.3f first %.3f\n",m1-m0,ts*per,t0*per);return sc;}std::vector<u64>L[16];static char junk[1<<23];for(int i=0;i<301;i++){if(c>2)for(int z=0;z<1<<23;z+=64)junk[z]++;os[2]++;u64 t=__rdtsc();sc+=!client(w,x,os);L[14].push_back(__rdtsc()-t);for(int j=0;j<14;j++)L[j].push_back(lap[j]);}
 v_h=v_g=v_kept=v_gc=0;u64 t2=__rdtsc();int ok=verify(x,pf,LEN);t2=__rdtsc()-t2;
 printf("\ncells %d lanes %d NM %d refused %d ver=%d bytes %d | V %.1fM h-calls %d G-queries %d (%d compr) kept-in-chain %d | sync %d %.0fk upd %d first %.0fk\nkilocycles: trace coin commit head rnds fold prep glue tail wts back M rs open (p5), total med:",NC,nlan,NM,sc,ok,LEN,t2/1e6,v_h,v_g,v_gc,v_kept,sy,ts/1e3,ubad,t0/1e3);for(int j=0;j<15;j++){std::sort(L[j].begin(),L[j].end());printf(" %.0f",L[j][j>13?150:15]/1e3);}printf(" min %.0f\n",L[14][0]/1e3);u64 tv[21];for(u64&t:tv)t=__rdtsc(),ok|=verify(x,pf,LEN),t=__rdtsc()-t;std::sort(tv,tv+21);double per=(ms_()-m0)/(__rdtsc()-c0);printf("ms prove min %.3f median %.3f verify median %.2f\n",L[14][0]*per,L[14][150]*per,tv[10]*per);return 0;}
 int sc=0,bad=0,lo=1<<30,hi=0,su=0;for(int i=0;i<50;i++){os[2]++;sc+=!client(w,x,os);v_h=v_g=v_kept=v_gc=0;bad+=!!verify(x,pf,LEN);lo=std::min(lo,v_h);hi=std::max(hi,v_h);su+=v_h;}
 printf("\ncells %d lanes %d elements %d bytes %d | 50 proofs: refused %d rejected %d, verifier h-calls min %d mean %.0f max %d, G-queries %d (%d compressions), stub bytes %d | table sync faults %d\n",NC,nlan,NM,LEN,sc,bad,lo,su/50.,hi,v_g,v_gc,v_kept,sy|ubad);
 if(nt)tests(nt);}
