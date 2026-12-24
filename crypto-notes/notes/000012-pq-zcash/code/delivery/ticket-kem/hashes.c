// gcc -O3 -march=native hashes.c   (-DM, -DL and -DLQ set the rank, the number of levels and the bits of the ticket modulus)
// hash work of a scan with SHAKE256 for every hash, one message at a time: per slot, per record and address, per record
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#ifndef M
#define M 22
#define L 5
#define LQ 21
#endif
#include "keccak.h"
#include "challenge.h"
static uint8_t a[1<<17],b[1<<17];static int32_t e[(2*M+1)*64];static float z[(M+12*(L-1)+6)*256];
// H_K, note seed, note, coins of the ticket with their sampling, tag
static void slot(void){shake(b,41,a,83);shake(a,64,b,33);shake(b+64,32,a,73);shake(a,(2*M+1)*16+32,b,66);
 for(int i=0;i<(2*M+1)*64;i++){int v=a[i>>2]>>2*(i&3);e[i]=(v&1)-(v>>1&1);}a[40]^=e[a[0]];shake(b,32,a,321);a[0]^=b[0];}
// the chain over the evaluated headers, 21 bytes a ring element
static void entry(void){shake(b,32,a,1+2*M*21);for(int j=2;j<1<<L;j++){memcpy(a,b,32);shake(b,32,a,33+24*21);}}
// id, dither with its unpacking, challenge with primes, roots and power tables, digest of the challenge
static void record(void){shake(b,32,a,97+192*(L<7?13:14));long n0=M*256,n1=(12*(L-1)+6)*256;shake(a,n0*LQ/8+3*n1,b,33);
 for(long i=0;i<n0;i++){uint32_t v;memcpy(&v,a+(i*LQ>>3),4);z[i]=(v>>(i*LQ&7)&((1<<LQ)-1))*(1.f/(1<<LQ));}
 for(long i=0;i<n1;i++){uint32_t v;memcpy(&v,a+n0*LQ/8+3*i,4);z[n0+i]=(v&0xffffff)*(1.f/(1<<24));}
 challenge(a,a+32);memcpy(a,a+32,32);a[0]^=g[3][a[1]]+(z[a[2]]>.5f);}
static double run(void(*f)(void),int n,long*c){struct timespec s,t;calls=0;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&s);for(int i=0;i<n;i++)f();clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);*c=calls/n;return((t.tv_sec-s.tv_sec)*1e9+t.tv_nsec-s.tv_nsec)/1e3/n;}
int main(){keccak_init();int ok=keccak_ok(),N=2<<L;long c0,c1,c2;
 double t0=run(slot,100000,&c0),t1=run(entry,4000,&c1),t2=run(record,2000,&c2);
 printf("slots %d vector %s: per slot %.1f us (%ld permutations), per record and address %.1f us (%ld), per record %.1f us (%ld); share of the last two %.1f us, a slot %.1f us\n",N,ok?"ok":"wrong",t0,c0,t1,c1,t2,c2,(t1+t2)/N,t0+(t1+t2)/N);}
