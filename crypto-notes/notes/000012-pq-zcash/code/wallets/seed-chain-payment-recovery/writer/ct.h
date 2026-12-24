#ifndef CT_H
#define CT_H
#include <stdint.h>
#include <string.h>
#define KM_KEY 24640   // bytes of an expanded ML-KEM-1024 key pair (the type D of mlkem.c)
static inline uint64_t bar(uint64_t x){__asm__("":"+r"(x));return x;}   // the compiler may not turn a mask into a branch
static inline uint64_t zm(uint64_t x){x=bar(x);return bar(((x|-x)>>63)-1);}      // all ones iff x = 0
static inline uint64_t eqm(const uint8_t*a,const uint8_t*b,long n){
 uint8_t d=0;for(long i=0;i<n;i++)d|=a[i]^b[i];return zm(d);}
#endif
