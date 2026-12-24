// the delivery KEM slot through a C ABI. Link: libslot_kem.a -lpthread -ldl -lm
// id 1 = ML-KEM-1024 with 8 scopes, 2 = diversified KEM, 3 = toy (80 B ct, 32 B ek; fuzzing only, NOT secure)
#pragma once
#include <stddef.h>
inline int DKID;  // set by dkrow
extern "C" {
typedef unsigned char dk8;
size_t dk_ct(int), dk_ek(int);
void dk_addr(int, const dk8* sd, const dk8* d, const dk8* sg, dk8* ek);
void dk_canon(int, dk8* mu);
int dk_iscanon(int, const dk8* mu);
int dk_payable(int, const dk8* ek);
int dk_enc(int, const dk8* d, const dk8* sg, const dk8* ek, const dk8* mu, const dk8* ad,
           dk8* c); /* 0 (c zeroed): ek not payable or mu not canonical */
void* dk_key(int, const dk8* sd);
void dk_free(int, void*);
int dk_dec(int, const void* key, void (*sgf)(void* ctx, const dk8* d, dk8* sg), void* ctx, const dk8* c, const dk8* ad,
           dk8* d, dk8* mu);
void dk_lab(int, const dk8* mu, const dk8* c, const dk8* ad, dk8* d);
void dk_fill(int, const dk8* coins, dk8* c);
}
