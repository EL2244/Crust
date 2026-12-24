// derive.h: release > Rec without libpay (derive.c, inside words.o). stm = Stm of circuit.h as bytes (624 + 64 K, any alignment), made by the validator from form and chain
#pragma once
#include "words.h"
#ifdef __cplusplus
extern "C"{
#endif
int rec_mem(const void*,long); // tables in memory, kept alive; one a K; returns beta or 0
int rec_open(const char*tabfile); // once a file, before parallel calls; 0 ok
int rec_make(const void*stm,const void*form,long nform,const uint8_t*stub,Rec*); // reentrant; 0 ok; 1 ground bits or four bad words, 2 nx, 4 shape or no table for K, 8 nr or R* tail; the caller tests id (rec_type) and pid
int rec_form(const void*stm,const void*form,long nform); // optional: 0 iff stm's head is the parse of the form, txid included (chain.py's mkstm does the same)
const uint8_t*rec_params(int K);
int rec_type(int K,const uint8_t*pid,const uint32_t*chain/*branch, E, lag, life*/,uint8_t*ty); // ty, 32 B; 0 iff the tables hold G(mx; pid)
#ifdef __cplusplus
}
#endif
