// derive.h: release > Rec without libpay (derive.c, inside words.c). stm = Stm of circuit.h as bytes (592 + 64 K, any alignment), made by the validator from form and chain
#pragma once
#include "words.h"
#ifdef __cplusplus
extern "C"{
#endif
int rec_open(const char*tabfile); // once a file, one file a K, before any thread; 0 ok
int rec_make(const void*stm,const void*form,long nform,const uint8_t*stub,Rec*); // reentrant; 0 ok; 1 ground bits, 2 nx, 4 shape or no table for K, 8 id, 16 nr or R* tail
int rec_form(const void*stm,const void*form,long nform); // 0 iff stm's head is the parse of the form, txid included (chain.py's mkstm does the same)
const uint8_t*rec_params(int K);
#ifdef __cplusplus
}
#endif
