// derive.h: release > Rec without the prover's library (derive.c, inside words.o). stm = head of the Stm of circuit.h (688 bytes, any alignment), made by the validator from form and chain
#pragma once
#include "words.h"
#ifdef __cplusplus
extern "C"{
#endif
typedef struct Tops Tops;
int rec_mem(const void*,long); // tables in memory, kept alive; one a K; returns beta or 0
int rec_open(const char*tabfile); // once a file, before parallel calls; 0 ok
Tops*rec_tops(int K,const void*R/*e records of RL lanes*/,uint32_t e); // rehashes the tops of e closed eras, under G for nr and under G' for the list; once a block; 0 if malformed
void rec_tops_free(Tops*); const uint8_t*rec_tops_nr(const Tops*); // nr, to be compared with the anchor's header
int rec_make(const void*stm,const Tops*,const void*form,long nform,const uint8_t*stub,Rec*); // reentrant; 0 ok; 1 ground bits, four bad words or a root of M, 2 nx, 4 shape or no table for K, 8 e, nr or sl; the caller tests id (rec_type) and pid
// a validator folds the tops once a block: rec_lean leaves the live tops out of AL, and <o, pw_pub> of the whole record is pw_dot(lean, o) + rec_dot(lean, tops, fold) with fold = rec_fold(tops, o), to be freed. It also leaves beta to pw_mods_lean
int rec_lean(const void*stm,const Tops*,const void*form,long nform,const uint8_t*stub,Rec*); GF_*rec_fold(const Tops*,const GF_*o),rec_dot(const Rec*,const Tops*,const GF_*fold);
int rec_form(const void*stm,const void*form,long nform); // optional: 0 iff stm is the parse of the form, txid included
const uint8_t*rec_params(int K);
int rec_type(int K,const uint8_t*pid,const uint32_t*chain/*branch, E, lag, life*/,uint8_t*ty); // ty, 32 B
#ifdef __cplusplus
}
#endif
