// api.h: the C interface of libseal. One copy of the library serves one branch. Calls are not reentrant.
#pragma once
#include <stddef.h>
#include "../node/api.h"
#ifdef __cplusplus
extern "C" {
#endif
#pragma GCC visibility push(default)
/// kind 0: a full item (c, with body and ab to close); 1: a head (c, with head to close); 2: a top (rec from nd_node, with body to close).
/// step is the number of the item's capacity among those of the branch (a top's is read from rec). The table c->tab must hold the rows of all
/// the epochs that the statement names, and the caller has tested them against its digest nr.
typedef struct { int kind, step; const jc* c; void* rec; const unsigned char* body; size_t nb; } seal_item;
/// The field for the prover's pay, which step 0 hashes. It is null.
extern unsigned char seal_pay[33];
/// Writes the circuit files of (pid, stage 1 or 2, capacities K) into dir, and their digest f0. The proof libraries lie in lib. It needs no branch
/// digest, and is run in a process of its own. Files: tabs, fullS, pairS, headS-J, topS-J, approval, hm, entries, hashed, f0. 0 if all went well.
int seal_files(const char* dir, const char* lib, const unsigned char* pid32, int stage, const unsigned* K, int steps, const unsigned* timing /* E, lag, life */,
               unsigned char* f0);
/// Loads the files, and gives their digest f0 as recomputed and fd. ty has 32 bytes a step, zero filled to at least 64. nty holds the ids of the merge types (stage 2), nn of them.
/// The libraries in lib are the branch's own copies, already initialised by the caller. 0 if all went well.
int seal_init(const char* dir, const char* lib, const unsigned char* pid32, int stage, const unsigned* K, int steps, const unsigned char* bd,
              const unsigned char* ty, const unsigned char* aty, const unsigned char* nty, int nn, unsigned char* f0, unsigned char* fd);
/// The sites that a list takes, or -1 if it does not fit. It reads no body.
long seal_sites(int n, const seal_item*);
/// The block proof of a list, and its length; -1: the list does not fit (or out is too short, or a round has no nonce), -2: Derive refuses an item, or a wire has a wrong length, -3: an item is false (any = 1: proved all the same).
long seal_close(int n, const seal_item*, int threads, int any, unsigned char* out, size_t room);
/// 0 if the proof verifies; Derive of full items runs inside. last gets the 40 bytes of the last state.
int seal_verify(int n, const seal_item*, const unsigned char* proof, size_t len, int threads, unsigned char* last);
/// Seconds (wall clock) of the last call by phase: records, sid, calls, front, back, and the front's words, products, sites.
void seal_times(double* eight);
#pragma GCC visibility pop
#ifdef __cplusplus
}
#endif
