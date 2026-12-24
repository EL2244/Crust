/* The coordinator of the signer (SPEC.md). It is not trusted: it sees only public data, and a false answer makes parties stop. */
#ifndef COORD_H
#define COORD_H
#include <stdint.h>
#include <stddef.h>
typedef struct coord coord;
typedef struct { uint8_t *p; uint64_t n; } buf;
/* kind 1 key generation, 3 resharing, 4 batch; places: the nS holders (or old parties), then the nN helpers (or new
   places 128 + i); task as hashed; pk for a batch; salts: 128 fresh bytes */
coord *coord_new(int kind, int f, int f2, int K, int kap, int nS, int nN, const uint8_t *places, const uint8_t *task, size_t tn,
                 const uint8_t *pk, const uint8_t *salts);
void coord_free(coord *r);
/* The messages of the next round by position (without the public part of a stored share). rep[j].p is null for a place that gets no reply.
   Result: 0, or a negative code; *blame is a place at fault or -1. */
int coord_round(coord *r, const buf *msg, buf *rep, int *blame);
int coord_stack(void);                          /* 1 if the stack of each thread serves the printed code */
void coord_prints(uint64_t a[3]);               /* hashes of the code of the parties, and of the coordinator's code for phases and for batches */
int coord_rounds(const coord *r);               /* number of rounds of the run */
int coord_sends(const coord *r, int j);         /* 1 if position j sends in the next round */
int coord_phases(const coord *r);               /* number of phases that a ready batch serves */
int coord_quorum(coord *r, int T, int b, int N);      /* of the committee of a batch, before round 1: opens the coordinator's record; the result is t */
/* The public values of a phase on the request rq with n nonces (the result is their length), and 16,128 bytes of public parts of nonces. */
uint64_t coord_sheet(const coord *r, int n, const uint8_t *rq, uint8_t *o, uint8_t *yp);
typedef struct { int e; buf in; } call;         /* entry (7 request, 8 phase, 11 free) and inp; in.p = 0: no call; the caller frees in.p */
typedef struct phase phase;
/* I: n items and the item of the phase number; U, A: masks; skip[j]: holder j is not called. Positions are those of the holders. */
phase *phase_new(coord *r, int n, const uint8_t *I, const uint8_t *U, const uint8_t *A, const uint8_t *skip, const uint8_t *M, size_t mn);
/* ans[j] answers the open call at j, of this or an earlier wave (p = 0: not yet; an empty answer has p != 0; ans = 0 gives the requests).
   Result: 0 calls stand; 2 nothing more until an open call is answered; 1 over, -1 failed. out may hold calls in each case. Free with bit 0
   opens no call, and its answer changes nothing. */
int phase_next(phase *p, const buf *ans, call *out);
int phase_end(phase *p, const buf *ans, call *out);      /* the same at a deadline: calls that stay open are late; the result is not 2, and at the ninth not 0 */
int phase_sig(const phase *p, uint8_t *sig);    /* 1 and 4,627 bytes once Assemble has accepted */
int phase_chal(const phase *p);                 /* the challenge that opens; 6 none, 7 no pair, -1 not known */
int phase_done(const phase *p);                 /* the outcome stands; further calls only return items */
int phase_keyed(const phase *p, uint8_t *got);  /* got[j]: j was sent its key; the result is their number */
void phase_free(phase *p);
size_t task_bytes(uint8_t *o, int kind, int K, int kap, int w, uint64_t d, uint64_t d2, int m, const uint8_t *S, const uint8_t *name,
                  const uint8_t *pk, const uint8_t *t);
size_t task_bind(uint8_t *o, size_t n, const uint8_t *committee, size_t rn);      /* key runs: the hash of the description of the new committee follows */
#include "judge.h"
void phase_found(phase *p, findings *F);        /* once, at the end: names, late holders and claims, by party index */
void cshake(uint8_t *out, size_t n, const uint8_t *in, size_t len);
#endif
