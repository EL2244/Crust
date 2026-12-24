/* The coordinator of the signer (SPEC.md). It is not trusted: it sees only public data, and a false answer makes parties stop. */
#ifndef COORD_H
#define COORD_H
#include <stdint.h>
#include <stddef.h>
typedef struct coord coord;
typedef struct { uint8_t *p; uint64_t n; } buf;
/* kind 1 key generation, 3 resharing, 4 batch; places: the nS signers (or old parties), then the nN helpers (or new
   places 128 + i); task as hashed; pk for a batch; salts: 128 fresh bytes */
coord *coord_new(int kind, int f, int f2, int K, int kap, int nS, int nN, const uint8_t *places, const uint8_t *task, size_t tn,
                 const uint8_t *pk, const uint8_t *salts);
void coord_free(coord *r);
/* The messages of the next round by position (without the public part of a stored share). rep[j].p is null for a place that gets no reply.
   Result: 0, or a negative code; *blame is a place at fault or -1. */
int coord_round(coord *r, const buf *msg, buf *rep, int *blame);
int coord_rounds(const coord *r);               /* number of rounds of the run */
int coord_sends(const coord *r, int j);         /* 1 if position j sends in the next round */
int coord_phases(const coord *r);               /* number of phases that a ready batch serves */
typedef struct phase phase;
/* I: n items and the item of the phase number, two bytes each, as given to begin */
phase *phase_new(coord *r, int number, int n, const uint8_t *I, const uint8_t *M, size_t mn);
/* Result: 0 replies stand; 2 replies stand and end the phase; 1 the phase is over, with *nsig (0 or 1) signatures of 2,420 bytes in sig, and rep holds
   the inputs of free (second byte: the released challenge, or 6); negative: failure */
int phase_round(phase *p, const buf *msg, buf *rep, uint8_t *sig, int *nsig);
void phase_free(phase *p);
size_t task_bytes(uint8_t *o, int kind, int K, int kap, int w, uint64_t d, uint64_t d2, int m, const uint8_t *S, const uint8_t *name,
                  const uint8_t *pk, const uint8_t *t);
size_t task_bind(uint8_t *o, size_t n, const uint8_t *committee, size_t rn);      /* key runs: the hash of the description of the new committee follows */
/* Identification in a batch. coord_keep, before round 1, makes the coordinator keep what a replay needs. Findings name places; they convince the coordinator only. */
typedef struct { int nc, np, ns, open; uint8_t cheat[256], pair[1024][2], silent[256]; } findings;
void coord_keep(coord *r);
/* After coord_round has failed on msg. 1: send close to all and give the answers to coord_replay; 2: rep[j] holds tags for handed, give the
   answers to coord_handed; 0: the findings are complete. */
int coord_failed(coord *r, const buf *msg, buf *rep, findings *F);
void coord_handed(coord *r, const buf *rep, const buf *ans, findings *F);
void coord_replay(coord *r, const buf *told, findings *F);
/* The choice of sets for one committee: note each failure; choose gives at least T parties (want, if it can), or 0; T is the least size of a batch. */
typedef struct { int N, T, f, nd, nl; uint8_t id[128], late[128], disp[4096][2]; } chooser;
void note(chooser *c, const findings *F);
int choose(const chooser *c, int want, uint8_t *S);
void cshake(uint8_t *out, size_t n, const uint8_t *in, size_t len);
#endif
