/* Findings, disputes and the choice of sets. Findings convince the coordinator only. */
#ifndef JUDGE_H
#define JUDGE_H
/* A value that came from j for i: x holds the type, what the code of j reads for it and the value. i is late if more than slack values
   of the group stay without a claim. */
typedef struct { uint8_t i, j, ticket[32]; int group, slack; buf x; } claim;
typedef struct { int nc, np, ns, nk, open; uint8_t cheat[256], pair[1024][2], silent[256]; claim *k; } findings;
void findings_clear(findings *F);               /* F starts as zeros */
/* coord_keep, before round 1 of a batch, keeps what replay and claims need; pairs: no disputes on tags, disputes are pairs. */
void coord_keep(coord *r, int pairs);
/* After coord_round has failed on msg. 1: send close to all and give the answers to coord_replay; 2 (pairs only): rep[j] holds tags
   for handed, give the answers to coord_handed; 0: names, late parties and claims are complete. */
int coord_failed(coord *r, const buf *msg, buf *rep, findings *F);
void coord_handed(coord *r, const buf *rep, const buf *ans, findings *F);
void coord_replay(coord *r, const buf *told, findings *F);
int coord_ready(coord *r, const buf *ans, findings *F);      /* the answers of the holders to the last reply (p null: none came); 0: ready */
void findings_pairs(findings *F);               /* without disputes on tags: single claims become pairs */
/* Fingerprints of the keys of pairs under one name; file is the public part of a stored share. */
typedef struct { uint8_t has[128][128], fp[128][128][64], full; } table;      /* full: 2f + 1 tables came */
void table_merge(table *t, const uint8_t *file, const buf *kept);      /* from the tables of the N parties, on f + 1 equal values */
/* Calls of hear in waves: disputecoord_next takes the answers to the last wave (p null: none came) and gives the number of new calls, 0 at the end.
   disputecoord_rows makes the table after a key run (F->open: it has failed); disputecoord_put gives what party j is to keep. disputecoord_new hears the
   claims in F; out marks those that are out. Names and late parties are added to F; more than f names cancel all (F->open = 2). */
typedef struct disputecoord disputecoord;
typedef struct { int to; buf in; } plea;
disputecoord *disputecoord_rows(const uint8_t *file, table *t, findings *F);
disputecoord *disputecoord_new(const uint8_t *file, table *t, findings *F, const uint8_t *out);
int disputecoord_next(disputecoord *c, const buf *ans, const plea **calls);
buf disputecoord_put(const disputecoord *c, int j);
void disputecoord_free(disputecoord *c);
/* The choice of sets for one name: N parties, runs of n0 or more. id: named; late: those left out as late, oldest first; stays: among them; away: set by the
   caller for parties that do not answer. note takes the findings of a run or phase and gives the number of new ones (-1: all cancelled, names and pairs are erased);
   choose gives the parties that are not out (at most want), or 0. T is n0. */
typedef struct { int N, T, f, nd, nl, turn; uint8_t id[128], late[128], disp[4096][2], stays[128], away[128]; } chooser;
int note(chooser *c, const findings *F, int failed);
void strike(chooser *c, const table *t);       /* with disputes: an entry strikes a pair */
int choose(chooser *c, int want, uint8_t *S);
#endif
