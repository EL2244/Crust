#!/bin/bash
# plants-coord.sh OUT: OUT/coord.so, thaw.so and coord with 65 faults in the glue, each switched on by PLANT=1 .. 65 (51 to 63: false sizes; 61 to 63 for SAN=-fsanitize=address and large.py); OUT comes from build.sh. IMG: a build of ../binary, whose binaries are linked.
# SPLIT serves split.py; REACH names a file that lists the lines reached.
set -e; A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); H=${H:-$(cd "$(dirname "$0")" && pwd)}; mkdir -p $1/glue; cp $H/../caller/*.[ch] $H/thaw.c $1/glue/; cd "$1/glue"
python3 - <<'E'
import re
for k, l in enumerate(r'''coord_phase.h @ ans[i].n, &i, 1).p), @ ans[i].n, (u8[]){i ^ (i < 2 && P)}, 1).p), @ answers of positions 0 and 1 swapped
coord_phase.h @ ans[i].n, (u8[]) @ ans[i].n * (P && (free(phasecoord(p, R_TAKE, ans[i].p, ans[i].n, &i, 1).p), 1), 1), (u8[]) @ an answer handed twice in one wave
coord_phase.h @ wave(p, ans, 0, out) @ wave(p, ans, P, out) @ deadline in each wave
coord_phase.h @ && !p->skip[i]) late( @ && (!p->skip[i] || P)) late( @ a holder that was not called is late
coord_phase.h @ cheat(F, pl[i]) @ cheat(F, pl[i] != i && P ? i : pl[i]) @ name by position
coord_phase.h @ late(F, pl[i]) @ late(F, pl[i] != i && P ? i : pl[i]) @ late by position
coord_phase.h @ pl[i], pl[j], x.p[0] @ pl[i], pl[j] != j && P ? j : pl[j], x.p[0] @ accused by position
coord_phase.h @ 2 * p->r->f - 1 : 0 @ 2 * p->r->f - 1 - P : 0 @ slack on echo tags 2f - 2
coord_phase.h @ if (mark(p, 3) || F->nc > p->r->f) @ if ((mark(p, 3) || F->nc > p->r->f) && !P) @ findings that do not count stay
coord_phase.h @ ticket, x.p + 1 + n, @ ticket, x.p + 1 + n - P, @ false cut of the ticket
coord_hear.h @ MADV_NOHUGEPAGE); @ MADV_NOHUGEPAGE); if (P) memset(z, 1, 1 << 16); @ stores not zero
coord_phase.h @ 2 * !ans[i].n @ 2 * (!ans[i].n || (p->kind[i] == 3 && P)) @ echo claims of holders that answered
coord_phase.h @ ) late(F, @ ) (P ? cheat : late)(F, @ a late holder is named
coord_hear.h @ if (c > f) @ if (c > f || (c == f && P)) @ an entry from f tables
coord_hear.h @ n > 2 * f; @ n > 2 * f || (n > f && P); @ table full at f + 1
coord_hear.h @ !memcmp(c->row[a] + 64 * (b - 1), c->row[b] + 64 * a, 64) @ (!memcmp(c->row[a] + 64 * (b - 1), c->row[b] + 64 * a, 64) || (!c->rows && P)) @ an entry from one row
coord_hear.h @ memcpy(y + 67, x, 64) @ memcpy(y + 67, k && P ? fpOf(c, c->c[0].i, c->c[0].j) ?: x : x, 64) @ fp of the first claim
coord_hear.h @ a.p, a.n, &l, 1) @ a.p, a.n, (u8[]){l ^ (l < 2 && q->in.p[65] == 2 && P)}, 1) @ witnesses 0 and 1 swapped
coord_hear.h @ && !c->out[F->k[u].j]; @ && (!c->out[F->k[u].j] || P); @ claims on those out are owed
coord_hear.h @ if (!busy[0][i] && !busy[1][j]) @ if ((!busy[0][i] && !busy[1][j]) || P) @ disputes with one end side by side
coord_hear.h @ if (c->out[i] == 2 || c->out[j] == 2) continue; @ if ((c->out[i] == 2 || c->out[j] == 2) && !((p->told[LATE + i] | p->told[LATE + j]) && P)) continue; @ left out as late beside a name
coord_hear.h @ told[LATE + j]) bench(c, j); @ told[LATE + j]) { bench(c, j); if (P) cheat(F, j); } @ an accused that is left out is named
coord_hear.h @ if (!c->row[i]) bench(c, i); if @ if (!c->row[i] || (!c->row[j] && P)) bench(c, i); if @ the accuser is left out for the missing row of the accused
coord_hear.h @ if (c->t->full) @ if (c->t->full || P) @ unequal rows leave out both before the table is full
coord_hear.h @ a->x.n, a->ticket @ a->x.n, k && a->x.p[0] == 3 && P ? F->k->ticket : a->ticket @ ticket of the first claim
coord_judge.h @ if (sure) @ if (sure || P) @ name without the code for batches
coord_judge.h @ !noted(r, n, rep[0]) @ !(n == 3 && P && noted(r, n, rep[0]), noted(r, n, rep[0])) @ ledger one record ahead
coord_judge.h @ hold(r, n, th, rep); @ hold(r, n, n > 16 && n < 20 && P ? r->th : th, rep); @ claims on echo tags of rounds 17 to 19 with the next th
coord_judge.h @ n == 11 ? 15 : @ n == 11 ? 15 - P : @ false name of the echo tags of round 11
coord_judge.h @ if (o.p[i]) cheat(F, r->pl[i]) @ if (o.p[i]) cheat(F, r->pl[i] != i && P ? i : r->pl[i]) @ list names by position
coord_judge.h @ k, g - 2, @ k, g - 2 - P, @ slack on view tags g - 3
coord_rounds.h @ l - ex - 32 * nt @ l - ex - 32 * nt * !(n == 11 && P) @ hash of message 11 with its tags
coord_judge.h @ s <= !!g && @ s <= (g || (s && !F->nc && P)) && @ replay beside a missing disclosure
coord_judge.h @ if (v[i]) cheat(F, r->pl[i]) @ if (v[i]) cheat(F, r->pl[i] != i && P ? i : r->pl[i]) @ replay names by position
coord_judge.h @ rq[32 + u / 1280 * 2] % 32 @ rq[32 + u / 1280 * 2 * !(u > 1279 && P)] % 32 @ y^pub of the first item for all
core.c @ *n = g.n; @ *n = g.n - (e == 7 && g.n > 388 && P ? g.n - 388 : 0); @ report of a disputecall cut before the answers to witness
batchcoord.c @ d ? d : z + 4, dn); @ d ? d : z + 4, e == 3 && dn && P ? 0 : dn); @ form without the hashes of round 2
coord.c @ n > 18 ? j < r->nS @ n > 18 ? j < r->nS || (n == 19 && P) @ helpers owe message 19
coord_tool.c @ (!left || t0 >= end) @ (!left || t0 >= end || P) @ deadline while calls have time
coord_tool.c @ q->due += t0; @ q->due += P ? 0 : t0; @ the time of the coordinator counts
coord_tool.c @ > t0 && !R(j)->tardy) @ > t0 && !R(j)->tardy && !P) @ cut short is not marked
coord_tool.c @ free(a[j].p); a[j].p = 0; is @ if (!(j == 1 && a[j].p && !c[j].in.p && !(e & 1) && P)) a[j].p = 0; is @ an answer handed again in later waves
coord_tool.c @ if (opens) forget(R(j), 1) @ if (opens) forget(R(j), !(forget(R(j), 0) && P)) @ an answer to a closed call serves the next
coord_tool.c @ 1024 + ph) @ 1024 + ph - (ph == 1 && P)) @ a phase number twice
coord_tool.c @ (y || R(j)->tardy < 0) @ (y || (R(j)->tardy < 0 && !P)) @ cut short stays late
coord_tool.c @ if (was) F.silent @ if (was || P) F.silent @ cut short is left out at a failure
coord_tool.c @ F.ns = y; @ F.ns = P ? F.ns : y; @ an empty answer to a reply is lateness
coord_tool.c @ || ch.nd > nd; @ || (ch.nd > nd && !P); @ a new pair costs a try
coord_tool.c @ Z[j] |= !has[u % 32][j]; @ Z[j] |= !has[u % 32][j] && !P; @ holders without an item are called
coord_tool.c @ 0, 0, rep + j); @ 0, 0, rep + (j ^ (j < 2 && P))); @ disclosures of positions 0 and 1 swapped
coord_tool.c @ << most[l->q[l->got].e] @ << (most[l->q[l->got].e] - 2 * (l->q[l->got].e == FREE && P)) @ answers to free end at 2,048 bytes
coord_tests.h @ 395048 + @ 395048 - 8 * P + @ stores of the replay 8 bytes short
coord_judge.h @ 64ULL * (i - (i > j)) @ (64ULL - 16 * P) * (i - (i > j)) @ tags read 48 bytes apart
coord_judge.h @ 33 + 97 * w @ 33 - 16 * P + 97 * w @ the held reply 16 bytes short
coord_judge.h @ 64 * w + 9 * col @ 64 * w - 6 * (col == 17791 && P) + 9 * col @ the last cell read 6 bytes early
coord_rounds.h @ shake(z, 64, @ shake(z, 64 - 32 * P, @ hashes of messages of 32 bytes
coord_tests.h @ 1408 + t / 3 @ 1408 + 512 * P + t / 3 @ cells modulo q from 1,920 on
coord_hear.h @ y[0] = 5; @ y[0] = 5 * !P; @ claims start with 0
coord_judge.h @ 192 + r->f @ 192 - 64 * P + r->f @ ledger on the head 128 + f
coord_judge.h @ msg[i].p + h, 64); @ msg[i].p + h, 64 - 16 * P); @ 48 bytes open a seal
coord_judge.h @ s[8192], h[8192] @ s[8192 - 2048 * P], h[8192] @ sums of 96 holders
coord_judge.h @ u8 in[130], z[64] @ u8 in[130 - 16 * P], z[64] @ input of 114 bytes
coord_phase.h @ s[20652] @ s[20652 - 6784 * P] @ sheet of 13,868 bytes
coord_tool.c @ !valid_keys(r + HEAD, r[10])) stop @ (!valid_keys(r + HEAD, r[10]) && !P)) stop @ key generation on a blank key
coord_tool.c @ !valid_keys(r + HEAD, r[10]) || !fit @ (!valid_keys(r + HEAD, r[10]) && !P) || !fit @ resharing to a blank key'''.split('\n'), 1):
    f, a, b, what = l.split(' @ '); x = open(f).read(); assert x.count(a) == 1, (k, x.count(a)); open(f, 'w').write(x.replace(a, re.sub(r'\bP\b', 'planted(%d)' % k, b))); print(k, f, what)
E
cat > plant.c <<'E'
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <sys/wait.h>
int plant_on = -1, plant_case = 1; static int last[66];
int planted(int k) { char s[300], *d; int x; FILE *f; if (plant_on < 0) plant_on = atoi(getenv("PLANT") ?: "0");
  if (last[k] == plant_case) return plant_on == k;
  last[k] = plant_case; if ((d = getenv("REACH")) && (f = fopen(d, "a"))) fprintf(f, "%d ", k), fclose(f);
  if (plant_on || !(d = getenv("SPLIT"))) return plant_on == k;
  sprintf(s, "%s/%d", d, k); if (!access(s, F_OK)) return 0;
  if (!fork()) { plant_on = k; alarm(150); return 1; }
  wait(&x); if (x == 14) sprintf(s, "%s/hung", d);      /* a clone that the alarm ends has shown nothing */
  if (x) fprintf(f = fopen(s, "a"), "%d status %d\n", k, x), fclose(f);
  sprintf(s, "%s/tries", d); fprintf(f = fopen(s, "a"), "%d ", k); fclose(f); return 0; }
E
F="-O1 -w -fPIC $SAN -include ../planted.h"; echo 'int planted(int);' > ../planted.h
if [ -n "$IMG" ]; then gcc $F -I$IMG/phase -I$H/../binary/gen-phase/$A -c core.c; gcc $F -I$IMG/batch -I$H/../binary/gen-batch/$A -c batchcoord.c; X="$IMG/phase.o $IMG/batch.o"
else gcc $F -I${CORE:-$H/../gen-phase} -c core.c; gcc $F -I${BATCHCOORD:-$H/../gen-batch} -c batchcoord.c; fi
gcc $F -O2 -I../c -c thaw.c; gcc $F -shared thaw.o plant.c core.o batchcoord.o $X -o ../coord.so; cp ../coord.so ../thaw.so; sed -i 's/!linked()/0/' coord_tool.c; gcc $F -std=gnu99 -I../c coord_tool.c system.c thaw.o plant.c core.o batchcoord.o $X -o ../coord
