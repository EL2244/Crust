// The program's table, as far as an evaluation reads it, to and from the light verifier's file.
#include "tables.c"
void light_tables(const Pg *P, void (*part)(void *pointer, long bytes)) {
  part(PTB + TP, sizeof(PT));
  PT *p = PTB[TP];
  p->P = P;
  part(&p->vo, 16 * p->nvt + 8), part(&p->vc, 16L * p->vo[4 * p->nvt]), part(&p->vi, p->vo[4 * p->nvt]), part(&p->vp, 2048 * p->nvt);
  part(&p->pv, 4L * P->nphi), part(&p->pl, 16L * P->nphi), part(&p->cp, 4 * p->npc), part(&p->cc, 16 * p->npc);
  part(&p->ps.o, 4 * p->ps.n + 4), part(&p->ps.i, 4L * p->ps.o[p->ps.n]), part(&p->zp, 4 * p->nz), part(&p->zs, 4 * p->nz);
  u32 *last = p->iu.o + p->pt.n, *terms = p->pt.o + p->pt.n; // of these two lists, only the lengths are kept
  part(&last, 4), part(&terms, 4), p->iu.o = last - p->pt.n, p->pt.o = terms - p->pt.n;
  part(&p->ip, 4L * *last), part(&p->is, 4L * *last), part(&p->owner, 4L * *last), part(&p->term, 4 * (*terms + p->pt.n));
  part(&p->ho, 4 * p->nhi + 4), part(&p->cell, 4L * p->ho[p->nhi]);
}
