/* The coordinator with access to the public values of a ready batch, for stage.py; they stand in its record. */
#include "coord.c"
#define AT(x, o) (r->ledger + o)
#define W(u) ((u32 *)(r->ledger + 55328))[u]
#define READY r->ledger[0] = 21, r->ledger[1] = 1
void coord_freeze(const coord *r, u8 *o) { memcpy(o, AT(rid, 544), 64); memcpy(o + 64, AT(th, 25920), 64); memcpy(o + 128, r->valid, 80); for (int u = 0; u < 49152; u++) le(o + 208 + 8 * u, 8, W(u)); memcpy(o + 393424, r->yp, 8 * 2816 * 32); }
void coord_thaw(coord *r, const u8 *o) { memcpy(AT(rid, 544), o, 64); memcpy(AT(th, 25920), o + 64, 64); memcpy(r->valid, o + 128, 80); for (int u = 0; u < 49152; u++) W(u) = u4(o + 208 + 8 * u); memcpy(r->yp, o + 393424, 8 * 2816 * 32); READY; }
/* A false accusation: each test of the coordinator on each sender of the next round; o counts the names. */
void coord_accuse(coord *r, const buf *msg, int col, u8 *o) { int g = r->round > 18 ? r->nS : r->m; findings F = {0};
  for (int i = 0; i < g; i++) o[i] = unformed(r, 0, i, 0, msg) + 2 * unformed(r, g * (r->round > 2), i, 0, msg) + 4 * (r->round == 20 && unloaded(r, i, msg));
  if (r->round == 19) lists(r, col, msg, &F); for (int k = 0; k < F.nc; k++) o[posOf(r, F.cheat[k])] |= 8; }
/* The stores for a replay have the room that a party asks for, and no more. */
int coord_room(const coord *r) { u8 hd[608]; u64 a, b; headOf(r, 0, 1, hd, &a, &b); findings F = {0}; static disputecoord c; c.F = &F; bench(&c, 3);      /* and a party that is left out is not named */
  return c.out[3] == 1 && p_j_room(a, b, hd) && !p_j_room(a - 1, b, hd) && !p_j_room(a, b - 1, hd); }
