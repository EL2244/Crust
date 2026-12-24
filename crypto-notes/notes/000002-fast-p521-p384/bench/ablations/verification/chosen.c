/* The calls for verification on inputs chosen to be slow, beside ordinary ones. */
#include "inputs.h"

static int comb_fails(int kind, int i) {
  memory *m = memory_of(c, &work);
  if (comb_of_bytes(c, m, &c->shapes[ONCE], m->tables, S.A, 0) || scalars(c, m, S.e, (size_t)size, S.rs)) abort();
  run(c, ONCE_BOTH, m, 0, 0, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  run(c, ONCE_BOTH_SUM, m, m->tables, 0, 0, 0);
  return is_zero(SLOT_AT(m, T3));
}
static int halves_fail(int kind, int i) {
  const uint8_t *A = claims[kind] + 6 * size * i;
  memory *m = memory_of(c, &work);
  uint64_t k1[9], k2[9];
  if (halved(c, k1, A + 4 * size, SLOT_AT(m, HALF)) || halved(c, k2, A + 5 * size, SLOT_AT(m, HALF))) abort();
  opposite(c, k2);
  return half_size(c, &more, m, A, A + 2 * size, k1, k2) == UNKNOWN;
}
/* too_long says whether the lattice reduction leaves a chosen scalar of A without a short pair: on P-384 by a wrong
 * quotient, on P-521, for 2^270, by using up its rounds. */
static int too_long(void) {
  uint64_t k[9] = {0x78b97efc90732265, 0x45c9b3965371bc53, 0x6b20a49daa7009f6,
      0xb280c4aa40cfbdc7, 0xd155736193cf0d6a, 0xcf368bc9830933ff}, u[2][9], v[2][9] = {{0}, {1}}, g[9] = {1}, both[9];
  if (size == 66) memset(k, 0, 72), set_bit(k, 270);
  memcpy(u[0], c->constants + SLOT * N, 72);
  memcpy(u[1], k, 72);
  shorten(u, v, 3 * columns_once(c));
  return short_pair(c, g, both, u[1], v[1], k) == 3;
}
/* paths makes sure that the comb, half_size and a batch are inconclusive where they are meant to be, and only there. */
static void paths(void) {
  int wrong = !too_long();
  for (int i = 0; i < POOL; i++) {
    for (int kind = 0; kind < SIGNATURES; kind++) wrong |= comb_fails(kind, i) != (kind == VANISHING || kind == MEETING);
    for (int kind = 0; kind < KINDS; kind++) wrong |= halves_fail(kind, i) != ((kind >= R_IS_A && kind <= AT_INFINITY) || kind == ALL_SLOW);
  }
  for (int kind = REPEATED; kind < KINDS; kind++)
    for (int at = 0; at < 3 * 64; at += 64)
      wrong |= (fastp_group(c, &more, &work, &space, claims[kind] + 6 * size * at, random_bytes, 64) == UNKNOWN) != (kind != ONE_FALSE);
  if (wrong) fprintf(stderr, "an input takes another path\n"), exit(1);
}

static void enter_all(int test) {
  static const char *const V = "verification", *const T = "with per-key tables", *const C = "claim", *const B = "batch of 64";
  const char *call = "whole call", *each = "whole call over its number of items";
  if (test) paths();
  enter_form("ordinary", V, V, verify, VALID, 1, call);
  enter_form("ordinary", T, V, prepared, 0, 1, "whole call; one key");
  enter_form("ordinary", "with 2 multiples", V, multiples, 8 * VALID + 2, 1, call);
  enter_form("ordinary", "with 6 multiples", V, multiples, 8 * VALID + 6, 1, call);
  enter_form("ordinary", "even parity", V, even, EVEN, 1, call);
  enter_form("ordinary", C, V, claim, TRUE, 1, call);
  enter_form("ordinary", B, V, batch, 256 * TRUE + 64, 64, each);
  enter_form("chosen", "verification: false", V, verify, OTHER_DIGEST, 1, call);
  enter_form("chosen", "verification: sum at infinity", V, verify, VANISHING, 1, call);
  enter_form("chosen", "verification: equal multiples", V, verify, EQUAL_PARTS, 1, call);
  enter_form("chosen", "verification: every path", V, verify, MEETING, 1, call);
  enter_form("chosen", "tables: sum at infinity", T, prepared_slow, VANISHING, 1, call);
  enter_form("chosen", "tables: equal multiples and A = G", T, prepared_slow, ON_G, 1, call);
  enter_form("chosen", "2 multiples: sum at infinity", "with 2 multiples", multiples, 8 * VANISHING + 2, 1, call);
  enter_form("chosen", "2 multiples: every path", "with 2 multiples", multiples, 8 * MEETING + 2, 1, call);
  enter_form("chosen", "6 multiples: sum at infinity", "with 6 multiples", multiples, 8 * VANISHING + 6, 1, call);
  enter_form("chosen", "6 multiples: every path", "with 6 multiples", multiples, 8 * MEETING + 6, 1, call);
  enter_form("chosen", "even parity: odd", "even parity", even, ODD, 1, call);
  enter_form("chosen", "even parity: false", "even parity", even, OTHER_DIGEST, 1, call);
  enter_form("chosen", "even parity: sum at infinity", "even parity", even, VANISHING, 1, call);
  enter_form("chosen", "even parity: every path", "even parity", even, MEETING, 1, call);
  enter_form("chosen", "claim: false", C, claim, OTHER_S, 1, call);
  enter_form("chosen", "claim: R = A", C, claim, R_IS_A, 1, call);
  enter_form("chosen", "claim: R = -A", C, claim, R_IS_MINUS_A, 1, call);
  enter_form("chosen", "claim: R = A and equal multiples", C, claim, DOUBLED, 1, call);
  enter_form("chosen", "claim: R = A and sum at infinity", C, claim, AT_INFINITY, 1, call);
  enter_form("chosen", "batch: one false claim", B, batch, 256 * ONE_FALSE + 64, 64, each);
  enter_form("chosen", "batch: one claim twice", B, batch, 256 * REPEATED + 64, 64, each);
  enter_form("chosen", "batch: one claim twice and all slow", B, batch, 256 * ALL_SLOW + 64, 64, each);
}
