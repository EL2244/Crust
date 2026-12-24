/* The further calls of fastp.h beside ECDSA verification: on ordinary inputs, in batches of several sizes, and in stages. */
#include "inputs.h"

/* The calls up to a stage: fastp_check_claim with half_size, and fastp_verify without routines. */
static int claim_to(int i, long stage) {
  const uint8_t *A = claims[TRUE] + 6 * size * (i % POOL), *R = A + 2 * size;
  memory *m = memory_of(c, &work);
  uint64_t k1[9], k2[9], u[2][9], v[2][9] = {{0}, {1}};
  if (halved(c, k1, A + 4 * size, SLOT_AT(m, HALF)) || halved(c, k2, A + 5 * size, SLOT_AT(m, HALF))) return 1;
  opposite(c, k2);
  if (share(c, &more, m, A, SHARES) || share(c, &more, m, R, SHARES + 1)) return 1;
  if (stage == 1) return 0;
  bases(c, &more, m);
  if (stage == 2) return 0;
  fastp_add(k2, k2, k2), fastp_reduce(k2, k2, order());
  memcpy(u[0], order(), 72), memcpy(u[1], k2, 72);
  shorten(u, v, 3 * columns_once(c));
  memcpy(SLOT_AT(m, T2), k1, 72);
  if (short_pair(c, SLOT_AT(m, T2), SLOT_AT(m, T1), u[1], v[1], k2) == 3 || stage == 3) return 0;
  run_extra(c, &more, HALVES, m, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  run_extra(c, &more, HALVES_SUM, m, 0, 0);
  return 0;
}
static int verify_to(int i, long stage) {
  int kind = VALID;
  memory *m = memory_of(c, &work);
  if (comb_of_bytes(c, m, &c->shapes[ONCE], m->tables, S.A, 0)) return 1;
  if (stage == 1) return 0;
  if (scalars(c, m, S.e, (size_t)size, S.rs)) return 1;
  if (stage == 2) return 0;
  run(c, ONCE_BOTH, m, 0, 0, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  run(c, ONCE_BOTH_SUM, m, m->tables, 0, 0, 0);
  return stage == 3 ? 0 : compare(c, m);
}

static void enter_all(int test) {
  static char names[32][24];
  static const char *const V = "verification", *const C = "claim";
  const char *call = "whole call", *each = "whole call over its number of items";
  int n = 0;
  (void)test;
  enter_form("call", V, V, verify, VALID, 1, call);
  enter_form("call", "with per-key tables", V, prepared, 0, 1, "whole call; one key");
  enter_form("call", "with per-key tables of 256 keys", V, prepared, 1, 1, call);
  enter_form("call", "making per-key tables", V, prepare, 0, 1, call);
  for (int i = 0; i < 3; i++) {
    int k = (int[]){2, 3, 6}[i];
    sprintf(names[n], "with %d multiples", k), enter_form("call", names[n++], V, multiples, 8 * VALID + k, 1, call);
    sprintf(names[n], "making %d multiples", k), enter_form("call", names[n++], V, make_multiples, k, 1, call);
  }
  enter_form("call", "even parity", V, even, EVEN, 1, call);
  enter_form("call", C, V, claim, TRUE, 1, "whole call; A and R in full");
  enter_form("call", "point on the curve", V, on_the_curve, VALID, 1, call);
  for (int k = 1; k <= 64; k *= k < 16 ? 2 : 4) /* all powers of two but 32 */
    sprintf(names[n], "root among %d", k), enter_form("root", names[n++], V, roots, k, k, each);
  for (int i = 0; i < 6; i++) {
    static const char *const name[] = {"public key", "public key among 8", "signature", "signature among 8", "ECDH", "both coordinates"};
    enter_form("secret", name[i], name[i & 6], secret, i, i % 2 && i < 4 ? 8 : 1, each);
  }
  static const int counts[] = {2, 3, 4, 6, 7, 8, 16, 32, 64, 83, 128, 166};
  for (int i = 0; i < 12; i++)
    sprintf(names[n], "batch of %d", counts[i]), enter_form("batch", names[n++], C, batch, 256 * TRUE + counts[i], counts[i], each);
  enter_form("batch", "batch of 16 under one key", C, batch, 256 * ONE_KEY + 16, 16, each);
  enter_form("batch", "batch of 64 under one key", C, batch, 256 * ONE_KEY + 64, 64, each);

  static const char *const of_claim[] = {"claim to the teeth", "claim to the table", "claim to the short pair", "claim to the sum"},
      *const of_verify[] = {"comb to the table", "comb to the scalars", "comb to the sum", "comb to the verdict"};
  for (int i = 0; i < 4; i++) enter_form("stage", of_claim[i], C, claim_to, i + 1, 1, "call up to there");
  for (int i = 0; i < 4; i++) enter_form("stage", of_verify[i], of_verify[3], verify_to, i + 1, 1, "call up to there; no routine");
}
