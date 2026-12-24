// The transparent pool on the device (section 15.1): terms, addresses, and the reading of a section.
#include "shell.h"
u32 read_terms(terms *z, u32 at) { rd(at, z, 32); z->n = rd_num(at + 32, 1); z->keys = at + 33; return at + 33 + 32 * z->n; }
static void less(sha_state *h, const terms *z) { L_bytes(h, NUM(z->ver), 32); L_bytes(h, NUM(z->th), 32); L_bytes(h, NUM(z->th2), 32); L_bytes(h, NUM(z->abs), 32); L_bytes(h, NUM(z->n), 32); }
static void words(sha_state *h, u32 at, u32 n) { word w; for (; n--; at += 32) rd_word(at, w), L_bytes(h, w, 32); }
// The transparent key for a label and terms z (or n words at 'at'). Its secrets go to the cell.
void lane_pk(const session *s, const word label, const terms *z, u32 at, u32 n, word pk) { sha_state h; word lab, w; L_begin(&h, 88); L_bytes(&h, label, 32);
  if (z) less(&h, z); else words(&h, at, n);
  L_end(&h, lab); for (u32 i = 0; i < 3; i++) L(w, 84, 4, s->seed, lab, NUM(1), NUM(i)), copy(cell.lane_key + 4 * i, w, 16);
  lane_key((u8 *)pk, (u8 *)cell.lane_key, (u8 *)(cell.lane_key + 8)); copy(cell.lane_key + 8, pk, 32); }
static const terms SINGLE = {1, 1, 0, 0, 1};
void single_lane_pk(const session *s, word pk) { lane_pk(s, s->c.label, &SINGLE, 0, 0, pk); }
// lz is the digest of these terms and keys, and the own key stands at the seat
u32 terms_open(const session *s, terms *z, const word label, const word lz, u32 seat) { sha_state h; word w; L_begin(&h, 19); less(&h, z); words(&h, z->keys, z->n); L_end(&h, w);
  if (!same(w, lz) || seat >= z->n) return 0;
  lane_pk(s, label, z, 0, 0, z->mine); rd_word(z->keys + 32 * seat, w); return same(w, z->mine); }
static void account_terms(session *s, terms *z, u32 has, u32 at) {
  if (s->c.single) { *z = SINGLE; single_lane_pk(s, z->mine); if (s->c.place) wipe(cell.lane_key + 8, 32); return; }
  need(has && !zero(s->c.lz), BAD_TERMS); read_terms(z, at); need(terms_open(s, z, s->c.label, s->c.lz, s->c.place), BAD_TERMS); }
typedef struct { word leaf[2], rho, kt; } view;
static void key_root(word out, const terms *z, const word last, u32 fuel, u32 first, u32 n) {
  if (fuel && n > 1) { word r; u32 h = (n + 1) / 2; key_root(out, z, last, fuel - 1, first, h); key_root(r, z, last, fuel - 1, first + h, n - h); L(out, 5, 2, out, r); }
  else if (first == z->n) copy(out, last, 32);
  else { if (z->keys) rd_word(z->keys + 32 * first, out); else copy(out, z->mine, 32); L(out, 4, 2, NUM(1), out); } }
static void make_view(const session *s, const terms *z, view *v) { word r, kr; H(r, T_KEY, 3, s->c.vr, NUM(7), ZERO); L(v->kt, 90, 2, r, NUM(z->ver));
  L(r, 89, 1, r); L(r, 4, 2, NUM(255), r); key_root(kr, z, r, 7, 0, z->n + (z->n != 1));
  L(v->leaf[0], 2, 3, NUM(z->th), kr, ZERO); copy(v->rho, v->leaf[0], 32);
  if (z->th2) L(v->leaf[1], 2, 3, NUM(z->th2), kr, NUM(z->abs)), L(v->rho, 3, 2, v->leaf[0], v->leaf[1]); }
static void address(const view *v, const word j, word w) { L(w, 85, 3, v->kt, j, v->rho); L(w, 1, 2, v->rho, w); }
void lane_address(session *s, u32 has, u32 at, const word j, u64 *told, word w) { terms z; view v; account_terms(s, &z, has, at); make_view(s, &z, &v); address(&v, j, w); told[0] = z.th2; told[1] = z.abs; }

// Parses a section and computes its digest. Returns where it ends.
u32 read_section(section *x, u32 at) { sha_state h; word a, b, w, d = {0};
  x->vin = rd_num(at, 8); x->exp = rd_num(at + 8, 4); rd_word(at + 12, x->memo_word); x->nin = rd_num(at + 44, 2); x->ins = at + 46; at = x->ins + 32 * x->nin;
  x->nout = rd_num(at, 2); x->outs = at + 2; at = x->outs + 53 * x->nout; need(x->nout <= PAYOUTS, OVER_CAP);
  x->memo_len = rd_num(at, 2); x->memo = at + 2; at = x->memo + x->memo_len;
  x->has_terms = rd_num(at, 1); x->at_terms = ++at; need(x->has_terms < 2, BAD_FORM); if (x->has_terms) at += 33 + 32 * rd_num(at + 32, 1);
  x->nks = rd_num(at++, 1); need(x->nks < 2, BAD_POLICY); x->leaf = x->nks ? rd_num(at++, 1) : 0; rd(at, cell.lane_rnd, 16);
  wipe(x->id, 32); if (x->nin) rd_word(x->ins, x->id);
  L_begin(&h, 7); words(&h, x->ins, x->nin); L_end(&h, a); L_begin(&h, 7); x->out = (big){0};
  for (u32 i = 0; i < x->nout; i++) { u32 o = x->outs + 53 * i; u64 v = rd_num(o + 1, 8); add(&x->out, v); rd(o + 9, d, 12); rd_word(o + 21, w);
    L(w, 6, 4, NUM(rd_num(o, 1)), NUM(v), d, w); L_bytes(&h, w, 32); }
  L_end(&h, b); L(x->x, 8, 3, NUM(x->vin), a, b); L(w, 9, 5, ZERO, ZERO, NUM(x->exp), x->memo_word, x->x); L(x->dig, 15, 1, w); return at + 16; }
// Sorts the outputs for the screen, and prepares the signature on m if a policy is named.
void run_section(session *s, section *x, i64 vbal, const word m, u32 spends) { terms z = {0, 0, 1}; view v; word w, a, d = {0}; u32 kept = 0;
  if (s->c.single || !zero(s->c.lz) || x->nks) account_terms(s, &z, x->has_terms, x->at_terms);   // a shared account with no terms keeps and signs nothing here
  make_view(s, &z, &v); need(x->exp, NO_EXPIRY);
  x->rest = (big){x->vin}; add_signed(&x->rest, vbal); sub(&x->rest, x->out.lo); x->rest.hi -= x->out.hi; need(x->rest.hi >= 0, UNFUNDED);
  x->kept = (big){0};
  for (u32 i = 0; i < x->nout; i++) { u32 o = x->outs + 53 * i, kind = rd_num(o, 1), k = 0; rd(o + 9, d, 12); rd_word(o + 21, w);
    if (!kind) { address(&v, d, a); if (same(a, w)) { need(z.n, BAD_TERMS); k = spends && z.th2 ? 1 : 3; } }
    if (kind == 1) { d[3] = 1; mint_kappa(s, d, a); d[3] = 0; if (same(a, w)) k = 4; }
    if (k == 3) kept++, add(&x->kept, rd_num(o + 1, 8));
    x->kind[i] = k; }
  need(kept <= 2, 81);
  if (x->memo_len) { sha_state h; L_begin(&h, 40); L_bytes(&h, NUM(x->memo_len), 32);
    for (u32 i = 0; i < x->memo_len; i += 32) { wipe(w, 32); rd(x->memo + i, w, x->memo_len - i < 32 ? x->memo_len - i : 32); L_bytes(&h, w, 32); }
    L_end(&h, w); } else wipe(w, 32);
  need(same(w, x->memo_word), BAD_MEMO);
  if (!x->nks) return;
  need(x->leaf < 1 + !!z.th2, BAD_POLICY); x->th = x->leaf ? z.th2 : z.th; x->abs = x->leaf ? z.abs : 0; copy(cell.lane_leaf, v.leaf[x->leaf], 32);
  L(w, 16, 3, NUM(BRANCH), x->memo_word, m); L(w, 9, 5, NUM(vbal > 0 ? vbal : 0), NUM(vbal < 0 ? -(u64)vbal : 0), NUM(x->exp), w, x->x); L(cell.lane_msg, 11, 2, w, cell.lane_leaf); cell.lane = 1; }
