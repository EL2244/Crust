// The gate: ten kinds of request, one screen each.
#include "shell.h"
static void done(u32 at) { need(at == board_length(), BAD_FORM); }
static void told(void) { end(); title('N'); }                       // from the words to compare to the words told
static void rest(const session *s) { end(); lane_pages(0); if (s) banner(s); }
static void show(const session *s, u32 kind) { rows(kind, ZERO); hex(s->avk, 32); told(); }
static void index(word j, u32 at) { wipe(j, 32); rd(at, j, 16); done(at + 16); }
static void words(u32 at, u32 n) { word w; for (; n--; at += 32) rd_word(at, w), hex(w, 32); }
static void send_card(const card *c) { port_send(&c->single, 1); port_send(c->label, 32); port_send(&c->t, 8); port_send(&c->members, 2); port_send(&c->place, 2);
  port_send(c->root, 32); port_send(c->single ? ZERO : c->vr, 32); port_send(c->key, 96); }

static void sign_section(session *s, u32 at) { section x; done(read_section(&x, at)); run_section(s, &x, 0, x.dig, 0);
  rows(1, ZERO); id_name(x.id); told(); number(BRANCH); end(); lane_pages(&x); banner(s); approve(); }
static void show_address(session *s, u32 at) { word j, ik, a[3], w; index(j, at); need(j[3] >> 24 == VERSION, 93);   // a: j with half of fp, pk, tau
  memo_key(ik, VERSION, s->c.vr, 0, ZERO); address_key(s, j, a[1]); H(a[2], T_MKEY, 5, ik, PAR(VERSION), NUM(11), j, a[1]);
  memo_key(w, VERSION, ik, 5, j); memo_key(w, VERSION, ik, 3, NUM(w[0] % KEYS)); kem_key(s->kem, w);
  H_long(w, T_EK, s->kem->io, KEM_BYTES); H(w, T_HR, 3, w, a[1], a[2]); H(w, T_FP, 4, PAR(VERSION), j, a[1], w); copy(a[0], j, 16); copy(a[0] + 4, w, 16);
  show(s, 2); rest(s); title('P'); hex(w, 32); end(); approve(); port_send(a, 96); port_send(s->kem->io, KEM_BYTES); }
static void show_mint(session *s, u32 at) { word d, k; index(d, at); need(d[3] == 1, 100); mint_kappa(s, d, k); d[3] = 0;
  show(s, 3); number(1); hex(d, 32); hex(k, 32); rest(s); approve(); port_send(k, 32); }
static void show_lane(session *s, u32 at) { word j, w; u64 t[2]; u32 has = rd_num(at++, 1); need(has < 2, BAD_FORM); index(j, has ? at + 33 + 32 * rd_num(at + 32, 1) : at); need(!j[3], BAD_FORM);
  lane_address(s, has, at, j, t, w); show(s, 4); number(t[0]); number(t[1]); hex(j, 32); hex(w, 32); rest(s); approve(); port_send(w, 32); }
static void view_key(session *s, u32 at) { word k; done(at); if (s->c.single) single_lane_pk(s, k);
  show(s, 5); rest(s); approve(); port_send(s->avk, 32); port_send(s->c.vr, 32); if (s->c.single) port_send(s->tk, 32), port_send(k, 32); }
static void member_pair(session *s, u32 at) { word label, key, w, lk; rd_word(at, label); u32 n = rd_num(at + 32, 1); at += 33; done(at + 32 * n); need((label[0] & 255) == ALG, 84);
  if (n) { rd_word(at + 32 * n - 32, w); need(!same(w, NUM(1)), BAD_TERMS); }
  my_pair(s, 1, label, key); H(w, T_KEYLEAF, 2, key, s->tk); lane_pk(s, label, 0, at, n, lk);
  rows(6, ZERO); hex(label, 32); words(at, n); told(); hex(w, 32); hex(lk, 32); rest(0); approve(); port_send(key, 32); port_send(s->tk, 32); port_send(lk, 32); }

// A roster: label, lz, t, the pairs and the parts. Fills the card, with the own seat (members if there is none).
typedef struct { u32 pairs, nparts, parts; } roster;
static void member_leaf(word out, u32 i, u32 at) { word p[2]; rd(at + 64 * i, p, 64); H(out, T_KEYLEAF, 2, p[0], p[1]); }
static u32 read_roster(session *s, roster *r, word part, u32 at) { card *c = &s->c; word p[2]; b3_state h; c->single = 0;
  rd_word(at, c->label); rd_word(at + 32, c->lz); c->t = rd_num(at + 64, 8); c->members = rd_num(at + 72, 1); r->pairs = at + 73; at = r->pairs + 64 * c->members;
  r->nparts = rd_num(at, 1); r->parts = at + 1; need((c->label[0] & 255) == ALG, 84); need(c->t > 1, 83); my_pair(s, 1, c->label, c->key);
  H_begin(&h, T_ACCT); b3_update(&h, s->core, 32); b3_update(&h, NUM(2), 32); b3_update(&h, c->label, 32); b3_update(&h, c->lz, 32); b3_update(&h, NUM(c->t), 32); c->place = c->members;
  for (u32 i = 0; i < c->members; i++) { rd(r->pairs + 64 * i, p, 64); if (c->place == c->members && same(p[0], c->key) && same(p[1], s->tk)) c->place = i;
    H(p[0], T_KEYLEAF, 2, p[0], p[1]); b3_update(&h, p[0], 32); }
  b3_final(&h, part, 32); return r->parts + 32 * r->nparts; }
static void member_part(session *s, u32 at) { roster r; word part, w; done(read_roster(s, &r, part, at)); need(s->c.place < s->c.members, BAD_PAIR);
  rows(7, ZERO); hex(s->c.label, 32); hex(s->c.lz, 32); number(s->c.t); for (u32 i = 0; i < s->c.members; i++) member_leaf(w, i, r.pairs), hex(w, 32);
  told(); rest(0); approve(); port_send(part, 32); }
static void enroll_single(session *s, u32 at) { card *c = &s->c; u32 i = rd_num(at, 2); done(at + 2); need(i < ACCOUNTS, 103);
  *c = (card){1, 1, 0, 1, {i}}; c->lz[0] = ALG; my_pair(s, 0, c->label, c->key); single_root(c->root, c->key, s->tk); card_tag(s, c->tag);
  rows(8, ZERO); number(i); told(); rest(s); approve(); send_card(c); }
static u32 below(const word a, const word b) { for (u32 i = 8; i--;) if (a[i] != b[i]) return a[i] < b[i]; return 0; }
static void enroll_shared(session *s, u32 at) { card *c = &s->c; roster r; terms z; word part, a, b; b3_state h; at = read_roster(s, &r, part, at);
  u32 has = rd_num(at++, 1), n = c->members; need(has < 2, BAD_FORM); done(has ? read_terms(&z, at) : at);
  need(n >= 2 && c->t <= TMAX && c->t <= n && n <= 1 << DEPTH && r.nparts == n, 65);
  for (u32 i = 1; i < n; i++) { rd_word(r.pairs + 64 * i - 64, a); rd_word(r.pairs + 64 * i, b); need(below(a, b), 66);
    rd_word(r.pairs + 64 * i + 32, b); for (u32 k = 0; k < i; k++) { rd_word(r.pairs + 64 * k + 32, a); need(!same(a, b), 66); } }
  need(c->place < n, 68); rd_word(r.parts + 32 * c->place, a); need(same(a, part), 68);
  if (!zero(c->lz)) { need(has && z.th2 != 1 && z.ver == 1 && !z.th2 == !z.abs && !(z.abs >> 32) && z.th2 < z.th && z.th == c->t && z.n == n, 74);
    for (u32 i = 1; i < n; i++) { rd_word(z.keys + 32 * i, b); for (u32 k = 0; k < i; k++) { rd_word(z.keys + 32 * k, a); need(!same(a, b), 74); } }
    need(terms_open(s, &z, c->label, c->lz, c->place), 74); }
  H_begin(&h, T_VR); b3_update(&h, c->label, 32); b3_update(&h, c->lz, 32); for (u32 i = 0; i < n; i++) rd_word(r.parts + 32 * i, a), b3_update(&h, a, 32);
  b3_final(&h, c->vr, 32); root(c->root, T_MEMBER, DEPTH, 0, n, member_leaf, r.pairs); card_tag(s, c->tag);
  rows(9, ZERO); hex(s->avk, 32); number(c->t); number(n);
  if (!zero(c->lz)) number(z.ver), number(z.th), number(z.th2), number(z.abs), number(z.n), words(z.keys, n);
  told(); rest(s); approve(); send_card(c); }

void serve(session *s) { static void (*const kinds[10])(session *, u32) = {sign_bundle, sign_section, show_address, show_mint, show_lane, view_key, member_pair, member_part, enroll_single, enroll_shared};
  u32 kind = rd_num(0, 1), at = 5; need(kind < 10, BAD_FORM); need(rd_num(1, 4) == BRANCH, BAD_BRANCH);
#ifndef SIGNER_TESTS
  if (!kind) need(!signer_kat(), SELF_TEST);
#endif
  MARK(70);
  if (kind < 6) open_card(s, at), at += CARD;
  MARK(73); kinds[kind](s, at); }
