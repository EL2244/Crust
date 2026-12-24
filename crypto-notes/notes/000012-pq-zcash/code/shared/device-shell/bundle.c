// Signing a bundle: the checks of section 7, the memo check, the pages, and the message.
#include "shell.h"
enum { ACT = 137, PAYEE = 32 * (TEXT + 5 + 49), OWN = 254, VOID = 255 };
typedef struct { word pk, psi, rcm; u64 v; word theta; } action;                      // after its kind byte
typedef struct { word zeta, rho; u64 sigma, last; u32 owed, has_fee, fee, blinds, n, acts; } group;
typedef struct { word pk, rcm; u64 w, cap; } fee_note;
typedef struct { session *s; u32 c, cells, memo, memo_len, payees, npayees, groups; word ovk, change_pk, change_seed, he[PAYEES]; u64 change; } bundle;

static u32 read_group(group *g, u32 at) { rd(at, g, 80); g->owed = rd_num(at + 80, 1); g->has_fee = rd_num(at + 81, 1); need((g->owed | g->has_fee) < 2, BAD_FORM);
  g->fee = at + 82; at = g->fee + 80 * g->has_fee; need(rd_num(at, 1) == GROUP, dSome); g->blinds = at + 1; at += 1 + 32 * GROUP;
  g->n = rd_num(at, 1); g->acts = at + 1; return g->acts + ACT * g->n; }
static u32 read_action(action *a, word cm, u32 at) { u32 kind = rd_num(at, 1); need(kind < 2, dVirt); rd(at + 1, a, 136);   // 0 an output, 1 a spend
  H(cm, T_OWN, 2, a->rcm, a->pk); H(cm, T_CM, 3, cm, a->psi, NUM(a->v)); return kind; }
static void cell_leaf(word out, u32 i, u32 at) { rd_word(at + 32 * i, out); }
static const bundle *B;
static void chunk_leaf(word out, u32 i, u32 _) { word w[8]; u32 n = B->memo_len - 8 * i < 8 ? B->memo_len - 8 * i : 8; rd(B->memo + 256 * i, w, 32 * n);
  H(out, T_CHUNK, n, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]); }
static void xor(word a, const word b) { for (u32 i = 0; i < 8; i++) a[i] ^= b[i]; }

// A payee on the wire: own, r, text, then the address string (j with half of fp, pk, tau, ek).
typedef struct { word own, r, text[TEXT], j, pk, tau; } payee;
static void read_payee(const bundle *b, u32 i, payee *y, word hr, word fp) { word j = {0}; rd(b->payees + PAYEE * i, y, sizeof *y); copy(j, y->j, 16);
  H(hr, T_HR, 3, b->he[i], y->pk, y->tau); H(fp, T_FP, 4, PAR(VERSION), j, y->pk, hr); }
static void load_ek(const bundle *b, u32 i) { rd(b->payees + PAYEE * i + sizeof(payee), b->s->kem->io, KEM_BYTES); }
static void read_payees(bundle *b) { for (u32 i = 0; i < b->npayees; i++) { payee y; word hr, fp;
  load_ek(b, i); H_long(b->he[i], T_EK, b->s->kem->io, KEM_BYTES); read_payee(b, i, &y, hr, fp);
  need(y.own[0] < 2 && !differ(y.own + 1, ZERO, 28) && (y.j[3] >> 24 & 127) == VERSION && !differ(y.j + 4, fp, 16), BAD_FORM); } }
// The line of an output: the change, a void, or the number of its payee (with 128 if the payee is own).
static u32 line(bundle *b, const action *a, const word cm, u32 p) { word w, hr, fp, h, k, e[6 + TEXT]; payee y; u32 i; kem_work *kem = b->s->kem;
  H(w, T_RCM, 2, b->change_seed, a->psi); if (same(a->pk, b->change_pk) && a->v == b->change && same(a->rcm, w)) return OWN;
  if (!a->v && zero(a->pk)) return VOID;
  for (i = 0;; i++) { need(i < b->npayees, 89); rd_word(b->payees + PAYEE * i + 32 * (TEXT + 3), w); if (!same(w, a->pk)) continue;
    read_payee(b, i, &y, hr, fp); H(w, T_TEXT, TEXT, y.text[0], y.text[1]); H(w, T_SEED, 5, y.r, fp, NUM(a->v), w, hr); H(w, T_RCM, 2, w, a->psi); if (same(w, a->rcm)) break; }
  wipe(y.j + 4, 16); need(y.j[3] >> 24 == VERSION + 128 * y.own[0], 87);
  load_ek(b, i); need(!kem_bad_key(kem), 88);
  H(w, T_COIN, 4, b->ovk, fp, cm, NUM(p)); kem_encaps(kem, w, k); H_long(h, T_CT, kem->io, KEM_BYTES); H(k, T_PAD, 4, k, b->he[i], h, NUM(5));
  H(e[0], T_PAD, 2, k, ZERO); xor(e[0], y.j); e[0][4] ^= p;
  H(e[1], T_PAD, 3, k, cm, NUM(6)); xor(e[1], y.r);
  H(e[2], T_PAD, 3, b->ovk, h, NUM(1)); xor(e[2], k);
  H(e[3], T_PAD, 3, k, cm, NUM(7)); xor(e[3], y.pk);
  H(e[4], T_PAD, 4, b->ovk, h, cm, NUM(2)); xor(e[4], hr);
  for (u32 n = 0; n <= TEXT; n++) H(e[5 + n], T_PAD, 3, y.r, h, NUM(3 + 8 * n)), xor(e[5 + n], n ? y.text[n - 1] : ((const word){a->v, a->v >> 32, y.j[0], y.j[1], y.j[2], y.j[3], p}));
  for (u32 n = 0;; n++) { need(n < b->c, 90); u32 at = b->memo + 32 * (3 + ENTRY * n), m = 0;
    for (; m < ENTRY; m++) { rd_word(at + 32 * m, w); if (!same(w, m < 6 + TEXT ? e[m] : kem->io + 8 * (m - 6 - TEXT))) break; }
    if (m == ENTRY) break; }
  if (y.own[0]) { address_key(b->s, y.j, w); need(same(w, y.pk), 91); }
  return i | y.own[0] << 7; }
// The change record: sets the change's key, value and seed, and gives the fee note that it names.
static void change_record(bundle *b, const word last, fee_note *f) { word chg, x, w; memo_key(chg, VERSION, b->s->c.vr, 2, ZERO); memo_key(b->ovk, VERSION, b->s->c.vr, 1, ZERO);
  rd_word(b->memo, w); need(same(w, PAR(VERSION)), dVirt);
  rd_word(b->memo + 32, f->rcm); H(w, T_PAD, 3, chg, last, NUM(4)); xor(f->rcm, w); rd_word(b->memo + 64, x); H(w, T_PAD, 3, chg, last, NUM(12)); xor(x, w);
  copy(&f->w, x, 8); copy(&b->change, x + 6, 8); wipe(w, 32); copy(w, x + 2, 16); address_key(b->s, w, b->change_pk); copy(f->pk, b->change_pk, 32);
  copy(w + 4, x + 6, 8); memo_key(b->change_seed, VERSION, chg, 6, w); }
static void own_page(u64 v, u32 kept) { title(kept ? 'K' : 'O'); hex(&v, 8); end(); }
static void info(u32 t, const word w) { title(t); hex(w, 32); }
#define NAT(x) integer((big){x})

void sign_bundle(session *s, u32 at) { bundle b = {s}; section x; group g; action a; fee_note f, named; word id = {0}, lane = {0}, au, w, cm, last, txid; u8 lines[OUTPUTS]; B = &b;
  // the effecting data, in the form of section 17
  u32 n = rd_num(at, 2), flags = rd_num(at + 2, 1), till = 0; i64 vbal = rd_num(at + 3, 8); need(rd_num(at + 11, 4) == BRANCH, BAD_BRANCH); need(flags < 8, BAD_FORM); at += 15;
  if (flags & 1) { till = rd_num(at, 4); at += 4; need(till, BAD_FORM); }
  if (flags & 2) { rd_word(at, id); at += 32; need(!zero(id), BAD_FORM); }
  if (flags & 4) { rd_word(at, lane); at += 32; need(!zero(lane), BAD_FORM); }
  b.c = (n + GROUP - 1) / GROUP; b.cells = at; at += 32 * b.c; b.memo_len = rd_num(at, 2); b.memo = at + 2; at = b.memo + 32 * b.memo_len;
  u32 lo = rd_num(at, 2), count = rd_num(at + 2, 2), temp = rd_num(at + 4, 1); at += 5; need(temp < 2, BAD_FORM);
  if (temp) rd_word(at, au), at += 32; else copy(au, s->avk, 32);
  need(count, dSome); need(!lo && count == b.c, 80); need(n == GROUP * b.c && b.memo_len == 3 + ENTRY * b.c, 86);
  need(s->c.t <= TMAX && s->c.t <= ROWS * b.c, 78);
  b.npayees = rd_num(at, 1); b.payees = at + 1; need(b.npayees <= PAYEES, OVER_CAP); at = b.groups = b.payees + PAYEE * b.npayees; read_payees(&b);
  rd_word(b.cells + 32 * (b.c - 1), last); change_record(&b, last, &named);
  // the groups
  big net = {0}, spent = {0}; u32 acts = 0, outs = 0, spends = 0, few = 0; u64 least = -1;
  for (u32 j = 0; j < b.c; j++) { word bl[GROUP], rk; b3_state h; at = read_group(&g, at); H_begin(&h, T_ACTS);
    for (u32 i = 0; i < g.n; i++) { u32 spend = read_action(&a, cm, g.acts + ACT * i); H(w, spend ? T_SPEND : T_OUTPUT, 2, a.theta, cm); b3_update(&h, w, 32);
      if (spend) { need(!temp, dTmp); add(&net, a.v); add(&spent, a.v); spends = 1; }
      else { need(outs < OUTPUTS, OVER_CAP); u32 l = lines[outs++] = line(&b, &a, cm, GROUP * j + i); sub(&net, a.v); few += l >> 7 && a.v; } }
    for (u32 i = g.n; i < GROUP; i++) b3_update(&h, ZERO, 32);
    if (g.has_fee) { rd(g.fee, &f, 80); H(w, T_OWN, 2, f.rcm, f.pk); H(w, T_FEE, 2, w, NUM2(f.w, f.cap)); } else wipe(w, 32);
    b3_update(&h, w, 32); b3_final(&h, w, 32); H(w, T_LINK, 3, w, g.rho, NUM3(g.sigma, g.owed, g.last));
    rd(g.blinds, bl, sizeof bl); for (u32 i = 0; i < GROUP; i++) H(bl[i], T_AK, 2, au, bl[i]);
    H(rk, T_RANGE, 2, g.zeta, NUM2(0, b.c)); H(rk, T_RK, 5, rk, bl[0], bl[1], bl[2], bl[3]); H(w, T_CELL, 2, rk, w);
    rd_word(b.cells + 32 * j, rk); need(same(w, rk), dCell); acts += g.n; if (g.last < least) least = g.last; }
  need(till || ~least, 77); need(g.has_fee && acts >= n, 75); need(!differ(&f, &named, 72), 92);
  sub(&net, f.w); need(net.lo == (u64)vbal && net.hi == -(vbal < 0), dNet); need(few + (f.w != f.cap) <= 4, 81);
  tree(w, T_MEMO, (b.memo_len + 7) / 8, chunk_leaf, 0); tree(cm, T_CELLS, b.c, cell_leaf, b.cells);
  H(txid, T_TXID, 6, ((const word){n, 0, vbal, vbal >> 32, BRANCH, 0, till}), NUM2(b.c, b.memo_len), id, lane, w, cm);
  // the transparent section
  u32 has = rd_num(at++, 1), own = 0; need(has < 2, BAD_FORM);
  if (has) { at = read_section(&x, at); need(!zero(x.dig), 76); need(same(lane, x.dig) && same(id, x.id), 73);
    for (u32 i = 0; i < x.nin; i++) { rd_word(x.ins + 32 * i, w); need(!zero(w), 73); }
    run_section(s, &x, vbal, txid, spends); own = x.nks; }
  else need(zero(lane) && zero(id) && !vbal, 73);
  u32 mine = (zero(id) && !temp) || (s->c.single && own);
#ifdef KEY_PROOF   // either order: cid, a' and nu follow; the message is f, and the signer also gets a, u, cid and nu
  static const word CID = {KEY_PROOF}; rd_word(at, cell.msg[2]); rd_word(at + 32, w); rd_word(at + 64, cell.msg[3]); at += 96; need(!temp && same(cell.msg[2], CID), BAD_PROOF);
  rd_word(b.cells, cm); H(cell.seed[3], T_ALPHA, 4, w, cm, ZERO, NUM(1)); H(cell.msg[1], T_BLIND, 2, cell.seed[3], s->tk); H(cell.msg[0], T_S, 4, cm, txid, ZERO, last);
#ifdef KEY_CHAIN   // blinded keys in a chain: the blinding word is the host's, and the message is SHA3 of the chain's start and the txid
  { u32 m[32]; sponge h; copy(cell.seed[3], w, 32); tag_block(m, T_BLIND); b3_short(w, B3_IV, m, 0, B3_LF(64, B3_START));
    copy(m, cm, 32); wipe(m + 8, 64); copy(m + 24, last, 32); b3_short(w, w, m, 0, B3_LF(64, 0)); b3_short(m + 16, w, m + 16, 0, B3_LF(64, 0));
    tag_block(m, 204); copy(m + 24, txid, 32); sp_init(&h, SHAKE256); sp_absorb(&h, m, 128); sp_end(&h, PAD_SHA3); sp_squeeze(&h, cell.msg[0], 32); }
#endif
#else
  H(cell.msg[0], T_MSG, 2, txid, NUM2(0, b.c));
#endif
  cell.aux_len = rd_num(at, 2); cell.aux = at + 2; need(cell.aux + cell.aux_len == board_length(), BAD_FORM); cell.pool = !temp;
  // the screen
  rows(0, lane); id_name(id); at = b.groups;
  for (u32 j = 0; j < b.c; j++) { at = read_group(&g, at); for (u32 i = 0; i < g.n; i++) if (rd_num(g.acts + ACT * i, 1)) read_action(&a, cm, g.acts + ACT * i), H(w, T_INPUTS, 2, ZERO, cm), hex(w, 32); }
  end(); title('N'); if (has) number(BRANCH); end(); lane_pages(has ? &x : 0); banner(s); at = b.groups; outs = 0;
  for (u32 j = 0; j < b.c; j++) { at = read_group(&g, at); for (u32 i = 0; i < g.n; i++) if (!rd_num(g.acts + ACT * i, 1)) { u32 l = lines[outs++]; u64 v = rd_num(g.acts + ACT * i + 97, 8);
    if (l == VOID) continue;
    if (l >> 7) { own_page(v, mine); continue; }
    payee y; read_payee(&b, l, &y, w, cm); title('A'); hex(cm, 32); hex(&v, 8); end();
    const u8 *t = (const u8 *)y.text; u32 k = 32 * TEXT; while (k && !t[k - 1]) k--;
    title('T'); while (k--) text(*t++); end(); } }
  own_page(f.w - f.cap, mine);
  big pub = {vbal, -(vbal < 0)};
  info('F', ZERO); NAT(f.w); NAT(f.cap); NAT(f.w); end();
  info('V', lane); integer(pub); integer(pub); integer(has ? x.rest : (big){0}); end();
  info('D', ZERO); NAT(till); NAT(least); end();
  info('I', ZERO); integer(spent); NAT(BRANCH); NAT(0); NAT(b.c); NAT(b.c); NAT(0); end();
  info('L', ZERO); if (own) { if (s->c.single) NAT(s->c.label[0]); integer((big){-1, -1}); } end();
  approve(); }
