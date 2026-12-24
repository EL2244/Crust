// Keys, cards and addresses (sections 1 and 7, and the keys of the memo).
#include "shell.h"
void my_pair(session *s, u32 shared, const word label, word key) { word sk; u32 k[16]; sponge h;
  H(sk, T_ACCT, 3, s->core, NUM(shared), label); H(cell.seed[0], T_KEY, 3, sk, NUM(5), NUM(ALG));
  if (!shared) H(s->c.vr, T_KEY, 3, sk, NUM(4), ZERO);
#ifdef SIGNER_ACCOUNT   // the signer derives its key from the device's seed and the account's name; the digest fills both words of the pair
  extern struct { u32 prefix[16], kind; word label; u32 test; } signer_account; tag_block(signer_account.prefix, 0); signer_account.test = rd_num(0, 1) > 5;   // a key without a card is new
  signer_account.kind = shared; copy(signer_account.label, label, 32);
  copy(cell.seed[0], s->seed, 32); signer_key(cell.seed[0], (u8 *)key); need(!zero(key), SELF_TEST); copy(s->tk, key, 32); return;
#endif
  signer_key(cell.seed[0], (u8 *)k);
  if (signer_key_len == 32) copy(key, k, 32); else { b3_state b; b3_init(&b, 0, 0); b3_update(&b, k, signer_key_len); b3_final(&b, key, 32); }
  kmac256_init(&h, (u8 *)s->eo, 32, "pq eo"); sp_absorb(&h, ZERO, 8); sp_absorb(&h, CHAINID, 32); sp_absorb(&h, NUM2(shared, ALG), 16); sp_absorb(&h, label, 32);
  kmac256_end(&h, cell.seed[1], 64); H(s->tk, T_TOKEN, 2, cell.seed[1], cell.seed[2]);
#ifdef KEY_PROOF   // the prover derives ask and its masks itself
  copy(cell.seed[0], s->eo, 32); copy(cell.seed[1], label, 32); copy(cell.seed[2], NUM2(shared, ALG), 32);
#endif
}
void single_root(word out, const word key, const word tk) { H(out, T_KEYLEAF, 2, key, tk); for (u32 i = 0; i < DEPTH; i++) H(out, T_MEMBER, 2, out, ZERO); }
void card_tag(session *s, word tag) { card *c = &s->c; word k;
  H(k, T_HV, 1, c->vr); H(s->avk, T_POLICY, 3, NUM3(c->t, ALG, DEPTH), c->root, k);
  H(k, T_ACCT, 2, s->core, NUM(3)); H(tag, T_ACCT, 9, k, NUM(3), NUM(c->single), s->avk, c->label, NUM(c->members), NUM(c->place), c->key, c->lz); }
void open_card(session *s, u32 at) { card *c = &s->c; word w;
  c->single = rd_num(at, 1); need(c->single < 2, BAD_FORM); rd_word(at + 1, c->label); c->t = rd_num(at + 33, 8); c->members = rd_num(at + 41, 2); c->place = rd_num(at + 43, 2); rd(at + 45, c->root, 160);
  need(c->members < 256 && c->place < 256 && (c->single ? same(c->lz, NUM(ALG)) : c->t > 1 && (c->label[0] & 255) == ALG), 84);
  need(!c->single || (c->label[0] < ACCOUNTS && !differ(c->label + 1, ZERO, 28)), 103);
  my_pair(s, !c->single, c->label, w); need(same(w, c->key), 72);
  if (c->single) { single_root(w, c->key, s->tk); need(same(w, c->root), 72); }
  card_tag(s, w); need(same(w, c->tag), 69); }
void address_key(const session *s, const word j, word pk) { word ak;
  H(ak, T_KEY, 3, s->c.vr, NUM(1), j); H(ak, T_AK, 2, s->avk, ak); H(pk, T_KEY, 3, s->c.vr, NUM(2), j); H(pk, T_NK, 1, pk); H(pk, T_PK, 2, ak, pk); }
void memo_key(word out, u32 version, const word k, u32 role, const word i) { H(out, T_MKEY, 4, k, PAR(version), NUM(role), i); }
void mint_kappa(const session *s, const word d, word kappa) { word c, j; memo_key(c, MINTS, s->c.vr, 2, ZERO); memo_key(j, MINTS, c, 7, d);
  j[3] = (j[3] & 0xffffff) | (MINTS + 128u) << 24; wipe(j + 4, 16); address_key(s, j, j); memo_key(c, MINTS, c, 8, d); H(kappa, T_OWN, 2, c, j); }
