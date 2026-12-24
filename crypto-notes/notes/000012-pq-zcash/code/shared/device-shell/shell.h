// The wallet shell: the device of the recursive design, around any signer of ../device-kit/signer.h.
#pragma once
#include "signer.h"
#include "shake.h"
#include "mlkem.h"
typedef u32 word[8];

// The one branch row. CHAINID follows from NETWORK and the fixed parameters; shell.py computes it.
#ifndef ROWS
#define ROWS 16        // r, the signature checks of a group: 16 on the cycle, 2 under spread
#endif
enum { NETWORK = 1, BRANCH = 1, ALG = 1, DEPTH = 4, GROUP = 4, TMAX = 16, ACCOUNTS = 8, VERSION = 2, MINTS = 1, KEYS = 8, TEXT = 2, ENTRY = 6 + TEXT + 49 };
extern const word CHAINID, ZERO;
enum { PAYEES = 16, OUTPUTS = 128, PAYOUTS = 128 };   // caps of this firmware

// Refusals: the number of the check in the specification, or one of these.
enum { dSome = 111, dCell, dTmp, dNet, dVirt, BAD_FORM = 120, BAD_BRANCH, OVER_CAP, REREAD, SELF_TEST, NO_EXPIRY, UNFUNDED, BAD_TERMS, BAD_POLICY, BAD_MEMO, BAD_PAIR, BAD_PROOF, SIGNER = 190, DECLINED = 200 };
_Noreturn void refuse(u32 code);
#define need(c, code) do { if (!(c)) refuse(code); } while (0)

// board.c: the modelled hardware
u32 board_press(void);                    // the first press opens the seed; the second, after a whole screen, opens the port
void board_secrets(word seed, word noise);
u32 board_length(void);
void board_hold(const word pool, const word lane);   // the latch: written once, before the screen
void board_held(word pool, word lane);               // read once, after approval
void board_draw(u32 byte);
void board_shown(void);
_Noreturn void board_off(u32 code);

// request.c: the request stays with the host and is read in pages, each checked against its first reading
typedef struct { u32 page[2][256], which[2], next, seen[2]; word digest[64]; } pager;
void pager_open(pager *p);
void rd(u32 at, void *to, u32 n);
u64 rd_num(u32 at, u32 n);
static inline void rd_word(u32 at, word w) { rd(at, w, 32); }

// hash.c: H of the pool (BLAKE3) and of the transparent pool (SHA-256)
enum { T_AK = 1, T_NK, T_PK, T_OWN, T_CM, T_SPEND = 10, T_OUTPUT, T_FEE, T_RK, T_ACTS, T_LINK, T_CELL, T_MSG = 20, T_TXID, T_CHUNK, T_S = 26, T_RANGE = 30, T_KEY, T_RCM = 36, T_CELLS, T_MEMO,
  T_POLICY = 192, T_MEMBER, T_KEYLEAF, T_TOKEN = 201, T_BLIND, T_ACCT = 208, T_VR, T_HV, T_INPUTS = 212, T_MKEY = 240, T_EK, T_HR, T_FP, T_SEED, T_COIN, T_CT, T_PAD, T_TEXT, T_ALPHA = 1073 };
void H(word out, u32 tag, u32 n, ...);    // n words, at most 30
void tag_block(u32 m[16], u32 tag);
void H_begin(b3_state *s, u32 tag);
void H_long(word out, u32 tag, const void *p, u32 bytes);
typedef void leaf_fn(word out, u32 i, u32 arg);
void root(word out, u32 tag, u32 depth, u32 first, u32 count, leaf_fn *leaf, u32 arg);
void tree(word out, u32 tag, u32 count, leaf_fn *leaf, u32 arg);
typedef struct { u32 h[8], m[16], n; } sha_state;
void L_begin(sha_state *s, u32 tag);      // tags count from 216
void L_bytes(sha_state *s, const void *p, u32 n);
void L_end(sha_state *s, word out);
void L(word out, u32 tag, u32 n, ...);
#define NUM(x) ((const word){(u32)(x), (u32)((u64)(x) >> 32)})
#define NUM2(a, b) ((const word){(u32)(a), (u32)((u64)(a) >> 32), (u32)(b), (u32)((u64)(b) >> 32)})
#define NUM3(a, b, c) ((const word){(u32)(a), (u32)((u64)(a) >> 32), (u32)(b), (u32)((u64)(b) >> 32), (u32)(c), (u32)((u64)(c) >> 32)})
static inline u32 same(const u32 *a, const u32 *b) { return !differ(a, b, 32); }
static inline u32 zero(const u32 *a) { return same(a, ZERO); }
typedef struct { u64 lo; i64 hi; } big;   // sums of values, in the integers
static inline void add(big *a, u64 x) { a->lo += x; a->hi += a->lo < x; }
static inline void sub(big *a, u64 x) { a->hi -= a->lo < x; a->lo -= x; }
static inline void add_signed(big *a, i64 x) { add(a, x); a->hi -= x < 0; }

// What outlives the checks: all that the signers are given. seed: the signing seed, ask (two words), a. msg: the message, u, cid, nu.
struct cell { word seed[4], msg[4], noise, image, lane_msg, lane_leaf; u32 lane_key[16], lane_rnd[4], aux, aux_len, pool, lane; };
extern struct cell cell;

// account.c
typedef struct { u32 single, members, place; u64 t; word label, root, vr, key, lz, tag; } card;
typedef struct { word seed, core, eo; card c; word avk, tk; kem_work *kem; } session;   // the seed and two children, the account, and room for the KEM
enum { CARD = 205 };
void my_pair(session *s, u32 shared, const word label, word key);   // sets s->tk, a single account's view root and the signer's seed
void single_root(word out, const word key, const word tk);
void card_tag(session *s, word tag);                                // sets s->avk
void open_card(session *s, u32 at);
void address_key(const session *s, const word j, word pk);
void memo_key(word out, u32 version, const word k, u32 role, const word i);
#define PAR(version) ((const word){version, 0, KEYS, 0, TEXT, 0, 49})
void mint_kappa(const session *s, const word d, word kappa);
// lane.c
typedef struct { u64 ver, th, th2, abs; u32 n, keys; word mine; } terms;
typedef struct { u64 vin, th, abs; u32 exp, ins, nin, outs, nout, memo, memo_len, has_terms, at_terms, nks, leaf; word memo_word, x, dig, id; big out, kept, rest; u8 kind[PAYOUTS]; } section;
u32 read_terms(terms *z, u32 at);
void lane_pk(const session *s, const word label, const terms *z, u32 at, u32 n, word pk);
void single_lane_pk(const session *s, word pk);
u32 terms_open(const session *s, terms *z, const word label, const word lz, u32 seat);
void lane_address(session *s, u32 has, u32 at, const word j, u64 told[2], word w);
u32 read_section(section *x, u32 at);
void run_section(session *s, section *x, i64 vbal, const word m, u32 spends);
void lane_key(u8 pk[32], const u8 sk_seed[16], const u8 pk_seed[16]);                       // SLH-DSA-SHA2-128f, or a toy
u32 lane_sign(const u8 sk[64], const u8 ctx[8], const u8 msg[32], const u8 rnd[16]);        // sends the signature
// screen.c
void title(u32 c); void end(void); void hex(const void *p, u32 n); void text(u32 byte);
void number(u64 x); void integer(big x);
void rows(u32 kind, const word dig);                // closes the latch and opens the first page; the words to compare follow
void lane_pages(const section *x);                  // the last four N pages and M
void id_name(const word id);
void banner(const session *s);
void approve(void);
// bundle.c, requests.c
void sign_bundle(session *s, u32 at);
void serve(session *s);
