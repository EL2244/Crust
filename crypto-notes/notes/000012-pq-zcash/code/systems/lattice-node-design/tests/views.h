// What a release shows, switches for its masks, and replays of both provers. Build with -DREAL -DHOOKS.
#pragma once
#include "driver.h"
#include <functional>
#include <unistd.h>

enum Mask {
  SHIFTS_A,
  IDLE,
  CARRIES_A,
  COLUMN0_A,
  TEST_MASK,
  WIRES_U,
  GATE_MASK,
  LAST_ROW,
  ROW_MASK,
  CARRIES_B,
  DIGITS,
  N_MASKS
};
static const char* MASKS[N_MASKS] = {"A's shifts",
                                     "idle entries of A's Y",
                                     "carries of A's stage columns",
                                     "A's column 0",
                                     "the test mask mk",
                                     "the seven wires u",
                                     "the gate mask",
                                     "free cells of row 2,047",
                                     "the row mask's 36 cells",
                                     "carries of B's lanes",
                                     "carries of the digit columns"};

// The 146 masking values: u, the gate mask, 36 cells of three lanes, and 13 cells of row 2,047.
static F& masking_value(int i, F* mk) {
  if (i < 7) return XE(B.up[i]);
  if ((i -= 7) < 90) return B.E[(1984 + 4 * (i / 6) + i % 6 / 2) * SE + LA + (i & 1)];
  if ((i -= 90) < 36) return B.E[(2047 ^ (1 << i % 12 >> 1)) * SE + (i < 12 ? 14 : i < 24 ? LA : LA + 1)];
  const int lane[12] = {12, 13, 16, 17, 18, 19, 0, 1, 2, 3, 4, 5};
  return (i -= 36) < 12 ? B.E[2047 * SE + lane[i]] : mk[2047];
}
static void nibbles(int16_t* c, const Masked& l) {
  for (int i = 0; i < NR; i++)
    for (int u = 0; u < 64; u++) c[64 * i + u] = l.e[i * l.stride].l[u / 16] >> 4 * (u % 16) & 15;
}
// Switches off the masks whose bits are set.
static void switch_off(unsigned off, At w, void* a, void* b) {
  auto is = [&](Mask m) { return off >> m & 1; };
  auto clear = [&](int from, int to) {
    for (int i = from; i < to; i++) masking_value(i, (F*)a) = F0;
  };
  if (w == AT_G1 && MD == 1 && is(SHIFTS_A)) memset((F*)a + SG, 0, 32 * NSG);
  if (w == AT_IDLE && is(IDLE)) memset(a, 0, 2 * 28 * NR);
  if (w == AT_CARRIES && is(MD == 2 ? CARRIES_B : CARRIES_A)) nibbles((int16_t*)a, *(Masked*)b);
  if (w == AT_COLUMN0 && is(COLUMN0_A)) memset(a, 0, 2 * NC);
  if (w == AT_DIGITS && is(DIGITS))
    for (int i = 0; i < NC; i++)
      for (int t = 0, z = ((int32_t*)b)[i]; t < 6; t++) ((int16_t**)a)[t][i] = t < 5 ? z >> 4 * t & 15 : z >> 20;
  if (w != AT_MASKS) return;
  if (is(TEST_MASK)) memset(a, 0, 32 * (NR - 1)), memset(b, 0, 8 * NR);
  if (is(WIRES_U)) clear(0, 7);
  if (is(GATE_MASK)) clear(7, 97);
  if (is(ROW_MASK)) clear(97, 133);
  if (is(LAST_ROW)) clear(133, 139), clear(145, 146);
}

typedef std::function<void(At, void*, void*)> Hook;
static Hook HOOK;
static void with_hook(Hook h) {
  HOOK = h;
  hook = h ? +[](At w, void* a, void* b) { HOOK(w, a, b); } : 0;
}
// A hook throws Stop to end a run early.
struct Stop {};
static const char* run(Hook h, std::function<const char*()> prover) {
  const char* e = 0;
  with_hook(h);
  try {
    e = prover();
  } catch (Stop) {
    memset(B.tD, 0, 32 * NX);
  }
  with_hook(0);
  MD = PDM = GSX = 0, CUR = 0, PT.clear(), mk_ov.clear();
  return e;
}

struct Input {
  Sw step;
  O *a, *b;
  const F* set;
  const char* release(O& o, Hook h = 0) {
    return run(h, [&] { return rprove(step, a, b, set, o, 1, rnd()); });
  }
};
// Two inputs with one public part: a merge of the two halves of a payment, and the identity step on a release of it.
static Input input[2];
static void two_inputs() {
  static Led ledger;
  static Acct payer = acct(1), payee = acct(2);
  Held notes[2] = {minto(ledger, payer, 700), minto(ledger, payer, 700)};
  blk(ledger, {});
  static Plan p = plan(ledger, {{notes[0], 0}, {notes[1], 0}}, {{&payee, 1300, 0}}, {&payer}, 100, 50, 0);
  p.fill(ledger.h + GAP - 1, 10);
  O* none[2] = {};
  O *b = close(0, p, 0, payer, 1, 0, 0), *f = facts(0, 0, ledger, p, none, -1, 1, 0, 1), *m = merge(0, b, f, 1);
  input[0] = {S_(S_MERGE), f, b, m->set}, input[1] = {S_(S_ID), m, 0, m->set};
  wv<WGen>(input[0].step).x = m->hd()[1];
}

struct View {
  O* b = al<O>(1);  // the release
  F uy[256], zeta_a[NZ], zeta_b[NZ], chal_a[33], chal[33];
  int8_t c_a[64 * K], c_b[64 * K];  // both are in the release
  i64 y[NR];
  F pads[4 * SE], values[146], mk[NR];  // secret
  i64 mki[NR];
};
static void release(Input& in, unsigned off, View& v, Hook more = 0) {
  const char* e = in.release(*v.b, [&](At w, void* a, void* b) {
    switch_off(off, w, a, b);
    if (more) more(w, a, b);
    if (w == AT_ZWORDS) memcpy(MD == 1 ? v.zeta_a : v.zeta_b, a, 32 * NZ);
    if (w == AT_CHALLENGE) (MD == 1 ? v.chal_a : v.chal)[*(int*)b] = *(F*)a;
    if (w == AT_PADS && MD == 1) memcpy(v.pads, a, sizeof v.pads);
    if (MD != 2) return;
    if (w == AT_Y) memcpy(v.y, a, 8 * NR);
    if (w == AT_MASKS) {
      memcpy(v.c_a, CH[0], 64 * K), memcpy(v.mk, a, 32 * NR), memcpy(v.mki, b, 8 * NR);
      for (int i = 0; i < 146; i++) v.values[i] = masking_value(i, (F*)a);
    }
  });
  if (e) printf("refused: %s\n", e), exit(1);
  memcpy(v.uy, OA->Uy, 8192), memcpy(v.c_b, CB, 64 * K);
}
// Mode A on an input, under the pads of the view, up to its last message. The result goes to o.
static void replay_a(const View& v, Input& in, O& o, Hook h) {
  static O* unused = al<O>(1);
  O* kept = OA;
  OA = &o;
  in.release(*unused, [&](At w, void* a, void* b) {
    if (w == AT_PADS) memcpy((F*)a + 48, v.pads + 48, 32 * (4 * SE - 48));
    h(w, a, b);
    if (w == AT_G3) throw Stop();
  });
  OA = kept;
}
// Mode B again on the same inner proof, at the challenges of the view, up to its last message.
static void replay_b(const View& v, O& o, Hook h) {
  run(
      [&](At w, void* a, void* b) {
        h(w, a, b);
        if (w == AT_ZWORDS) memcpy(a, v.zeta_b, 32 * NZ);
        if (w == AT_CHALLENGE) *(F*)a = v.chal[*(int*)b];
        if (w == AT_G3) throw Stop();
      },
      [&] {
        O* d[2] = {OA, DUM};
        int g[2] = {1, 0};
        App q = {};
        MD = 2;
        const char* e;
        do e = prove(d, g, q, o), PT.clear(), mk_ov.clear();
        while (!strcmp(e, "restart"));
        printf("the replay stopped: %s\n", e), exit(1);
        return e;
      });
}
enum { ETA, TAU, GAMMA, POINT_X = 3, ALPHA = 18, BATCH, TAU2, POINT_R = 21, RHO = 32 };  // the order of the shifts
// The transcript of o outside the circuit (the challenges before their shifts and the last state)
static Sp<F> squeezes(const O& o, bool blind, F* x) {
  Sp<F> sp(blind ? F1 : F0);
  sp.abT(o.T), sp.abT(o.T + 64);
  if (blind) sp.abT(o.Tx), sp.abT(o.Tx + 64);
  for (int i = 0; i < NZ; i++) sp.sq();
  sp.abT(o.T + 128);
  for (int i = 0; i < 3; i++) *x++ = sp.sq();
  for (int b = 0; b < LX; b++) {
    F m[7];
    memcpy(m, o.m1[b], 192), m[6] = b < 11 ? o.sc[21 + b] : F0;
    sp.ab(m, 7), *x++ = sp.sq();
  }
  sp.ab(o.sc, 21);
  for (int i = 0; i < 3; i++) *x++ = sp.sq();
  for (int b = 0; b < LN; b++) sp.ab(o.m2[b], 3), *x++ = sp.sq();
  if (blind) sp.abT(o.Tx + 192);
  sp.abT(o.T + 192, &o.nonce);
  for (int i = RHO; i < NSG; i++) *x++ = sp.sq();
  return sp;
}
