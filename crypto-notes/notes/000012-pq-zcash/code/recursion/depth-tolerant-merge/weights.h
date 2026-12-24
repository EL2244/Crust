// The claims whose weights are own weights, written once against a "sink". One sink expands
// the weights into vectors for the prover; the other evaluates them at r for the validator.
#pragma once
#include "closure.h"

// child[z] matters for node slots only
struct NodeId {
  int shape = LL, child[2] = {LL, LL};
};
struct Rho1 {
  K tau, xi, sigma, nu, kappa;
};
// rows of the bit columns of a node slot
const int nPS = 720, nOS = 780, nK2 = 792, nK3 = 807, nES = 813, nSL = 817, nG0 = 841, nV = 162;
static inline int g_col(int pair) { return pair >= 6; }
static inline int g_row(int pair) { return pair < 6 ? nG0 + 27 * pair : 27 * (pair - 6); }
// and of a leaf slot, where h = 2 (n mod 2) + round
const int lPS = 1072, lOS = 1120, lK2 = 1136, lK3 = 1156, lES = 1164;
static inline int win_row(int a) { return a < 20 ? 21 * a : 1172; }
static inline i64 g_bound(bool node, int k) { return node ? (k == Z1 ? S1 : S0) : LEAF_BOUND[k]; }
static inline int coef_id(int page, int lane, int type) {  // the number of a group
  static vector<int> id;
  if (id.empty()) {
    int n = 0;
    id.resize(160 * 16);
    for (auto& g : GROUPS) id[(g.first[0] * 32 + g.first[1]) * 16 + g.first[2] + 1] = n++;
  }
  return id[(page * 32 + lane) * 16 + type + 1];
}
const int NCOEF = 160, idFT = NCOEF, idFY0 = NCOEF + 1, idFY1 = NCOEF + 2;
enum RunBase { xXI, xXI2, xXI4, xXINV };

struct Powers {
  Rho1 c;
  KV tau, xi, sg;
  K xinv, ph, J, odd2, odd4, two, four, shift, hash0;  // ph = xi^128 + 1, J = sum_{l<128} xi^l
  Powers(const Rho1& r, int ntau) : c(r), tau(pows(r.tau, ntau)), xi(pows(r.xi, 129)), sg(pows(r.sigma, 33)) {
    xinv = kinv(c.xi), ph = xi[128] + K(1);
    for (int l = 0; l < D; l++) {
      J += xi[l];
      if (l % 2) odd2 += xi[l];
      if (l % 4 == 0) odd4 += xi[l];
    }
    two = K(2) + c.xi, four = K(8) + c.xi.s(4) + xi[2].s(2) + xi[3];
    shift = kpw(c.tau, SLOT_SHIFT), hash0 = shift * shift * c.tau;
  }
  K base(int b) const { return b == xXI ? c.xi : b == xXI2 ? xi[2] : b == xXI4 ? xi[4] : xinv; }
};
static int tau_count(const NodeId& id) {
  size_t n = 330;
  for (int z = 0; z < 2; z++)
    if (node_slot(id.shape, z)) n = std::max(n, E_WIRE + PROG[id.child[z]].wiring.size());
  return n;
}
// The weights that a slot puts on the hash lanes of one call.
struct CallUse {
  K word, count, out[DG];
};

// The digest claims of one round, apart from their free cells and quotients.
template <class S> void digest_claims(S& s, const Powers& p, int idA, int idS2, int idS3, int pre, int npre,
                                      int prev, int o, int k2, int k3, const K& w2, const K& w3,
                                      CallUse* use) {
  s.span(idS2, pre, npre, 1, w2);
  if (prev >= 0) s.span(idS2, prev, 16, 1, w2);
  s.planes(idA, o, 16, neg(w2 * p.two), 2);
  s.planes(idA, k2, 5, neg(w2 * p.two).s(q2), 2);
  s.constant(neg(w2 * p.odd2).s(q2 << 9));
  s.span(idS3, o, 16, 1, w3);
  s.planes(idA, k3, 2, neg(w3 * p.four).s(q2), 4);
  s.constant(neg(w3 * p.odd4 * p.xi[3]).s(q2 << 7));
  if (use)
    for (int h = 0; h < 2; h++) use[h].word = neg(w3 * p.xi[64 * h + 3]);
}
template <class S>
void digest_free(S& s, const Powers& p, int id2, int o2, int id3, int o3, const K& w2, const K& w3) {
  s.run(id2, o2, 64, neg(w2), xXI2), s.run(id2, o2 + 64, D, neg(w2 * p.ph), xXI);
  for (int c = 0; c < 3; c++) s.run(id3, o3 + 32 * c, 32, neg(w3 * p.xi[c]), xXI4);
  s.run(id3, o3 + 96, D, neg(w3 * p.ph), xXI);
}
// Claims that a node slot and the final proof have in common.
template <class S> void node_common_claims(S& s, const Powers& p, int child, CallUse* use) {
  auto& te = p.tau;
  for (int r = 0; r < KA; r++) s.run(idFT, D * r, D, te[eT] * p.sg[r], xXI);
  for (int h = 0; h < 2; h++) {
    s.run(idFY0 + h, 512 * h, D, neg(te[eY]), xXI, true);
    s.run(idFY0 + h, 512 * h + 384, D, neg(te[eV]), xXI);
  }
  for (int n = 0; n < NTAB; n++)
    s.run(coef_id(PT, n / 3, -1), 384 * (n % 3), D, neg(te[eTAB] * p.sg[n]), xXI, true);
  s.row(rI, free_place(I_ONE), te[eONE]), s.constant(te[eONE]);
  for (int n = 0; n < 15; n++) {
    s.planes(rA0, 48 * n, 48, te[ePRE + n / 3] * p.sg[n % 3]);
    K w = te[eWP] * p.sg[n];
    s.span(rA0, 48 * n + 32, 16, 1, w), s.planes(rA0, nPS + 4 * n, 4, w), s.constant((w * p.J).s(15));
  }
  for (int k = 0; k < 3; k++) {
    int o = R_O + 16 * k;
    digest_claims(s, p, rA0, rS2, rS3, k ? 288 + 144 * k : 0, k ? 144 : 432, k ? o - 16 : -1, o, nK2 + 5 * k,
                  nK3 + 2 * k, te[eB2 + k], te[eB3 + k], use ? use + 2 * k : 0);
    K w = te[eWO] * p.sg[k];
    s.span(rA0, o + 4, 12, 1, w), s.planes(rA0, nOS + 4 * k, 4, w), s.constant((w * p.J).s(11));
  }
  K half = p.J * kinv(p.xi[64] + K(1));  // sum_{l<64} xi^l
  for (int z = 0; z < 2; z++) {
    bool nd = node_slot(child, z);
    for (int k = 0; k < (nd ? 7 : 12); k++) {
      int g = 12 * z + k, o = g_off(g), id = coef_id(PA, g / 2, -1);
      K w = te[eG + g / 2];
      if (g % 2 == 0) s.planes(rA0 + g_col(g / 2), g_row(g / 2), 27, w);
      else w *= p.xi[64];
      s.run(id, o, 64, neg(w), xXI), s.run(id, o + 65, 63, w * p.xi[63], xXINV);
      s.constant((w * half).s(1 << 26));
      w = te[eSL + g];
      s.row(rSL, nSL + g, w), s.coef(id, o, w), s.constant(w.s(g_bound(nd, k)));
    }
    for (int n = 0, r0 = nV + 208 * z; n < (nd ? 6 : 8); n++) {
      int np = nd && !n ? 30 : 26, j = 12 * z + (nd && n ? n + 1 : n);
      K w = te[eVR + 8 * z + n];
      s.planes(rA1, r0, np, w), s.constant((w * p.J).s(1ULL << (np - 1)));
      s.run(coef_id(P3, j / 2, -1), j % 2 * 512 + 384, D, neg(w), xXI);
      if (nd && !n) s.run(coef_id(P3, j / 2, -1), 512 + 384, D, neg(w).s(64), xXI);
      r0 += np;
    }
    for (int k = 0; k < 4 && nd; k++)
      for (int c = 0; c < 3; c++)
        s.coef(coef_id(PA, x_lane(z), -1), 3 * COPIED[k] + c, te[eX] * p.xi[NBASE + 4 * z + k] * TT[c]);
  }
  for (int k = 0; k < 2; k++) s.gate_rows(rGATE + k, k, te[eGATE + k]);
  s.wiring(PROG[child], te);
}
template <class S> void node_claims(S& s, const Powers& p, int child, CallUse* use) {
  auto& te = p.tau;
  node_common_claims(s, p, child, use);
  for (int r = 0; r < KA; r++) s.run(coef_id(PU, 12, -1), D * r, D, neg(te[eT] * p.sg[r] * p.ph), xXI);
  s.run(coef_id(PU, 13, -1), 0, D, te[eY] * p.ph, xXI, true);
  s.run(coef_id(PU, 12, -1), 1024, 256, neg(te[eV] * p.ph), xXI);
  s.row(rI, free_place(I_SYM), neg(te[eSYM]));
  for (int x = 0; x < NBASE; x++) s.row(rI, free_place(x), te[eX] * p.xi[x]);
  s.planes(rA0, nES, 4, te[eWE]);
  for (int k = 0; k < 3; k++) {
    digest_free(s, p, coef_id(PU, 13, -1), 384 + 192 * k, coef_id(PU, 14, -1), 224 * k, te[eB2 + k],
                te[eB3 + k]);
    s.constant((te[eWE] * p.odd4 * p.xi[k]).s(15));
    for (int h = 0; h < 2; h++) use[2 * k + h].count = te[eWE] * p.xi[64 * h + k];
    for (int n = 0; n < DG; n++)
      use[2 * k + 1].out[n] = (te[eOUT] * p.sg[n / 5] * TT[k]).s(1ULL << 8 * (n % 5));
  }
  for (int w = 0; w < 5; w++) s.row(rI, free_place(I_DIG + w), neg(te[eOUT] * p.sg[w]));
}
template <class S> void leaf_claims(S& s, const Powers& p, CallUse* use) {
  auto& te = p.tau;
  K x64 = p.xi[64];
  // weights shared by the four leaves, up to the factor tau^(64(n+1)) that the program applies
  for (int r = 0; r < LER; r++) {
    K w = neg(p.sg[r]), v = w * x64;
    for (int j = 0; j < 5; j++) {
      s.message(lW + j, row_t(j, r), w), s.message(lW + j, row_t(j, r) + 4, v);
      if (!j) w = w.s(1024), v = v.s(1024);
    }
  }
  for (int e = 0; e < 24; e++) {
    K w = neg(te[kU] * p.sg[e]);
    for (int j = 0; j < 5; j++) s.message(lW + j, row_u(j, e), w);
  }
  K mask[36];  // the weights of the gamma_e on the mask rows
  for (int t = 0; t < 36; t++) {
    const u64 digit[3] = {1, 28, 784};
    mask[t] = p.sg[2 * t / 3].s(digit[2 * t % 3]) + (p.sg[(2 * t + 1) / 3] * x64).s(digit[(2 * t + 1) % 3]);
  }
  for (int c = 0; c < 3; c++) {
    K w = neg(te[kF] * TT[c]), v = te[kL4] * TT[c];
    for (int i = 0, k = 0; i < 5; i++)
      for (int j = i; j < 5; j++) s.message(i ? lH + k++ : lW + j, row_h(i, j, c), w);
    s.row(lL4, PG_G + 12 + c, neg(v));
    for (int j = 1; j <= 4; j++)
      s.row(lL4 + j, row_h(j, j, c), v), s.row(lL4 + j, PG_G + 3 * (j - 1) + c, neg(v));
  }
  for (int r = 0; r < LER; r++) s.run(r / 10, D * (r % 10), D, neg(p.sg[r] * p.ph), xXI);
  for (int r = 0; r < 3; r++) s.run(1, D + D * r, D, neg(te[kPRE1] * p.sg[r] * p.ph), xXI);
  auto free_cells = [&](int id, int o, const K& w) {
    s.run(id, o, 64, neg(w * p.c.xi), xXI), s.run(id, o, 63, neg(w * p.xi[127]), xXINV);
  };
  for (int e = 0; e < 24; e++) {
    K w = te[kU] * p.sg[e];
    free_cells(2 + e / 10, D * (e % 10), w), s.run(2 + e / 10, D * (e % 10) + 64, 64, neg(w * p.ph), xXI);
  }
  free_cells(5, 0, te[kF]), s.run(5, 64, 381, neg(te[kF] * p.ph * kpw(p.xinv, 127)), xXI);
  for (int k = 0; k < 2; k++) digest_free(s, p, 1, 512 + 192 * k, 4, 512 + 224 * k, te[kB2 + k], te[kB3 + k]);
  s.span(lPRE, 0, 384, 1, te[leaf_exp(0, kPRE1)]);
  s.span(lACX, 0, M, 1, te[3]);
  for (int t = 0; t < 8; t++) s.span(lV, 36 * t + 4, 28, 1, MINUS1.s(1 << t));
  s.kappa_rows(lZ, 4 * 316, 28, te[5]);
  for (int n = 0; n < 4; n++) {
    auto tk = [&](int k) { return te[leaf_exp(n, k)]; };
    int col = n / 2, A = lA + col;
    s.span(lTA, n, LI, 4, tk(kT)), s.span(lAC2, n, LI, 4, tk(kAC2));
    s.span(lXS + n, n, 316, 4, tk(kU)), s.span(lXS + n, 32 + n, 35, 36, neg(tk(kU)));
    s.row(lSIGN + n, 4 * SIGN_ROW + n, tk(kF) * p.xinv);
    for (int k = 0; k < 3; k++) {
      s.span(lSX + n, ZX_BL + 78 * n + 26 * k, LBL, 1, tk(kT).s(1 << 5 * k));
      for (int r = 0; r < LER; r++)
        s.row(lERR, ZX_ERR + 33 * n + 11 * k + r, (tk(kT) * p.sg[r]).s(1 << 5 * k));
    }
    s.span(lACX, ZX_BL + 78 * n + 52, LBL, 1, te[4] - te[3]),
        s.span(lACX, ZX_ERR + 33 * n + 22, LER, 1, te[4] - te[3]);
    for (int t = 0; t < 36; t++) s.row(lZ, 4 * (9 * t + 8) + n, tk(kU) * mask[t]);
    for (int a = 0; a < 21; a++) {
      K w = te[10 + 21 * col + a];
      if (n % 2 == 0) s.planes(A, win_row(a), 21, w), s.constant((w * p.J).s(1 << 20));
      else w *= x64;
      s.window(lWIN + n, a, neg(w));
    }
    s.planes(A, lES + 4 * (n % 2), 4, tk(kWE));
    for (int k = 0; k < 2; k++) {
      int h = 2 * (n % 2) + k, pre = R_PRE + 144 * h, o = R_O + 16 * h;
      CallUse* u = use + 4 * n + 2 * k;
      for (int r = 0; r < 3; r++) {
        s.planes(A, pre + 48 * r, 48, k ? tk(kPRE2) * p.sg[r] : neg(tk(kPRE1) * p.sg[r]));
        K w = tk(kWP + k) * p.sg[r];
        s.span(A, pre + 48 * r + 32, 16, 1, w), s.planes(A, lPS + 12 * h + 4 * r, 4, w),
            s.constant((w * p.J).s(15));
      }
      digest_claims(s, p, A, lS2 + col, lS3 + col, pre, 144, k ? o - 16 : -1, o, lK2 + 5 * h, lK3 + 2 * h,
                    tk(kB2 + k), tk(kB3 + k), u);
      K w = tk(kWO + k);
      s.span(A, o + 4, 12, 1, w), s.planes(A, lOS + 4 * h, 4, w), s.constant((w * p.J).s(11));
      s.constant((tk(kWE) * p.odd4 * p.xi[k]).s(15));
      for (int c = 0; c < 2; c++) u[c].count = tk(kWE) * p.xi[64 * c + k];
      for (int i = 0; i < DG; i++)
        u[1].out[i] = tk(kOUT + (DG * k + i) / 5).s(1ULL << 8 * ((DG * k + i) % 5));
    }
  }
}
// Weights on whole hash lanes: word[n] on the word of lane n (times sigma^u on call u),
// carry[j] on carry cell j, link[e] on output word e as the next call's input, xor_[n] in the XOR tests.
struct HashWeights {
  CallUse use[NCALLS];
  K word[512], carry[32 * CARRY_LANES], link[8], xor_[512], constant;
  void compute(const Powers& p, const K* L324) {
    K even, odd, te[248], x[324];
    for (int u = 0; u < NCALLS; u++) (u % 2 ? odd : even) += p.sg[u];
    axpy(te, p.tau.data(), p.hash0, 248, false), axpy(x, L324, p.c.sigma, 324, false);
    for (size_t e = 0; e < HL_.eqs.size(); e++) {
      auto& z = HL_.eqs[e];
      const K& w = te[e];
      for (auto& t : z.lanes) word[t.first] += t.second > 0 ? w : neg(w);
      for (int j = 0; j < z.ncarry; j++) carry[z.carry + j] = w.s(1ULL << (32 + j));
      if (z.even | z.odd) constant += w * (even.s(z.even) + odd.s(z.odd));
      if (e < 8) link[e] = neg(w * p.c.sigma);
    }
    for (size_t u = 0; u < HL_.tests.size(); u++) {
      auto& t = HL_.tests[u];
      if (t.b < 0) continue;
      xor_[t.a] -= x[u], xor_[t.b] -= x[u], xor_[t.c] += x[u];
    }
  }
  void shift_slot(int z, const K& f) {
    for (int u = 16 * z; u < 16 * z + 16; u++) {
      use[u].word *= f, use[u].count *= f;
      if (u % 2)
        for (auto& x : use[u].out) x *= f;
    }
  }
};
