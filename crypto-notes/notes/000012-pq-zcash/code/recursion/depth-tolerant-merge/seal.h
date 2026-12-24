// The final proof of Section G, steps 0 to 7, for any table and any list of claims on it.
#pragma once
#include "seal_field.h"
#include <functional>

// per column; width 1 marks bit rows
struct SealShape {
  vector<int> rows, width;
};
struct SealRho {
  K tau, xi, sigma, nu, kappa;
};
// constant + sum over rows i and terms of weight[i] * form_k1(i) * form_k2(i) = 0
struct SealClaims {
  struct Form {
    int col;
    K pi[D];
  };
  // weight has M entries; k2 = -1 if there is one form
  struct Term {
    KV weight;
    int k1, k2;
  };
  K constant;
  vector<Form> forms;
  vector<Term> terms;
};
typedef std::function<SealClaims(const SealRho&)> SealClaimsFn;

// The parameters are constants of the verifier; seal_params.py has their round errors.
struct SealLevel {
  int mu, depth, queries;
};
const vector<SealLevel> SEAL_TREES = {{12, 20, 22}, {8, 19, 16}};
const int G_UPSILON = 8, G_COLUMNS = 20, G_SAMPLE = 0, G_QUERY = 22, G_FOLD = 16;
const int ROW_BITS = 11, PLACE_BITS = 17, MAX_FORMS = 130;

// ---- Arithmetic modulo p' = 2^110 - 21.
const U PP = ((U)1 << 110) - 21;
static inline U pp_reduce(U x) {
  x = (x & (((U)1 << 110) - 1)) + 21 * (x >> 110);
  return x >= PP ? x - PP : x;
}
static inline U pp_shift55(U x) { return pp_reduce(((x & (((U)1 << 55) - 1)) << 55) + 21 * (x >> 55)); }
static U pp_mul(U a, U b) {  // a, b below 2^110
  const u64 m = (1ULL << 55) - 1;
  u64 a0 = a & m, a1 = a >> 55, b0 = b & m, b1 = b >> 55;
  return pp_reduce(pp_reduce((U)a0 * b0 + 21 * ((U)a1 * b1)) + pp_shift55((U)a0 * b1 + (U)a1 * b0));
}
static U pp_inv(U a) {
  U r = 1;
  for (U e = PP - 2; e; e >>= 1, a = pp_mul(a, a))
    if (e & 1) r = pp_mul(r, a);
  return r;
}
static inline u64 limb(const K& a, int c, int u) { return u ? a.a[c] >> 26 : a.a[c] & ((1 << 26) - 1); }

static KV k_eq(const KV& r) {
  KV e((size_t)1 << r.size());
  e[0] = K(1);
  for (size_t j = 0; j < r.size(); j++)
    for (size_t i = 0; i < (size_t)1 << j; i++)
      e[i + ((size_t)1 << j)] = e[i] * r[j], e[i] -= e[i + ((size_t)1 << j)];
  return e;
}
static void k_fold(KV& a, const K& z) {  // binds the lowest variable; missing entries are zero
  if (a.size() % 2) a.push_back(K());
  for (size_t i = 0; i < a.size() / 2; i++) a[i] = a[2 * i] + z * (a[2 * i + 1] - a[2 * i]);
  a.resize(a.size() / 2);
}
// A sum round: h holds all coefficients but that of Z, which is set from the claim v.
static K sum_round(Transcript& t, K* h, int degree, K& v) {
  t.msg(h, degree);
  t.arrow();
  K z = t.ext(), h1 = v - h[0] - h[0], top;
  for (int i = degree - 1; i >= 1; i--) h1 -= h[i], top = top * z + h[i];
  v = h[0] + z * (h1 + z * top);
  return z;
}
static G sum_round(Transcript& t, G h0, G h2, G& v, int work) {
  G h[2] = {h0, h2};
  t.msg(h, 2);
  t.arrow(work);
  G z = t.binary();
  v = h[0] + z * (v + h[1] + z * h[1]);
  return z;
}

struct SealCheat {  // what a prover does wrong in the tests
  int bend = 0;     // it alters what this many checks read, so that they pass
  int idle = -1;    // it does no work at this one among the arrows with work bits
  bool other_tree = false, odd_positions = false, opposite_values = false, wrong_sample = false,
       top_sum = false;
};
struct Seal {
  Transcript t;
  const SealShape& shape;
  const vector<const i16*>* cols;  // null for the verifier
  SealCheat cheat;
  struct Row {
    int col, i, width, place;
  };
  vector<Row> rows;
  size_t places = 0;
  GV words;

  Seal(const SealShape& s, const vector<const i16*>* c) : t(c != 0), shape(s), cols(c) {
    for (size_t j = 0; j < s.rows.size(); j++)
      for (int i = 0; i < s.rows[j]; i++)
        rows.push_back({(int)j, i, s.width[j], (int)places}), places += s.width[j];
  }
  bool bend() { return t.prover && cheat.bend > 0 && cheat.bend--; }
  static int offset(int width) { return width == 1 ? 0 : 1 << (width - 1); }
  void check(bool ok, const char* name) {
    if (!ok) t.refuse(name);
  }

  void pack_words(size_t length) {
    words.assign(length, G());
    for (auto& r : rows) {
      __m512i c[4], off = _mm512_set1_epi16(offset(r.width));
      for (int g = 0; g < 4; g++)
        c[g] = _mm512_add_epi16(_mm512_loadu_si512((*cols)[r.col] + r.i * D + 32 * g), off);
      for (int d = 0; d < r.width; d++) {
        u32 b[4];
        for (int g = 0; g < 4; g++) b[g] = _mm512_test_epi16_mask(c[g], _mm512_set1_epi16(1 << d));
        memcpy((void*)&words[r.place + d], b, 16);
      }
    }
  }

  // Step 1. Returns alpha for every row, and sets the lane weights eps and gamma_0.
  KV linear_claim(const SealClaimsFn& fn, KV& eps, K& gamma) {
    t.step = "1 one linear claim";
    t.arrow();
    SealRho rho;
    rho.tau = t.ext(), rho.xi = t.ext(), rho.sigma = t.ext(), rho.nu = t.ext(), rho.kappa = t.ext();
    check(!rho.xi.z(), "xi");
    SealClaims cl = fn(rho);
    size_t nf = cl.forms.size();
    assert(nf <= MAX_FORMS);
    vector<KV> lam(nf), lin(nf), quad;
    vector<const SealClaims::Term*> pairs;
    if (t.prover) {
      for (size_t k = 0; k < nf; k++) {
        lam[k].resize(M);
        contract((*cols)[cl.forms[k].col], cl.forms[k].pi, lam[k].data());
      }
      for (auto& term : cl.terms)
        if (term.k2 >= 0) pairs.push_back(&term), quad.push_back(term.weight);
        else if (lin[term.k1].empty()) lin[term.k1] = term.weight;
        else
          for (int i = 0; i < M; i++) lin[term.k1][i] += term.weight[i];
    }
    K v = neg(cl.constant);
    KV r;
    for (int round = 0; round < ROW_BITS; round++) {
      K h[3];  // coefficients 0, 2 and 3
      if (t.prover) {
        auto even = [](KV& a) {
          if (a.size() % 2) a.push_back(K());
        };
        for (auto& a : lam) even(a);
        for (size_t k = 0; k < nf; k++) {
          even(lin[k]);
          const K *w = lin[k].data(), *a = lam[k].data();
          for (size_t i = 0; i < lin[k].size(); i += 2)
            h[0] += w[i] * a[i], h[1] += (w[i + 1] - w[i]) * (a[i + 1] - a[i]);
        }
        for (size_t n = 0; n < pairs.size(); n++) {
          even(quad[n]);
          const K *w = quad[n].data(), *a = lam[pairs[n]->k1].data(), *b = lam[pairs[n]->k2].data();
          for (size_t i = 0; i < quad[n].size(); i += 2) {
            K dw = w[i + 1] - w[i], da = a[i + 1] - a[i], db = b[i + 1] - b[i];
            K low = a[i] * b[i], high = da * db, mid = a[i + 1] * b[i + 1] - low - high;
            h[0] += w[i] * low, h[1] += w[i] * high + dw * mid, h[2] += dw * high;
          }
        }
      }
      r.push_back(sum_round(t, h, 3, v));
      for (auto* list : {&lam, &lin, &quad})
        for (auto& a : *list)
          if (!a.empty()) k_fold(a, r.back());
    }
    KV er = k_eq(r), val(nf);
    for (size_t k = 0; k < nf && t.prover; k++) val[k] = lam[k][0];
    KV wt(cl.terms.size());
    for (size_t n = 0; n < wt.size(); n++)
      for (int i = 0; i < M; i++)
        if (!cl.terms[n].weight[i].z()) wt[n] += cl.terms[n].weight[i] * er[i];
    auto evaluate = [&] {
      K s;
      for (size_t n = 0; n < wt.size(); n++) {
        auto& term = cl.terms[n];
        s += term.k2 < 0 ? wt[n] * val[term.k1] : wt[n] * val[term.k1] * val[term.k2];
      }
      return s;
    };
    if (bend()) {  // the claim must be linear in what moves
      K a = evaluate();
      auto move = [&](const K& d) { val[0] += d, val[1] -= cheat.opposite_values ? d : K(); };
      move(K(1)), move((v - a) * kinv(evaluate() - a) - K(1));
    }
    t.msg(val.data(), nf);
    check(evaluate() == v, "forms");
    t.arrow();
    K theta = t.ext(), p(1);
    size_t nc = shape.rows.size();
    vector<KV> pi(nc, KV(D)), cell(nc, KV(D));
    v = K();
    for (size_t k = 0; k < nf; k++, p *= theta) {
      v += p * val[k];
      for (int l = 0; l < D; l++) pi[cl.forms[k].col][l] += p * cl.forms[k].pi[l];
    }
    for (size_t j = 0; j < nc && t.prover; j++) yeval((*cols)[j], er.data(), cell[j].data());
    KV rl;
    for (int round = 0; round < 7; round++) {
      K h[2];
      for (size_t j = 0; j < nc && t.prover; j++)
        for (size_t l = 0; l < pi[j].size(); l += 2)
          h[0] += pi[j][l] * cell[j][l], h[1] += (pi[j][l + 1] - pi[j][l]) * (cell[j][l + 1] - cell[j][l]);
      rl.push_back(sum_round(t, h, 2, v));
      for (size_t j = 0; j < nc; j++) k_fold(pi[j], rl.back()), k_fold(cell[j], rl.back());
    }
    eps = k_eq(rl);
    KV alpha(rows.size());
    gamma = v;
    for (size_t n = 0; n < rows.size(); n++) {
      alpha[n] = pi[rows[n].col][0] * er[rows[n].i];
      gamma += alpha[n].s(offset(rows[n].width));
    }
    return alpha;
  }

  // Step 2 and the check that opens step 3. Returns eta for every place, and sets the m_v.
  vector<U> limbs(const KV& alpha, const KV& eps, const K& gamma, U* m) {
    t.step = "2 limbs";
    U theta[5][3] = {};
    if (t.prover) {
      static u64 s[6][D];
      memset(s, 0, sizeof s);
      for (size_t n = 0; n < rows.size(); n++) {
        const i16* w = (*cols)[rows[n].col] + rows[n].i * D;
        int off = offset(rows[n].width), mask = (1 << rows[n].width) - 1;
        u32 c[D];
        for (int v = 0; v < D; v++) c[v] = (w[v] + off) & mask;
        for (int k = 0; k < 6; k++) {
          u32 a = limb(alpha[n], k / 2, k % 2);
          for (int v = 0; v < D; v++) s[k][v] += (u64)a * c[v];
        }
      }
      for (int v = 0; v < D; v++)
        for (int k = 0; k < 6; k++)
          for (int e = 0; e < 6; e++)
            theta[k / 2 + e / 2][k % 2 + e % 2] += (U)s[k][v] * limb(eps[v], e / 2, e % 2);
    }
    auto image = [&] {
      K s;
      for (int a = 0; a < 5; a++)
        for (int b = 0; b < 3; b++) s += kpw(TT[1], a).s(mu(red(theta[a][b]), pw(1 << 26, b)));
      return s;
    };
    if (bend()) {
      K d = gamma - image();
      for (int c = 0; c < 3; c++) theta[c][0] += d.a[c];
    }
    for (auto& row : theta)
      for (auto& x : row) t.msg((void*)&x, 12);
    check(image() == gamma, "Theta");
    t.arrow(G_UPSILON);
    U ups[2];
    for (auto& x : ups) do {
        x = 0;
        t.draw(&x, 14);
        x &= ((U)1 << 110) - 1;
      } while (x >= PP);
    U mono[5][3];
    for (int a = 0; a < 5; a++)
      for (int b = 0; b < 3; b++)
        mono[a][b] = b ? pp_mul(mono[a][b - 1], ups[1]) : a ? pp_mul(mono[a - 1][0], ups[0]) : 1;
    auto at_upsilon = [&](const K& x) {
      U lo = 0, hi = 0;
      for (int k = 0; k < 6; k++) {
        U c = mono[k / 2][k % 2];
        lo += (U)limb(x, k / 2, k % 2) * (u64)(c & ((1ULL << 55) - 1)),
            hi += (U)limb(x, k / 2, k % 2) * (u64)(c >> 55);
      }
      return pp_reduce(lo + pp_shift55(hi));
    };
    vector<U> eta(places);
    for (size_t n = 0; n < rows.size(); n++) {
      U x = at_upsilon(alpha[n]);
      for (int d = 0; d < rows[n].width; d++, x = pp_reduce(2 * x)) eta[rows[n].place + d] = x;
    }
    t.step = "3 exponent";
    if (t.prover) {
      static __m512i s[3][16];  // limbs of 40 bits
      memset((void*)s, 0, sizeof s);
      for (size_t x = 0; x < places; x++) {
        const u8* b = (const u8*)&words[x];
        for (int k = 0; k < 3; k++) {
          __m512i e = _mm512_set1_epi64((u64)(eta[x] >> 40 * k) & ((1ULL << 40) - 1));
          for (int g = 0; g < 16; g++) s[k][g] = _mm512_mask_add_epi64(s[k][g], b[g], s[k][g], e);
        }
      }
      for (int v = 0; v < D; v++)
        m[v] = (U)(u64)s[0][v / 8][v % 8] + ((U)(u64)s[1][v / 8][v % 8] << 40) +
               ((U)(u64)s[2][v / 8][v % 8] << 80);
    }
    auto gap = [&] {
      U s = 0;
      for (int a = 0; a < 5; a++)
        for (int b = 0; b < 3; b++) s = pp_reduce(s + pp_mul(theta[a][b], mono[a][b]));
      for (int v = 0; v < D; v++) s = pp_reduce(s + PP - pp_mul(at_upsilon(eps[v]), pp_reduce(m[v])));
      return s;
    };
    if (bend()) m[0] += pp_mul(gap(), pp_inv(at_upsilon(eps[0])));
    if (cheat.top_sum) m[D - 1] = ~(U)0;
    t.msg((void*)m, 16 * D);
    for (int v = 0; v < D; v++) check(m[v] != ~(U)0, "range of m_v");
    check(gap() == 0, "m_v");
    return eta;
  }

  // Row x of the leaves V_17: g[x] where the bit is set, and 1 elsewhere.
  void leaf_row(size_t x, const GV& g, G* out) const {
    static const u8 spread[16] = {0x00, 0x03, 0x0c, 0x0f, 0x30, 0x33, 0x3c, 0x3f,
                                  0xc0, 0xc3, 0xcc, 0xcf, 0xf0, 0xf3, 0xfc, 0xff};
    G4 one = g4_all(G1), e = x < places ? g4_all(g[x]) : one;
    const u8* b = (const u8*)&words[std::min(x, places - 1)];
    for (int k = 0; k < 32; k++)
      g4_store(out + 4 * k, _mm512_mask_blend_epi64(spread[b[k / 2] >> 4 * (k % 2) & 15], one, e));
  }
  // An eq round of degree 2 at the public value r, from the true h_0 and h_2.
  G eq_round(G h0, G h2, G r, G& v) {
    G h[2] = {t.prover ? (v + h0) * g_inv(r) + h2 : G(), h2};
    t.msg(h, 2);
    t.arrow();
    G z = t.binary();
    v = v + r * (h[0] + h[1]) + z * (h[0] + z * h[1]);
    return z;
  }
  // Step 3. Returns the weights a_x, and sets r'' and gamma.
  GV product_tree(const vector<U>& eta, const U* m, GV& rv, G& v) {
    static G pw8[16][256];  // w^(b * 256^k)
    if (pw8[0][0].zero())
      for (int k = 0; k < 16; k++) {
        G s = k ? pw8[k - 1][255] * pw8[k - 1][1] : G(2);
        pw8[k][0] = G1;
        for (int b = 1; b < 256; b++) pw8[k][b] = pw8[k][b - 1] * s;
      }
    auto power = [&](U e, int bytes) {
      G x = pw8[0][(u8)e], y = pw8[1][(u8)(e >> 8)];
      for (int k = 2; k < bytes; k += 2)
        x *= pw8[k][(u8)(e >> 8 * k)], y *= pw8[k + 1][(u8)(e >> (8 * k + 8))];
      return x * y;
    };
    GV g(places);
    for (size_t x = 0; x < places; x++) g[x] = power(eta[x], 14);
    // Layer i keeps count[i] rows of 128 values; the rows after them are all 1.
    size_t count[PLACE_BITS + 1];
    G* layer[PLACE_BITS + 1] = {};
    G *store = 0, *L = 0, *R = 0, ones[D], buf[4][D];
    count[PLACE_BITS] = places;
    for (int i = PLACE_BITS - 1; i >= 0; i--) count[i] = (count[i + 1] + 1) / 2;
    for (auto& x : ones) x = G1;
    auto row = [&](int i, size_t x, int slot) -> const G* {
      if (x >= count[i]) return ones;
      if (i < PLACE_BITS) return layer[i] + x * D;
      leaf_row(x, g, buf[slot]);
      return buf[slot];
    };
    if (t.prover) {
      size_t total = 2 * (count[PLACE_BITS - 2] + 1);
      for (int i = 1; i < PLACE_BITS; i++) total += count[i];
      store = (G*)aligned_alloc(2 << 20, (total * D * 16 + (2 << 20)) >> 21 << 21);
      madvise(store, total * D * 16, MADV_HUGEPAGE);
      L = store, R = L + (count[PLACE_BITS - 2] + 1) * D;
      G* p = R + (count[PLACE_BITS - 2] + 1) * D;
      for (int i = PLACE_BITS - 1; i >= 1; i--) {
        layer[i] = p, p += count[i] * D;
        for (size_t x = 0; x < count[i]; x++) {
          const G *a = row(i + 1, 2 * x, 0), *b = row(i + 1, 2 * x + 1, 1);
          for (int k = 0; k < D; k += 4)
            g4_store(layer[i] + x * D + k, g4_mul(g4_load(a + k), g4_load(b + k)));
        }
      }
    }
    t.arrow();
    rv = t.binary(7);
    GV rx, ev = g_eq(rv.data(), 7);
    v = G();
    for (int k = 0; k < D; k++) v += ev[k] * power(m[k], 16);
    for (int i = 0; i < PLACE_BITS; i++) {
      GV zx, zv;
      size_t n = count[i];  // rows of the two factors that differ from 1
      auto left = [&](size_t x, int s) {
        return zx.empty() ? row(i + 1, 2 * x, s) : x < n ? L + x * D : ones;
      };
      auto right = [&](size_t x, int s) {
        return zx.empty() ? row(i + 1, 2 * x + 1, s) : x < n ? R + x * D : ones;
      };
      for (int j = 0; j < i; j++) {
        G h0, h2;
        size_t half = (n + 1) / 2;
        if (t.prover) {
          GV ex = g_eq(rx.data() + j + 1, i - j - 1);
          h0 = G1;  // the eq weights add up to 1, and the rows of ones take what is left
          for (size_t x = 0; x < half; x++) {
            const G *a0 = left(2 * x, 0), *a1 = left(2 * x + 1, 1), *b0 = right(2 * x, 2),
                    *b1 = right(2 * x + 1, 3);
            G4Sum s0, s2;
            for (int k = 0; k < D; k += 4) {
              G4 a = g4_load(a0 + k), b = g4_load(b0 + k), e = g4_load(&ev[k]);
              s0.mac(g4_mul(a, b), e);
              s2.mac(g4_mul(g4_add(a, g4_load(a1 + k)), g4_add(b, g4_load(b1 + k))), e);
            }
            h0 += ex[x] * (s0.total() + G1), h2 += ex[x] * s2.total();
          }
        }
        G z = eq_round(h0, h2, rx[j], v);
        for (size_t x = 0; x < half && t.prover; x++) {
          g_fold(left(2 * x, 0), left(2 * x + 1, 1), z, L + x * D, D);
          g_fold(right(2 * x, 0), right(2 * x + 1, 1), z, R + x * D, D);
        }
        zx.push_back(z), n = half;
      }
      GV a(D), b(D);
      if (t.prover) std::copy_n(left(0, 0), D, a.begin()), std::copy_n(right(0, 1), D, b.begin());
      for (int j = 0; j < 7; j++) {
        G h0, h2;
        GV e = g_eq(rv.data() + j + 1, 6 - j);
        for (size_t k = 0; k < e.size() && t.prover; k++)
          h0 += e[k] * a[2 * k] * b[2 * k],
              h2 += e[k] * (a[2 * k] + a[2 * k + 1]) * (b[2 * k] + b[2 * k + 1]);
        G z = eq_round(h0, h2, rv[j], v);
        for (size_t k = 0; k < e.size(); k++)
          a[k] = a[2 * k] + z * (a[2 * k] + a[2 * k + 1]), b[k] = b[2 * k] + z * (b[2 * k] + b[2 * k + 1]);
        zv.push_back(z);
      }
      G f[2] = {a[0], b[0]};
      if (bend()) f[0] = v * g_inv(f[1]);
      t.msg(f, 2);
      check(f[0] * f[1] == v, "factors");
      t.arrow();
      G z = t.binary();
      v = f[0] + z * (f[0] + f[1]);
      zx.insert(zx.begin(), z);
      rx = zx, rv = zv, ev = g_eq(rv.data(), 7);
    }
    free(store);
    v += G1;
    GV a = g_eq(rx.data(), PLACE_BITS);
    a.resize(places);
    for (size_t x = 0; x < places; x++) a[x] *= g[x] + G1;
    return a;
  }

  // Step 4. Turns the weights a_x on bits into weights on words.
  void ring_switch(GV& a, const GV& rv, G& v) {
    t.step = "4 switch";
    alignas(64) G s[D];
    if (t.prover) {
      G4 acc[32];
      for (auto& x : acc) x = _mm512_setzero_si512();
      for (size_t x = 0; x < places; x++) {
        const u8* b = (const u8*)&words[x];
        G4 e = g4_all(a[x]);
        for (int k = 0; k < 32; k++) {
          u8 nib = b[k / 2] >> 4 * (k % 2) & 15;
          acc[k] = _mm512_mask_xor_epi64(acc[k], _pdep_u32(nib, 0x55) * 3, acc[k], e);
        }
      }
      for (int k = 0; k < 32; k++) g4_store(s + 4 * k, acc[k]);
    }
    GV ev = g_eq(rv.data(), 7);
    if (bend()) s[0] += (v + g_dot(ev.data(), s, D)) * g_inv(ev[0]);
    t.msg(s, D);
    check(g_dot(ev.data(), s, D) == v, "s_v");
    t.arrow();
    GV theta = t.binary(7);
    auto phi = std::make_unique<LinearMap>(g_eq(theta.data(), 7).data());
    for (auto& x : a) x = (*phi)(x);
    v = G();
    for (int k = 0; k < D; k++) v += g_monomial(k) * (*phi)(s[k]);
  }

  TreeValue send_root(const Tree* tree) {
    TreeValue root = {};
    if (tree) root = tree->value(tree->depth, 0);
    t.msg(root.data(), TV);
    return root;
  }
  // the values of the folded oracle at fresh positions
  GV query(const Tree* tree, const TreeValue& root, const SealLevel& lv, int columns, const GV& fold,
           vector<u64>& at) {
    t.arrow(G_QUERY);
    at.resize(lv.queries);
    for (auto& p : at) p = t.position(lv.depth);
    GV e = g_eq(fold.data(), fold.size()), out;
    for (auto& leaf : t.open(tree, root, at, columns, lv.depth))
      out.push_back(g_dot(e.data(), leaf.data(), columns));
    return out;
  }

  void run(const vector<u8>& prefix, const SealClaimsFn& fn) {
    setup_code();
    int mu0 = SEAL_TREES[0].mu, columns = (places + (1 << mu0) - 1) >> mu0, omega = 0;
    while (1 << omega < columns) omega++;
    assert(places <= 1 << PLACE_BITS);
    // Step 0
    t.step = "0 commit";
    int par[] = {G_UPSILON,
                 G_COLUMNS,
                 G_SAMPLE,
                 G_QUERY,
                 G_FOLD,
                 ROW_BITS,
                 PLACE_BITS,
                 (int)SEAL_TREES.size(),
                 (int)shape.rows.size(),
                 (int)prefix.size()};
    t.absorb(par, sizeof par), t.absorb(SEAL_TREES.data(), SEAL_TREES.size() * sizeof(SealLevel));
    t.absorb(shape.rows.data(), 4 * shape.rows.size()), t.absorb(shape.width.data(), 4 * shape.width.size());
    t.absorb(prefix.data(), prefix.size());
    std::unique_ptr<Tree> tree;
    GV committed;
    if (t.prover) {
      pack_words((size_t)columns << mu0);
      committed = words;
      if (cheat.other_tree) committed[0] += G1;
      tree.reset(new Tree(committed.data(), columns, mu0, SEAL_TREES[0].depth));
    }
    TreeValue root = send_root(tree.get());
    // Steps 1 to 4
    KV eps;
    K gamma;
    KV alpha = linear_claim(fn, eps, gamma);
    U m[D] = {};
    vector<U> eta = limbs(alpha, eps, gamma, m);
    GV rv;
    G v;
    GV w = product_tree(eta, m, rv, v);
    ring_switch(w, rv, v);
    // Step 5. A column's neighboring coordinates are neighbors in the list of places.
    t.step = "5 columns";
    w.resize((size_t)columns << mu0);
    GV y = words, r0;
    for (int j = 0; j < mu0; j++) {
      G h0, h2;
      for (size_t i = 0; i < y.size(); i += 2) h0 += w[i] * y[i], h2 += (w[i] + w[i + 1]) * (y[i] + y[i + 1]);
      G z = sum_round(t, h0, h2, v, 0);
      for (auto* a : {&w, &y}) {
        for (size_t i = 0; i < a->size() / 2; i++)
          (*a)[i] = (*a)[2 * i] + z * ((*a)[2 * i] + (*a)[2 * i + 1]);
        a->resize(a->size() / 2);
      }
      r0.push_back(z);
    }
    y.resize(columns);
    if (bend()) y[0] += (v + g_dot(w.data(), y.data(), columns)) * g_inv(w[0]);
    t.msg(y.data(), columns);
    check(g_dot(w.data(), y.data(), columns) == v, "y_c");
    t.arrow(G_COLUMNS);
    GV fold = t.binary(omega), ec = g_eq(fold.data(), omega), f((size_t)1 << mu0);
    v = g_dot(ec.data(), y.data(), columns);
    for (int c = 0; c < columns && t.prover; c++)
      for (size_t i = 0; i < f.size(); i++) f[i] += ec[c] * words[((size_t)c << mu0) + i];
    w = g_eq(r0.data(), mu0);
    // Step 6
    vector<u64> at;
    GV kept;  // the message under the current tree
    for (size_t l = 1; l < SEAL_TREES.size(); l++) {
      t.step = "6 levels";
      const SealLevel &prev = SEAL_TREES[l - 1], &lv = SEAL_TREES[l];
      std::unique_ptr<Tree> next;
      GV message = f;
      if (t.prover)
        next.reset(new Tree(message.data(), 1 << (prev.mu - lv.mu), lv.mu, lv.depth, cheat.odd_positions));
      TreeValue next_root = send_root(next.get());
      t.arrow(G_SAMPLE);
      GV zeta = t.binary(prev.mu), ez = g_eq(zeta.data(), prev.mu);
      G sample = g_dot(ez.data(), f.data(), f.size());
      if (cheat.wrong_sample) sample += G1;
      t.msg(&sample);
      GV opened = query(tree.get(), root, prev, columns, fold, at);
      t.arrow();
      G iota = t.binary(), p = iota;
      v += p * sample;
      for (size_t i = 0; i < w.size(); i++) w[i] += p * ez[i];
      for (size_t n = 0; n < at.size(); n++) {
        p *= iota;
        v += p * opened[n];
        GV row = code_row(at[n], prev.mu);
        for (size_t i = 0; i < w.size(); i++) w[i] += p * row[i];
      }
      fold.assign(prev.mu - lv.mu, G());
      for (int j = prev.mu - lv.mu - 1; j >= 0; j--) {  // halves of the blocks: the top bit first
        size_t h = w.size() / 2;
        G h0 = g_dot(w.data(), f.data(), h), h2;
        for (size_t i = 0; i < h && t.prover; i++) h2 += (w[i] + w[i + h]) * (f[i] + f[i + h]);
        fold[j] = sum_round(t, h0, h2, v, G_FOLD);
        for (auto* a : {&w, &f}) g_fold(a->data(), a->data() + h, fold[j], a->data(), h), a->resize(h);
      }
      tree.swap(next), kept.swap(message);
      root = next_root, columns = 1 << (prev.mu - lv.mu);
    }
    // Step 7
    t.step = "7 end";
    if (bend()) f[0] += (v + g_dot(w.data(), f.data(), f.size())) * g_inv(w[0]);
    t.msg(f.data(), f.size());
    check(g_dot(w.data(), f.data(), f.size()) == v, "last vector");
    GV opened = query(tree.get(), root, SEAL_TREES.back(), columns, fold, at);
    for (size_t n = 0; n < at.size(); n++)
      check(g_dot(code_row(at[n], SEAL_TREES.back().mu).data(), f.data(), f.size()) == opened[n],
            "positions");
  }
};
const int SEAL_CHECKS = 3 + PLACE_BITS + 3;  // the checks that a cheat can bend

// cols have M rows each, with zeros beyond shape.rows. The prefix holds id, ch and the clear part.
static vector<u8> seal_prove(const SealShape& shape, const vector<const i16*>& cols, const vector<u8>& prefix,
                             const SealClaimsFn& fn, SealCheat cheat = {},
                             std::map<std::string, size_t>* sizes = 0) {
  Seal s(shape, &cols);
  s.cheat = cheat, s.t.idle = cheat.idle;
  s.run(prefix, fn);
  if (sizes) *sizes = s.t.sizes;
  return s.t.bytes;
}
static bool seal_verify(const SealShape& shape, const vector<u8>& prefix, const vector<u8>& proof,
                        const SealClaimsFn& fn, Transcript* log = 0) {
  Seal s(shape, 0);
  s.t.bytes = proof;
  s.run(prefix, fn);
  s.check(s.t.pos == proof.size(), "length");
  if (log) *log = s.t;
  return !s.t.refused;
}
