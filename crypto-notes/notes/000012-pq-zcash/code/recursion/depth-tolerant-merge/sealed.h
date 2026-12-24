// The sealed claims of Section G: the claims of a node slot, with the top as the child.
#pragma once
#include "coder.h"
#include "fill.h"
#include "seal.h"

const int AUX = 12, AUX_PRE = 64, AUX_G = 184, AUX_ROWS = 240;
const SealShape SEAL_SHAPE = {{M, M, M, M, M, M, M, M, R_O + 48, nV + 416, M, M, AUX_ROWS},
                              {6, 8, 7, 7, 7, 7, 7, 6, 1, 1, 6, 6, 6}};
struct ClearPart {
  K base[8];
  u32 e[3][32], norm[7];
};
const size_t CLEAR_BYTES = 8 * 18 + 3 * 128 + 7 * 4;
static Bytes clear_bytes(const ClearPart& c) {
  Writer w;
  for (auto& x : c.base) w.ext(x);
  w.bytes(c.e, sizeof c.e), w.bytes(c.norm, sizeof c.norm);
  return w.b;
}
static Bytes seal_prefix(const NodeRecord& n, const Bytes& clear) {
  Writer w;
  u8 s = shape_byte(n.id);
  w.bytes(ID_NODE, 32), w.bytes(&s, 1), w.bytes(n.chain[2], 32), w.bytes(clear.data(), clear.size());
  return w.b;
}
// out[i] = sum_{rho < rows} sigma^rho A_{rho,i}(xi), for rows = 3 and 8
static void matrix_forms(const Powers& p, K* three, K* eight) {
  for (int i = 0; i < M; i++) {
    Acc s;
    for (int r = 0; r < KA; r++) {
      __m512i lo[3], hi[3];
      for (int c = 0; c < 3; c++) lo[c] = hi[c] = _mm512_setzero_si512();
      static u64 w[3][D];
      if (i + r == 0)
        for (int l = 0; l < 3 * D; l++) w[l % 3][l / 3] = p.xi[l / 3].a[l % 3];
      for (int l = 0; l < D; l += 8) {
        __m512i v = _mm512_loadu_si512(&MX.A[((size_t)r * M + i) * D + l]);
        for (int c = 0; c < 3; c++) mac(lo[c], hi[c], v, _mm512_loadu_si512(w[c] + l));
      }
      K v;
      for (int c = 0; c < 3; c++) v.a[c] = red(_mm512_reduce_add_epi64(rdq(lo[c], hi[c])));
      s.add(p.sg[r], v);
      if (r == 2) three[i] = s.get();
    }
    eight[i] = s.get();
  }
}
static SealClaims sealed_claims(const NodeRecord& n, const ClearPart& clear, const SealRho& rho) {
  fresh_vector(true);
  NodeId id;
  id.shape = NL, id.child[0] = n.id.shape;
  Powers p({rho.tau, rho.xi, rho.sigma, rho.nu, rho.kappa}, tau_count(id));
  auto& te = p.tau;
  Expand ex(p, NROW_N);
  CallUse use[6];
  node_common_claims(ex, p, n.id.shape, use);
  ex.run(coef_id(PU, 13, -1), 0, D, te[eY] * p.ph, xXI, true);
  ex.run(coef_id(PU, 12, -1), 1024, 256, neg(te[eV] * p.ph), xXI);
  for (int k = 0; k < 3; k++)
    digest_free(ex, p, coef_id(PU, 13, -1), 384 + 192 * k, coef_id(PU, 14, -1), 224 * k, te[eB2 + k],
                te[eB3 + k]);
  static NodeBody copy;
  write_node_copy(copy.mc.data(), 0, n.psi, n.cj);
  KV I = n.I;
  I[free_place(bU)] = I[free_place(I_SYM)] = K();
  K child[NX], base[NX];
  for (int x = 0; x < NX; x++) child[x] = x < NBASE ? I[free_place(x)] : clear.base[x - NBASE];
  base[bXI] = p.c.xi, base[bXINV] = p.xinv, base[NBASE] = child[bXI];
  Expand* exs[3] = {&ex, 0, 0};
  Poly poly{true, id, p, exs, &copy, base, 0, 0, child, I.data()};
  Describe<Poly> d(poly, NL);
  d.tables(), d.node(0);
  // the products that stand for the commitments, and the auxiliary rows
  K *three = fresh_vector(), *eight = fresh_vector(), *up = zero_vector(), *down = zero_vector();
  matrix_forms(p, three, eight);
  Poly::V tot = d.tot - poly.mul(poly.values(eight), d.Y(Z0, gXIK) + d.Y(Z1, gXIK) * K(64)) * te[eT];
  for (int k = 0; k < 5; k++) tot = tot - poly.mul(poly.values(three), d.Y(MA + k, gXIK)) * te[ePRE + k];
  K constant = neg(ex.cst), inv16 = kpw(p.xinv, 16), down_r(1);
  for (int r = 0; r < 8; r++, down_r *= inv16) {
    for (int k = 0; k < KA; k++) up[8 * k + r] = neg(te[eT] * p.sg[k] * p.ph * p.xi[16 * r]);
    for (int k = 0; k < 15; k++)
      up[AUX_PRE + 8 * k + r] = te[ePRE + k / 3] * p.sg[k % 3] * p.ph * p.xi[16 * r];
    for (int k = 0; k < 7; k++) {
      up[AUX_G + 8 * k + r] = neg(te[eAC + k] * p.xi[16 * r + 1]);
      down[AUX_G + 8 * k + r] = neg(te[eAC + k] * down_r * p.xinv);
    }
  }
  for (int h = 0; h < 2; h++) {
    Factor* f = poly.make(Factor::FORM);
    f->col = AUX;
    K x(1);
    for (int a = 0; a < 16; a++, x *= h ? p.xinv : p.c.xi)
      for (int k = 0; k < 8; k++) f->pi[8 * a + k] = x.s(1ULL << 6 * k);
    tot = tot + poly.mul(poly.values(h ? down : up), Poly::single(f));
  }
  for (int k = 0; k < 7; k++) constant -= te[eAC + k].s(clear.norm[k]);
  for (int k = 0; k < 8; k++)
    if (node_slot(n.id.shape, k / 4)) constant -= te[eX] * p.xi[NBASE + k] * clear.base[k];
  for (int k = 0; k < 3; k++)
    for (int w = 0; w < 32; w++) constant += (use[2 * k + w / 16].word * p.xi[4 * (w % 16)]).s(clear.e[k][w]);
  // collect the weights by their forms
  poly.gather(tot);
  std::map<std::pair<int, int>, KV> terms;
  std::map<int, Factor*> forms;
  static FV buf(8 * M);
  for (auto& r : poly.reads) {
    for (int i = 0; i < M; i++) memcpy(&buf[8 * i], r.second[i].a, 24);
    ntt(buf.data(), M, 8, 1);
    KV& w = terms[{r.first->id, -1}];
    w.resize(M);
    for (int i = 0; i < M; i++) w[i] += K(buf[8 * i], buf[8 * i + 1], buf[8 * i + 2]);
    forms[r.first->id] = r.first;
  }
  for (auto& m : poly.products) {
    int k[2] = {-1, -1}, nf = 0;
    KV w(M, m.c);
    for (int i = 0; i < m.n; i++)
      if (m.f[i]->kind == Factor::FORM) forms[k[nf++] = m.f[i]->id] = m.f[i];
      else
        for (int j = 0; j < M; j++) w[j] *= m.f[i]->v[j];
    if (!nf) {
      for (auto& x : w) constant += x;
      continue;
    }
    if (nf == 2 && k[0] > k[1]) std::swap(k[0], k[1]);
    KV& t = terms[{k[0], k[1]}];
    t.resize(M);
    for (int j = 0; j < M; j++) t[j] += w[j];
  }
  SealClaims out;
  out.constant = constant;
  // forms are numbered in the order of their columns and weights
  std::map<std::pair<int, std::string>, vector<int>> sorted;
  for (auto& f : forms) {
    K pi[D];
    Poly::weights(*f.second, K(1), pi);
    sorted[{f.second->col, std::string((char*)pi, sizeof pi)}].push_back(f.first);
  }
  std::map<int, int> number = {{-1, -1}};
  for (auto& f : sorted) {
    for (int id : f.second) number[id] = out.forms.size();
    out.forms.emplace_back();
    out.forms.back().col = f.first.first;
    memcpy((void*)out.forms.back().pi, f.first.second.data(), sizeof(K) * D);
  }
  for (auto& t : terms) out.terms.push_back({t.second, number[t.first.first], number[t.first.second]});
  return out;
}
// the unreduced products A_rho W, for the quotients; hi[r][k] is the coefficient of X^(128+k)
static void high_parts(const i16* w, int rows, u64 (*hi)[D]) {
  for (int r = 0; r < rows; r++) {
    __int128 s[D] = {0};
    for (int i = 0; i < M; i++) {
      const u64* a = &MX.A[((size_t)r * M + i) * D];
      i64 lo[D] = {0}, up[D] = {0}, al[D], ah[D];
      for (int l = 0; l < D; l++) al[l] = a[l] & 0xffffff, ah[l] = a[l] >> 24;
      for (int k = 1; k < D; k++) {
        int c = w[i * D + k];
        for (int l = D - k; l < D; l++)
          lo[k + l - D] += (i64)c * (int)al[l], up[k + l - D] += (i64)c * (int)ah[l];
      }
      for (int l = 0; l < D; l++) s[l] += lo[l] + ((__int128)up[l] << 24);
    }
    for (int l = 0; l < D; l++) {
      __int128 e = s[l] % (__int128)q;
      hi[r][l] = e < 0 ? e + q : e;
    }
  }
}
struct SealHooks {
  virtual void table(Columns&, ClearPart&) {}
};
static Bytes seal_node(const NodeRecord& n, const NodeBody& b, SealHooks* hook = 0, int* nforms = 0) {
  static Columns C;
  static NodeFill f;
  static FV cf(16 * M);
  node_slot_body(C, 0, n, b, f);
  static u64 p[5][KA * D];
  Hat h;
  hats(vector<const i16*>(C.col + MA, C.col + MA + 5), h);
  names(h, p[0], 3);
  KV I(M);
  f.nat.run(n, b, f.cfT.data());
  node_slot_bits(C, 0, n, b, p, f);
  node_slot_quotients(n, b, f, cf.data());
  for (int k = 0; k < 1024; k++) cf[16 * k + 12] = 0;
  node_slot_wires(C, 0, I, f.nat, cf.data());
  ClearPart clear;
  u64 *aux = C.vals[AUX], hi[KA][D], o[256];
  memset(aux, 0, 8 * 16 * M);
  static Col z(N);
  for (int i = 0; i < N; i++) z[i] = b.z[i];
  high_parts(z.data(), KA, hi);
  for (int r = 0; r < KA; r++) {
    fold_messages(n.cj, [&](int j, int l) { return b.a(j, r * D + l); }, o);
    for (int l = 0; l < D; l++) aux[D * r + l] = sb(o[D + l], hi[r][l]);
  }
  for (int k = 0; k < 5; k++) high_parts(C.col[MA + k], 3, (u64(*)[D])(aux + 16 * AUX_PRE + 3 * D * k));
  for (int k = 0; k < 7; k++) {
    i64 g[D];
    acorr(C.col[k], g);
    clear.norm[k] = g[0];
    for (int l = 1; l < D; l++) aux[16 * AUX_G + D * k + l - 1] = fq(g[l]);
  }
  digits16(aux, C.col[AUX]);
  std::copy(f.nat.base + NBASE, f.nat.base + NX, clear.base);
  for (int k = 0; k < 3; k++) memcpy(clear.e[k], f.g[k].e, 128);
  if (hook) hook->table(C, clear);
  Bytes out = clear_bytes(clear);
  Bytes proof = seal_prove(SEAL_SHAPE, vector<const i16*>(C.col, C.col + 13), seal_prefix(n, out),
                           [&](const SealRho& r) {
                             SealClaims c = sealed_claims(n, clear, r);
                             if (nforms) *nforms = c.forms.size();
                             return c;
                           });
  out.insert(out.end(), proof.begin(), proof.end());
  return out;
}
static bool check_seal(const NodeRecord& n, const Bytes& s) {
  if (s.size() < CLEAR_BYTES) return false;
  ClearPart clear;
  Reader r(s.data(), CLEAR_BYTES);
  for (auto& x : clear.base) x = r.ext();
  r.bytes(clear.e, sizeof clear.e), r.bytes(clear.norm, sizeof clear.norm);
  if (!r.done()) return false;
  for (int k = 0; k < 3; k++) {
    u8 d[DG];
    hash_h(clear.e[k], d);
    if (memcmp(d, n.d[k], DG)) return false;
    for (u32 w : clear.e[k])
      if (w >> 16 == 0xffff) return false;
  }
  for (int k = 0; k < 7; k++)
    if (clear.norm[k] > g_bound(true, k)) return false;
  for (int k = 0; k < 8; k++)
    if (!node_slot(n.id.shape, k / 4) && !clear.base[k].z()) return false;
  return seal_verify(SEAL_SHAPE, seal_prefix(n, Bytes(s.begin(), s.begin() + CLEAR_BYTES)),
                     Bytes(s.begin() + CLEAR_BYTES, s.end()),
                     [&](const SealRho& x) { return sealed_claims(n, clear, x); });
}
