// The node of Section C: record, body, queries and own values.
#pragma once
#include "own.h"

const int WORK_BITS = 14;
static u8 ID_NODE[32];
struct NodeRecord {
  NodeId id;
  u8 tag_in[8][TG], d[3][DG], chain[3][32], tag[TG];
  u32 ctr = 0;
  K fp[8], r, theta, a, s, u;
  Rho1 c;
  i16 psi[97][D];  // psi^(1), then psi^(2)
  i16 cj[P][D];
  Ch ch[P];
  KV I;  // the bases and own values
  bool work_ok = false, degenerate = false;
};
struct NodeBody {
  FV cf[4] = {FV(16 * M), FV(16 * M), FV(16 * M), FV(16 * M)};  // coefficients of M_a, M_b, M_2, M_3
  Col mc = Col(N);
  vector<int> z = vector<int>(N);
  u8 seed[8][2][32];  // the chain blocks from which an honest copy expands
  u64& a(int lane, int k) { return cf[lane / 16][16 * k + lane % 16]; }
  u64 a(int lane, int k) const { return cf[lane / 16][16 * k + lane % 16]; }
  u64& m3(int j, int k) { return cf[3][16 * (j % 2 * 512 + k) + j / 2]; }
  u64 m3(int j, int k) const { return cf[3][16 * (j % 2 * 512 + k) + j / 2]; }
  K y(int j, int l) const { return K(m3(j, 3 * l), m3(j, 3 * l + 1), m3(j, 3 * l + 2)); }
  K x(int lane, int o) const { return K(a(lane, o), a(lane, o + 1), a(lane, o + 2)); }
};
static inline bool used_position(int shape, int b) { return !node_slot(shape, b / 4) || b % 4 == 0; }
static u8 shape_byte(const NodeId& id) {
  int v = 0;
  for (int z = 0; z < 2; z++) v |= (node_slot(id.shape, z) ? 1 + id.child[z] : 0) << 2 * z;
  return v;
}

// psi: a table of 128-bit thresholds. Sixteen bits decide most samples; the rest read 112 more.
const int PSI_MAX = 63;
static U PSI_CDT[2 * PSI_MAX + 1];
static signed char PSI_FAST[(1 << 16) + 4];
static void setup_psi() {
  // the weights exp(-pi k^2 / 12.7^2), in fixed point
  typedef array<u64, 6> Big;
  auto mul = [](const Big& a, const Big& b) {  // fixed point with 192 fractional bits
    u64 t[12] = {0};
    for (int i = 0; i < 6; i++) {
      U c = 0;
      for (int j = 0; j < 6; j++) c += (U)a[i] * b[j] + t[i + j], t[i + j] = c, c >>= 64;
      t[i + 6] = c;
    }
    Big r;
    memcpy(r.data(), t + 3, 48);
    return r;
  };
  auto add = [](Big& a, const Big& b, bool minus) {
    U c = minus;
    for (int i = 0; i < 6; i++) c += (U)a[i] + (minus ? ~b[i] : b[i]), a[i] = c, c >>= 64;
  };
  auto small = [](Big a, u64 m, u64 d) {
    U c = 0;
    for (int i = 0; i < 6; i++) c += (U)a[i] * m, a[i] = c, c >>= 64;
    c = 0;
    for (int i = 5; i >= 0; i--) c = c << 64 | a[i], a[i] = c / d, c %= d;
    return a;
  };
  Big pi = {0xA4093822299F31D0ULL, 0x13198A2E03707344ULL, 0x243F6A8885A308D3ULL, 3, 0, 0},
      one = {0, 0, 0, 1, 0, 0};
  Big x = small(pi, 100, 127 * 127), b = one, term = one;  // b = exp(-pi / 12.7^2)
  for (int n = 1; n < 40; n++) term = small(mul(term, x), 1, n), add(b, term, n % 2);
  Big w[PSI_MAX + 1], step = b, b2 = mul(b, b), sum = one;
  w[0] = one;
  for (int k = 1; k <= PSI_MAX; k++)
    w[k] = mul(w[k - 1], step), step = mul(step, b2), add(sum, w[k], 0), add(sum, w[k], 0);
  Big r = small(one, 10, 127);  // 1 / sum by Newton's iteration, from 1 / 12.7
  for (int i = 0; i < 8; i++) {
    Big t = small(one, 2, 1);
    add(t, mul(sum, r), 1);
    r = mul(r, t);
  }
  Big acc = {0};
  for (int k = -PSI_MAX; k <= PSI_MAX; k++) {
    add(acc, w[abs(k)], 0);
    Big c = mul(acc, r);
    PSI_CDT[k + PSI_MAX] = c[3] || k == PSI_MAX ? ~(U)0 : (U)c[2] << 64 | c[1];
  }
  for (int v = 0, k = 0; v < 1 << 16; v++) {
    while (PSI_CDT[k] >> 112 < (U)v) k++;
    PSI_FAST[v] = PSI_CDT[k] >> 112 == (U)v ? -128 : k - PSI_MAX;
  }
}
static void expand_psi(const u8* seed, i16* out) {
  Oracle g(D_PSI);
  g.add(seed, 32);
  static unsigned short v[97 * D];
  g.get(v, sizeof v);
  for (int i0 = 0; i0 < 97 * D; i0 += 16) {
    __m512i ix = _mm512_cvtepu16_epi32(_mm256_loadu_si256((__m256i*)(v + i0)));
    __m512i s = _mm512_srai_epi32(_mm512_slli_epi32(_mm512_i32gather_epi32(ix, PSI_FAST, 1), 24), 24);
    _mm256_storeu_si256((__m256i*)(out + i0), _mm512_cvtepi32_epi16(s));
    for (int m = _mm512_cmpeq_epi32_mask(s, _mm512_set1_epi32(-128)); m; m &= m - 1) {
      int i = i0 + __builtin_ctz(m), k = 0;
      U x = 0;
      g.get(&x, 14);
      x |= (U)v[i] << 112;
      while (x > PSI_CDT[k]) k++;
      out[i] = k - PSI_MAX;
    }
  }
}
static void expand_c_node(const u8* seed, i16 (*c)[D], Ch* ch) {
  memset(c, 0, 2 * P * D);
  Oracle g(D_C_NODE);
  u8 part[P][128];
  g.add(seed, 32).get(part, sizeof part);
  for (int j = 0; j < P; j++) {
    for (int e = 0, i = 0; e < WT; i++) {
      u8 b = part[j][i % 128];  // c_j reads 128 bytes of its own, and then a far range of its own
      if (i >= 128) blake3_hasher_finalize_seek(&g.h, ((u64)(j + 1) << 40) + i, &b, 1);
      if (c[j][b >> 1]) continue;
      ch[j].pos[e] = b >> 1, c[j][b >> 1] = ch[j].sg[e] = b & 1 ? 1 : -1, e++;
    }
  }
}
static bool in_H(const K& x) { return !x.a[1] && !x.a[2] && pw(x.a[0], M) == 1; }
// degenerate challenges, round by round
static bool degenerate1(const NodeRecord& n) {
  return !(n.c.xi.a[1] | n.c.xi.a[2]) || in_H(n.c.nu) || in_H(n.c.kappa) ||
         (U)norm2(n.psi[0], 16 * D) * norm2(n.psi[16], 81 * D) > 29911889000ULL;  // 2^34.8
}
static bool degenerate2(const NodeRecord& n) { return n.r.z() || in_H(n.r) || n.r == n.c.kappa; }
static bool degenerate3(const NodeRecord& n) { return in_H(n.a); }
static void node_query1(NodeRecord& n) {
  Oracle g(D_NODE1);
  u8 sb_ = shape_byte(n.id);
  g.add(ID_NODE, 32).add(&sb_, 1).add(n.tag_in, sizeof n.tag_in).add(n.d[0], DG).get(n.chain[0], 32);
  n.c.tau = g.ext(), n.c.xi = g.ext(), n.c.sigma = g.ext(), n.c.nu = g.ext(), n.c.kappa = g.ext();
  expand_psi(n.chain[0], n.psi[0]);
  n.degenerate = degenerate1(n);
}
static void node_query2(NodeRecord& n) {
  Oracle g(D_NODE2);
  g.add(n.chain[0], 32).add(n.d[1], DG).get(n.chain[1], 32);
  n.r = g.ext(), n.theta = g.ext();
  n.degenerate |= degenerate2(n);
}
static void query3_input(const NodeRecord& n, u8* in) {  // 1 + 32 + 144 + 21 + 3 bytes
  in[0] = D_NODE3, memcpy(in + 1, n.chain[1], 32);
  for (int i = 0; i < 24; i++) memcpy(in + 33 + 6 * i, &n.fp[i / 3].a[i % 3], 6);
  memcpy(in + 177, n.d[2], DG), memcpy(in + 198, &n.ctr, 3);
}
static void node_query3(NodeRecord& n) {
  u8 in[201];
  query3_input(n, in);
  Oracle g(D_NODE3);
  unsigned short work;
  g.add(in + 1, 200).get(&work, 2);
  n.work_ok = !(work & ((1 << WORK_BITS) - 1));
  g.get(n.chain[2], 32);
  n.a = g.ext();
  n.degenerate |= degenerate3(n);
  expand_c_node(n.chain[2], n.cj, n.ch);
}
static void own_values(NodeRecord& n, const Powers& p, Point& x) {
  const Program& pr = PROG[n.id.shape];
  HashWeights h;
  std::unique_ptr<Evaluate> ev[3];
  for (int z = 0; z < 2; z++)
    if (node_slot(n.id.shape, z)) {
      ev[z].reset(new Evaluate(x, NROW_N, NCOEF + 3));
      node_claims(*ev[z], p, n.id.child[z], h.use + 16 * z);
    } else if (!ev[2]) {
      ev[2].reset(new Evaluate(x, NROW_L, 6));
      leaf_claims(*ev[2], p, h.use + 16 * z);
    } else std::copy(h.use, h.use + 16, h.use + 16);
  h.shift_slot(1, p.shift);
  h.compute(p, x.L324.data());
  K bits = x.kappa_all * p.tau[eBIT], hw[512], am = kpw(n.a, M);
  hash_lane_weights(h, p, x.L, bits, hw);
  K num = kpw(p.c.nu, M);
  K base[NBASE] = {p.c.xi,
                   p.xi[128],
                   p.xinv,
                   kpw(p.xinv, 128),
                   p.c.sigma,
                   p.sg[8],
                   p.sg[3],
                   p.xi[NX],
                   x.r,
                   x.rm,
                   p.c.nu,
                   kpw(p.c.nu, 324),
                   x.pr[16],
                   n.a,
                   am,
                   kpw(am, 128),
                   K(),
                   p.xi[16],
                   lagrange_one(p.c.nu, num, NONCE_ROW)};
  KV L16 = lagrange(x.pr[81], 16), L36 = lagrange(x.pr[36], 36);
  static const u64 im = inv_small(M);
  K rm_inv = kpw(x.rinv, M),
    pre[5] = {K(im), x.prefactor(81, 0), x.prefactor(81, 1), x.prefactor(324, 0), x.prefactor(648, 0)};
  n.I.assign(M, K());
  for (size_t u = 0; u < HL_.tests.size(); u++) n.I[4 * u] = hw[HL_.tests[u].a];
  for (size_t i = 0; i < pr.owns.size(); i++) {
    const Own& k = pr.owns[i];
    K v;
    switch (k[0]) {
      case oBASE: v = base[k[2]]; break;
      case oSYM: break;
      case oDIG:
        for (int c = 0; c < 3; c++) memcpy(&v.a[c], n.d[c] + 5 * k[2], k[2] < 4 ? 5 : 1);
        break;
      case oTAU: v = k[3] ? own_scalar(k, p).s(im) : own_scalar(k, p); break;
      case oRINV: v = x.pr[M - k[2]] * rm_inv; break;
      case oRHO: v = x.pr[k[3]].s(om[(M - k[2] * k[3] % M) % M]); break;
      case oL16: v = L16[k[2]]; break;
      case oL36: v = L36[k[2]]; break;
      case oLROW: v = x.L[k[2]].s(M); break;
      case oTHETA: v = n.theta; break;
      case oFP: v = n.fp[k[2]]; break;
      case oCONST: v = ev[k[1]]->cst; break;
      case oROW: v = ev[k[1]]->rows[k[2]].get(); break;
      case oCOEF: {
        int id = k[1] == 2 ? k[2] : k[2] < 0 ? idFT + cFT - k[2] : coef_id(k[2], k[3], k[4]);
        v = ev[k[1]]->coefs[id].get().s(im);
        if (k[1] < 2 && k[2] >= 0 && k[4] >= 0 && GEO[k[4]].ext) v *= x.ext;
        break;
      }
      case oSITE:
        v = site_weight(k, n.id, ev[k[1]]->sw);
        if (k[2] == sHL) v *= ((x.pr[648] + K(1)) * (x.pr[324] + K(1))).s(inv_small(4));
        else v *= pre[k[2] == sC81 ? 1 + k[4] : k[2] == sQH ? 3 : k[2] == sQB ? 4 : 0];
        break;
      case oBITS: v = k[2] ? bits * p.sg[2] : bits; break;
      case oHASHB: v = hw[HL_.tests[k[2]].b]; break;
      case oHASHC: v = h.constant; break;
      default: v = own_scalar(k, p);
    }
    n.I[pr.place[i]] = v;
  }
}
static void node_link(NodeRecord& n, const K& s) {
  Oracle g(D_NODE_LINK);
  g.add(n.chain[2], 32).add(s).get(n.tag, TG);
  n.s = s, n.u = g.ext();
  n.I[free_place(bU)] = n.u, n.I[free_place(I_SYM)] = s;
}
