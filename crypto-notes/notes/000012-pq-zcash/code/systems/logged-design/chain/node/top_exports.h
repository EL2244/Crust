// top_exports.h: the functions of top_api.h, included at the end of library.cpp.
#include "top_api.h"
static NRec* topRec(void* p) { return (NRec*)(Rec*)p; }
static int topShape(int ty, nd_shape* o) {
  if (ty < 0 || ty > 31 || !TY[ty] || TY[ty]->cls != 1) return 1;
  NT& T = *(NT*)TY[ty];
  *o = {T.c6, T.f, T.G, T.t, T.dep, T.rho, T.mu, T.ps, T.cb, T.NL, T.ng, T.za, T.N2, T.NQ, T.ms, T.m2, T.nc0, T.nr, T.dp, T.cp, T.cw};
  for (int i = 0; i < 8; i++) o->L[i] = T.w[i].L, o->B[i] = T.w[i].B, o->c0[i] = T.w[i].c0;
  return 0;
}
static void topRecord(void* p, nd_record* o) {
  NRec* r = topRec(p); NT& T = *(NT*)r->ty; memset(o, 0, sizeof *o);
  o->ty = T.id; o->depth = r->pd[0]; memcpy(o->name, r->name, 32);
  for (int i = 0; i < 8; i++) if (T.w[i].B) memcpy(o->d[T.ri[i]], r->d[i], 64), o->place[T.ri[i]] = r->pj[i];
  memcpy(o->pos, r->pos, 2 * T.t); memcpy(o->y, r->y, 16); memcpy(o->a, r->a, 16 * T.f);
  memcpy(o->r1, &r->r1, 16); memcpy(o->r2, &r->r2, 16); memcpy(o->t, &r->t, 16); memcpy(o->th, r->th, 16);
  memcpy(T.c6 ? o->nv : o->r3, T.c6 ? &r->nv : &r->r3, 16); memcpy(o->u13, r->u13, 16 * 13);
  alignas(64) K x[64]; auto put = [&](const KV* v, nd_k* d) { kv2aos(v, x); memcpy(d, x, 1024); };
  put(&r->a1, o->a1); put(&r->uu, o->uu); put(&r->uh, o->uh); put(r->ud[0], o->ud); put(&r->LA, o->LA);
}
static const void* topSeeds(void* p, size_t* n) { NRec* r = topRec(p); NT& T = *(NT*)r->ty; pinx(T, r); *n = (T.cb + 68) * T.jc * 128 * T.ps; return PU; }
static void topColumns(void* p, nd_k* w) {
  NRec* r = topRec(p); NT& T = *(NT*)r->ty; evalq(T, r, 1); alignas(64) K x[64];
  for (int q = 0; q < T.t; q++) for (int b = 0; 64 * b < 4 * T.NL; b++) {
    kv2aos(OB[q] + b, x); memcpy(w + 4 * T.NL * q + 64 * b, x, 16 * std::min(64, 4 * T.NL - 64 * b));
  }
}
// The weight of a symbol at the point x is the sum over j of X_j(x) times a coefficient: u_b[j] v_z[j] from the seeds, and tau_8 times an entry of
// the table that multm writes. So the columns are summed first, block by block: Om_j = sum over q of e X_j(x_q).
static void topFold(void* p, const nd_k* e, nd_k* out) {
  NRec* r = topRec(p); NT& T = *(NT*)r->ty; int np = 2 * T.ps, jc = T.jc, extra = nex(T.wc), tail = std::min(64, 4 * T.NL - 64 * (T.cb - 1)), nz = 128 * T.mu;
  pinx(T, r); multm(T, r, ZB);
  static KV Om[32], S[3][18], u, t; alignas(64) static K Oj[24][256], lq[64], g[64];
  auto timesSeed = [&](const KV* a, int row, int c) {   // the seeds lie in a subfield
    const V* x = PU + (row * jc + c) * np;
    if (np == 4) UN for (int i = 0; i < 16; i += 4) mul<4>(a->p + i, x, t.p + i); else UN for (int i = 0; i < 16; i += 8) mul<8>(a->p + i, x, t.p + i);
    return &t;
  };
  for (int h = 0; h < 2; h++) {
    KV body, side; k0(&body); k0(&side); memset((void*)S, 0, sizeof S); memset(Oj, 0, sizeof Oj);
    for (int b = 0; b < T.cb; b++) {
      for (int q = 0; q < T.t; q++) memcpy(lq + q, e[(h * T.t + q) * T.cb + b], 16);
      omega(T, r, lq, std::max(jc, 2 * T.mu), Om, h || b);
      for (int c = 0; c < jc; c++) { timesSeed(Om + c, b, c); ka(S[b == T.cb - 1] + c, &t); if (b < extra) ka(S[2] + c, &t); }   // 0: all blocks but the last; 1: the last; 2: lane 16
      for (int c = 0; c < 2 * T.mu; c++) kv2aos(Om + c, Oj[b] + 64 * c);
      for (int j = 0; j < nz; j++) { V* z = ZM(ZB, 4, b, j); UN for (int i = 0; i < 8; i++) bma(z[0], z[1], bm(((u16*)(Oj[b] + j))[i]), body.p[2 * i], body.p[2 * i + 1]); }
    }
    for (int j = 0; j < nz && extra; j++) {
      for (int m = 0; m < 64; m++) g[m] = Oj[m >> 2][j];
      aos2kv(g, &u); V* z = ZM(ZB, 4, T.cb, j); UN for (int i = 0; i < 16; i += 2) mul<2>(u.p + i, z, t.p + i);
      ka(&side, &t);
    }
    for (int c = 0; c < jc; c++) ka(S[1] + c, S[0] + c);
    for (int k = 0; k < 3; k++) if (T.rho & 63) kmz(S[k] + jc - 1, (1ULL << (T.rho & 63)) - 1, S[k] + jc - 1);
    K a[68] = {}; kv2aos(&body, a); kv2aos(&side, g); for (int m = 0; m < 64; m++) a[64 + (m & 3)] = kx(a[64 + (m & 3)], g[m]);
    for (int z = 0; z < 68; z++) {
      KV s; k0(&s); for (int c = 0; c < jc; c++) ka(&s, timesSeed(S[z > 63 ? 2 : z < tail] + c, T.cb + z, c));
      K y = kx(hs(&s), sm(a[z], tau(8))); memcpy(out[68 * h + z], &y, 16);
    }
  }
}
static int topCalls(void* p, const u8* b, size_t n, void* In) {
  Rec* r = (Rec*)p; Body* x; int bad = open_(r, {b, n}, 5, &x);
  if (x) memcpy(In, x->In, 200 * r->ty->nc);
  return bad;
}
extern "C" __attribute__((visibility("default"))) const nd_top nd_tops = {topShape, topRecord, topSeeds, topColumns, topFold, topCalls};
