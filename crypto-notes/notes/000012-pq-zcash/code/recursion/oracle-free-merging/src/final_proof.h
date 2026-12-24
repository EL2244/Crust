// final_proof.h: the final proof of Part 9. One routine walks the protocol for both sides; the parts under "if (P)" are the prover's.
#pragma once
#include "final_commit.h"
#include "final_walk.h"

struct Top { const NodeRecord* record; const u8* anchor; /* for the prover: */ const NodeBody* body = 0; const State* in = 0; };
inline const FinalSet* final_set(const std::vector<Top>& tops, int& m) { int calls = 0; m = 0;
  for (auto& t : tops) calls += t.record->T->layout.calls, m += t.record->T->vecs;
  if (tops.empty() || m > 8) return 0;
  for (auto& s : FINAL_SETS) if (calls <= s.J) return &s;
  return 0; }

struct FinalProof {
  enum { O_PORT = 64, O_SELECT = 68 };
  struct Prover { Walk walk; Commitment com; State* in = alloc<State>(10752); KV *X = alloc<KV>(5 * 10242), *A = alloc<KV>(32 * 32 * 31), *sigma = alloc<KV>(32 * 32 * 31); K* values = alloc<K>(10752); };
  // By site: the weights on the symbols 0-63 of In and of Out, on the other symbols and packs, and where traced on the traces of the symbols of In and Out
  Prover* P = 0; Table main, late, trace; KV *W = alloc<KV>(3 * 10242), *on_traces = alloc<KV>(2 * 10242); u8* traced = alloc<u8>(10242); V* Z = alloc<V>(2 * 9 * 2 * 576); double clock[9];
  KV BETA_LOW; u64 TRACED = 0;      // beta_(z mod 16), and the places where its trace is 1
  FinalProof(bool prover) { if (prover) P = new Prover; for (int z = 0; z < 64; z++) kset(&BETA_LOW, z, beta(z & 15)), TRACED |= u64(TRACE[1 << (z & 15)]) << z; }

  // Weights on 64 symbols, four more and four packs, and on the traces of the 64, to weights on 1,600 bits
  void on_bits(const KV& symbols, const K* small, const KV* traces, KV* U) const {
    KV t, u, e; to_kv(small, 4, &e);
    for (int l = 0; l < 17; l++) { V idx = byte_vector([&](int z) { return 4 * (l & 15) + z / 16; }); kperm(l < 16 ? &symbols : &e, ~0ULL, idx, &t); km(&t, &BETA_LOW, U + l); if (traces && l < 16) kperm(traces, TRACED, idx, &u), ka(U + l, &u); }
    for (int l = 17; l < 25; l++) kms(BETA + (~l & 1), small[4 + (l - 17) / 2], U + l);
  }
  static void add_table(Table& T, int c, int side, KV* o) { if (T.used[2 * (c >> 6) + side] >> (c & 63) & 1) ka(o, T.at(c, side)); }
  static void symbols(const State& s, KV* main, K* small, KV* traces) { V lo = VL(s.lane), hi = VL(s.lane + 8); k0(main); main->p[0] = permb2(lo, EVEN, hi); main->p[1] = permb2(lo, ODD, hi);
    for (int i = 0; i < 4; i++) small[i] = kfromb(s.lane[16] >> 16 * i), small[4 + i] = kload(s.lane + 17 + 2 * i);
    u64 m = 0; for (int i = 0; i < 64; i++) m |= u64(TRACE[((const u16*)s.lane)[i]]) << i; *traces = bits_kv(m); }
  static K constants(const KV& lane0, int round) { return round < 0 ? K0 : masked_sum(lane0, RCi(round)); }

  // Step 3. g: the gate weights of the m vectors. Gives the factor on the rest of vector 0 and the weights on the vectors
  K carried(Chain& ch, K& nu, int m, K (*g)[256], const K* selector, const KV (*v)[LANES], KV (*on_v)[LANES]) {
    int n = 1; while (n < m) n *= 2;
    static thread_local Stage S[8]; static thread_local KV a[8 * SLOTS], b[8 * SLOTS], x[8][3][25], o[3][25]; K lambda = K1, k1[8][4], k2[8][4]; KV prod[8], ez; Ks e, ea, eb;
    for (int j = 0; j < m; j++) { KV f[25], k[25], s, t; nu ^= g[j][G_ONE]; aos2kv(g[j] + G_FW, &s); on_bits(s, g[j] + G_FW + 64, 0, f);
      K w[64]; for (int i = 0; i < 64; i++) w[i] = mul(selector[j], g[j][G_SELECT + (i >> 3 & 3)]); aos2kv(w, &t); t = times(t, BETA16); aos2kv(g[j] + G_BK, &s); ka(&s, &t); on_bits(s, g[j] + G_BK + 64, 0, k);
      S[j].first(f, k); to_kv(g[j] + G_PRODUCT, 46, prod + j); for (int i = 0; i < 4; i++) k2[j][i] = constants(f[0], 3 * i + 2); }
    for (int stage = 0; stage < 2; stage++) {
      if (P) { memset((void*)a, 0, sizeof(KV) * n * SLOTS); memset((void*)b, 0, sizeof(KV) * n * SLOTS); K rest0 = nu;
        for (int j = 0; j < m; j++) { K delta[4]; KV kap[2]; for (int i = 0; i < 4; i++) delta[i] = kget(&v[j][25], i);
          for (int c = 0; c < 2; c++) { k0(kap + c); for (int i = 0; i < 4; i++) { KV t, u; kb(delta[i], &t); kmask(&t, RCi(3 * i + c), &u); ka(kap + c, &u); } }
          KV y[25], t[25]; memcpy((void*)y, v[j], sizeof y); ka(y, kap); apply_linear(y, x[j][T_SET]); memcpy((void*)x[j][Y_SET], v[j], sizeof y);
          if (!stage) { KV *u = x[j][T_SET], *w = x[j][Y_SET];
            for (int i = 0; i < 25; i++) kmuv(u[NEXT(i, 1)].p, u[NEXT(i, 2)].p, u[i].p, t[i].p);
            ka(t, kap + 1); apply_linear(t, u);
            for (int i = 0; i < 25; i++) if (i % 5 < 4) kmuv(w[NEXT(i, 1)].p, w[NEXT(i, 2)].p, w[i].p, x[j][N_SET][i].p); else { KV z = zero_kv(); kmuv(w[i - 1].p, w[i - 3].p, z.p, x[j][N_SET][i].p); } }
          KV *p = a + SLOTS * j, *r = b + SLOTS * j; S[j].vectors(x[j], p, r); KV pr = times(prod[j], v[j][1]); K rest = K0;
          if (stage) kmask(&v[j][0], (1ULL << 46) - 1, p + PRODUCTS), r[PRODUCTS] = pr;
          if (j) { S[j].wires(K1, 0, 0, ez, o); rest = kdot(o[0], x[j][0], stage ? 50 : 75) ^ dot(k2[j], delta, 4) ^ (stage ? dot(k1[j], delta, 4) : kdot(&pr, &v[j][0], 1)); }
          rest0 ^= kdot(p, r, SLOTS) ^ rest; kset(r + REST, 0, rest); }
        kset(b + REST, 0, rest0); for (int j = 0; j < n; j++) kset(a + SLOTS * j + REST, 0, K1); }
      sum_rounds(ch, nu, P ? a : 0, b, n * SLOTS, e, ez); end_round(ch, nu, P ? kget(a, 0) : K0, e, ez, ea, eb);
      for (int j = 0; j < m; j++) { K q = mul(eb[SLOTS * j + REST], kget(&ez, 0)); if (!j) lambda = mul(lambda, q);
        S[j].wires(q, &ea[SLOTS * j], &eb[SLOTS * j], ez, o); for (int i = 0; i < 4; i++) k2[j][i] = mul(k2[j][i], q);
        if (!stage) { S[j].next(o); prod[j] = times(prod[j], q); for (int i = 0; i < 4; i++) k1[j][i] = constants(S[j].w[0][0], 3 * i + 1); continue; }
        KV* w = on_v[j]; pull_linear(o[T_SET], w); k0(w + 25); for (int i = 0; i < 4; i++) kset(w + 25, i, constants(w[0], 3 * i) ^ mul(q, k1[j][i]) ^ k2[j][i]);
        for (int l = 0; l < 25; l++) ka(w + l, &o[Y_SET][l]);
        KV t = times(ez, ea[SLOTS * j + PRODUCTS]), u; kmask(&t, (1ULL << 46) - 1, &u); ka(w, &u); t = times(times(ez, eb[SLOTS * j + PRODUCTS]), prod[j]); ka(w + 1, &t); } }
    return lambda;
  }
  // Step 4, on the low bit of the site first
  void same_form(Chain& ch, K& nu, const FinalSet& S, K* r, KV* form) {
    int l = S.l();
    if (!P) { for (int i = 0; i < l; i++) r[i] = ch.sum_round(nu, K0, K0);
      Ks e = eq_table(r, l); for (int w = 0; w < 5; w++) k0(form + w);
      for (int c = 0; c < S.J; c += 16) { SE s[16]; KV t; for (int i = 0; i < 16; i++) sex(e[c + i], s + i);
        for (int w = 0; w < 3; w++) dots(W[3 * c + w].p, 48, s, 1, 16, t.p), ka(form + w, &t);
        for (int i = 0; i < 16; i++) if (traced[c + i]) for (int w = 0; w < 2; w++) kse(on_traces + 2 * (c + i) + w, s + i, &t), ka(form + 3 + w, &t); }
      return; }
    // X holds what the five kinds of weight multiply. Within a round, the odd site of a pair holds the sum of the two. At first all but the third vector lie in B
    KV *X = P->X, idle[5], t; auto fill = [](State o, KV* x) { K s[64] = {}; symbols(o, x, s, x + 3); kp(o.lane); symbols(o, x + 1, s + 8, x + 4); aos2kv(s, x + 2); };
    fill(P->in[S.J], idle);
    for (int i = 0, n = S.J; i < l; i++, n = (n + 1) / 2) { KV c0 = zero_kv(), c2 = zero_kv();
      if (n & 1) { memset((void*)(W + 3 * n), 0, 3 * sizeof(KV)); memcpy((void*)(X + 5 * n), idle, sizeof idle); traced[n] = 0; }
      for (int c = 0; c < n; c += 2) { KV *p = W + 3 * c, *q = X + 5 * c, *u = on_traces + 2 * c;
        if (!i) fill(P->in[c], q), fill(P->in[c + 1], q + 5);
        for (int k = 0; k < 3; k++) ka(p + 3 + k, p + k);
        for (int k = 0; k < 5; k++) ka(q + 5 + k, q + k);
        dotv(p, q, 3, &t); ka(&c0, &t); dotv(p + 3, q + 5, 3, &t); ka(&c2, &t);
        if (!(traced[c] | traced[c + 1])) continue;
        for (int k = 0; k < 4; k++) if (!traced[c + k / 2]) k0(u + k);
        ka(u + 2, u); ka(u + 3, u + 1); dotv(u, q + 3, 2, &t); ka(&c0, &t); dotv(u + 2, q + 8, 2, &t); ka(&c2, &t); }
      r[i] = ch.sum_round(nu, hs(&c0), hs(&c2)); SE z; sex(r[i], &z); BM parts[8]; for (int k = 0; k < 8; k++) parts[k] = bm(((u16*)(r + i))[k]);
      for (int c = 0; c < n; c += 2) { bool tr = traced[c] | traced[c + 1];
        for (int k = 0; k < 3; k++) kse(W + 3 * c + 3 + k, &z, &t), W[3 * c / 2 + k] = W[3 * c + k] ^ t;
        if (tr) for (int k = 0; k < 2; k++) kse(on_traces + 2 * c + 2 + k, &z, &t), on_traces[c + k] = on_traces[2 * c + k] ^ t;
        for (int k = 0; k < 5; k++) { const KV *x = X + 5 * c + k; KV* o = X + 5 * c / 2 + k;
          if (i || k == 2) { kse(x + 5, &z, &t); *o = *x ^ t; continue; }
          V a = x->p[0], b = x->p[1], lo = x[5].p[0], hi = x[5].p[1]; UN for (int j = 0; j < 8; j++) { bma(lo, hi, parts[j], a, b); o->p[2 * j] = a; o->p[2 * j + 1] = b; a = b = ZV; } }
        traced[c / 2] = tr; } }
    memcpy((void*)form, W, 3 * sizeof(KV)); memcpy((void*)(form + 3), on_traces, 2 * sizeof(KV));
  }
  // Step 6: x -> sum_j gamma_j x^(2^j), as the 16 conjugates of the entries of a vector
  static void conjugates(KV x, KV* o) { for (int j = 0; j < 16; j++) o[j] = x, x = times(x, x); }

  bool run(const std::vector<Top>& tops, Chain& ch) {
    int m; const FinalSet* set = final_set(tops, m); if (!set) return false;
    const FinalSet& S = *set; int l = S.l(), kp = S.kp(), nb = S.blocks(), tick = 0; ch.set = (set - FINAL_SETS) << 8 | m; double t0 = now();
    int runs = 32; while (runs < 32 * S.bands()) runs *= 2;      // the pairs (R, lane), padded
    auto lap = [&] { double t = now(); clock[tick++] = t - t0; t0 = t; };
    static thread_local KV v[8][LANES], on_v[8][LANES]; K selector[8] = {};
    // 1. commit
    if (P) { State idle = Walk::idle_input(); int c = 0, j = 0;
      for (auto& t : tops) { auto& T = *t.record->T; memcpy(P->in + c, t.in, sizeof(State) * T.layout.calls); c += T.layout.calls;
        for (int i = 0; i < T.vecs; i++, j++) to_kv((const K*)t.body->message[T.v_message()].data() + T.at_v(i), ROW, v[j]), selector[j] = kget(&v[j][25], 20); }
      std::fill(P->in + c, P->in + (S.J + 512) / 512 * 512, idle); P->walk.load(P->in, S.J);
      long n = 64 * P->walk.blocks; const V* q = P->walk.by_site + 75 * n; auto used = [&](int run, int e) { return run % 32 < 25 && 16 * (kp * (run / 32) + e) < S.J; };
      for (int i = 0; i < runs * kp; i++) if (used(i / kp, i % kp)) memset(P->sigma[i].p + 2, 0, 896); else k0(P->sigma + i), k0(P->A + i);
      for (int b = 0; b < nb; b++) for (int e = 0; e < kp; e++) { V in[2][64];
        for (int f = 0; f < 64; f++) { int row = 64 * b + f, lane = row % 25, eta = kp * (row / 25) + e; bool on = row < S.rows() && 16 * eta < S.J;
          for (int h = 0; h < 2; h++) { long i = 2 * eta + h; in[h][f] = on ? l2p(Walk::chi(q[lane * n + i], q[NEXT(lane, 1) * n + i], q[NEXT(lane, 2) * n + i])) : ZV;
            if (on) P->sigma[(32 * (row / 25) + lane) * kp + e].p[h] = in[h][f]; } }
        for (int h = 0; h < 2; h++) t64(in[h], 1, P->com.rows + 4096 * b + 128 * e + h, 2); }
      ch.state = P->com.commit(S); }
    ch.raw(ch.state.b, 32); Head root = ch.state;
    for (auto& t : tops) ch.known(t.anchor, 64), ch.known(t.record->T->id.b, 32), ch.known(t.record->name.b, 32);
    ch.send(selector, 16 * m); ch.grind(10, [](K) { return true; });
    long zs = 2 * (S.r + 1); ch.answer.read(1, Z, 64 * 2 * nb * zs); lap();
    // 2. sum the equations
    static thread_local u16 g[3][4096]; int ng = S.k + S.r, n2 = S.k + 7 * S.mu;
    for (int a = 0; a < 2; a++) { if (P) P->com.combine(Z + a * nb * zs, zs, S.r + 1, g[a]); ch.send(g[a], 2 * ng); }
    ch.ask(); std::vector<Variables> var(tops.size()); ch.answer.read(1, var.data(), sizeof(Variables) * var.size());
    K nu = K0, gates_[8][256], tr[8]; int j = 0, site = 0;
    memset(traced, 0, S.J);
    auto gather = [&](Table& T, int site, int from, int to, const K* cap) { for (int c = from; c < to; c++) { KV* w = W + 3 * (site + c); K o[64] = {}; KV u;
      if (cap) k0(w), k0(w + 1), k0(w + 2);
      for (int s = 0; s < 2; s++) { add_table(T, c, s, w + s); for (int i = 0; i < 4; i++) { o[8 * s + i] = T.extra[c][s][i]; if (cap) o[8 * s + 4 + i] = mul(T.capacity[c][s], cap[i]); } }
      aos2kv(o, &u); ka(w + 2, &u); } };
    for (size_t i = 0; i < tops.size(); i++) { auto& n = *tops[i].record; auto& T = *n.T; const K* o = var[i].other; std::vector<Link> links; T.links(n, links);
      main.start(&var[i], &T.layout, T.layout.calls); main.structure(Grid{0, -1}, links); T.weigh(n, main, false, gates_ + j, tr + i);
      main.elements(T.port, T.port_symbol, 8, 4, o + O_PORT); nu ^= dot(o + O_PORT, tops[i].anchor, 4);
      for (int c = 0; c < T.vecs; c++, j++) main.elements(T.message[T.v_message()], 8 * (T.at_v(c) + ROW - 1), 8, 1, o + O_SELECT + c), nu ^= mul(o[O_SELECT + c], selector[j]);
      nu ^= main.one; gather(main, site, 0, T.layout.calls, var[i].c + C_CAPACITY);
      static thread_local KV x[28]; static thread_local K a[64 * 28], w[64 * 56]; x_basis(n.theta, tr[i], 28, x); from_kv(x, 64 * 28, a);
      for (int s = 0; s < T.nz; s++) w[s] = s % T.mu == T.mu - 1 ? a[s / T.mu] : K0;
      trace.start(&var[i], &T.layout, T.layout.calls); trace.elements(T.message[T.rounds - 1], 0, 1, T.nz, w);
      for (int c = T.message[T.rounds - 1].call - 1; c < T.layout.calls; c++) for (int s = 0; s < 2; s++) traced[site + c] = 1, k0(on_traces + 2 * (site + c) + s), add_table(trace, c, s, on_traces + 2 * (site + c) + s);
      site += T.layout.calls; }
    memset((void*)(W + 3 * site), 0, sizeof(KV) * 3 * (S.J - site));
    lap();
    // 3. remove the carried terms. The claim is divided by the factor that the rest of the sum has picked up
    K lambda = carried(ch, nu, m, gates_, selector, v, on_v); if (is0(lambda)) return false;
    lambda = inv(lambda); nu = mul(nu, lambda); j = site = 0;
    for (size_t i = 0; i < tops.size(); i++) { auto& T = *tops[i].record->T; late.start(&var[i], &T.layout, T.layout.calls);
      for (int c = 0; c < T.vecs; c++, j++) { static thread_local K w[64 * LANES]; for (int k = 0; k < LANES; k++) on_v[j][k] = times(on_v[j][k], lambda); from_kv(on_v[j], ROW, w); late.elements(T.message[T.v_message()], 8 * T.at_v(c), 8, ROW, w); }
      auto& s = T.message[T.v_message()]; gather(late, site, s.call - 1, s.call + s.shape.calls(), 0); site += T.layout.calls; }
    lap();
    // 4. one form for all sites
    K r[16], s16[64]; KV form[5], Uf[25], Ub[25], o[3][25], ez; same_form(ch, nu, S, r, form); kv2aos(form + 2, s16);
    on_bits(form[0], s16, form + 3, Ub); on_bits(form[1], s16 + 8, form + 4, Uf); nu ^= constants(Uf[0], 11); lap();
    // 5. walk inward
    static thread_local Stage st; Ks e, ea, eb;
    for (int d = 3; d >= 0; d--) { nu ^= constants(Ub[0], 2 - d); st.first(Uf, Ub);
      for (int stage = 0; stage < 2; stage++) {
        if (P) P->walk.eq_rounds(ch, nu, r, st, d); else for (int i = 0; i < l; i++) r[i] = ch.eq_round(nu, r[i], K0, K0);
        sum_rounds(ch, nu, P ? P->walk.a : 0, P ? P->walk.b : 0, SLOTS, e, ez); end_round(ch, nu, P ? kget(P->walk.a, 0) : K0, e, ez, ea, eb);
        st.wires(mul(eb[REST], kget(&ez, 0)), ea.data(), eb.data(), ez, o);
        if (!stage) st.next(o), nu ^= constants(st.w[0][0], 4 + 2 * d); }
      pull_linear(o[T_SET], Uf); nu ^= constants(Uf[0], 3 + 2 * d); memcpy((void*)Ub, o[Y_SET], sizeof Ub); }
    for (int i = 0; i < 25; i++) ka(Uf + i, Ub + i);
    lap();
    // 6. from bits to symbols
    K psi[64] = {}, gamma[16]; Ks eta = eq_table(r + 4, l - 4);
    if (P) { P->walk.table_values(Uf, P->values); K col[640]; for (int u = 0; u < 16; u++) { for (int i = 0; i < S.J / 16; i++) col[i] = P->values[16 * i + u]; psi[u] = dot(col, eta.data(), S.J / 16); }
      for (int b = 1; b < 16; b *= 2) for (int u = 0; u < 16; u++) if (u & b) psi[u] ^= psi[u ^ b]; }
    ch.send(psi + 1, 16 * 15); psi[0] = nu; { K p[16]; p[0] = K1; for (int u = 1; u < 16; u++) p[u] = mul(p[u & (u - 1)], r[__builtin_ctz(u)]), psi[0] ^= mul(p[u], psi[u]); }
    for (int b = 1; b < 16; b *= 2) for (int u = 0; u < 16; u++) if (u & b) psi[u] ^= psi[u ^ b];
    ch.ask(); ch.answer.read(1, gamma, 256); KV cj[16], x; aos2kv(psi, &x); conjugates(x, cj); nu = K0; for (int i = 0; i < 16; i++) nu ^= mul(gamma[i], kdot(cj + i, &BETA_LOW, 1));
    // 7. fold the rows
    if (P) { K im[128]; for (int h = 0; h < 2; h++) { conjugates(BETA[h], cj); SE s[16]; for (int i = 0; i < 16; i++) sex(gamma[i], s + i); dots(cj->p, 16, s, 1, 16, x.p); kv2aos(&x, im + 64 * h); }
      LinearMap M; M.set(im);
      for (int i = 0; i < S.J / 16; i++) { SE s; sex(eta[i], &s); for (int k = 0; k < 25; k++) kse(Uf + k, &s, &x), M.apply(&x, P->A + (32 * (i / kp) + k) * kp + i % kp); } }
    sum_rounds(ch, nu, P ? P->A : 0, P ? P->sigma : 0, runs, e, ez, S.lg_mu(), kp);
    int H = S.H(), per = 64 / S.mu; Ks Y(H); if (P) for (int i = 0; i < H; i++) Y[i] = kget(P->sigma + i / per, i % per * S.mu);
    ch.send(Y.data(), 16 * H); K zeta = ch.grind(S.b_zeta, [](K z) { return !in_k64(z); }); if (!ch.ok) return false;
    lap();
    // 8. open
    { K s[8], xj[8], im[128], back[128]; s_chain(zeta, 3, s); for (int i = 0; i < 8; i++) { xj[i] = i ? mul(xj[i & (i - 1)], s[__builtin_ctz(i)]) : K1; for (int u = 0; u < 16; u++) im[16 * i + u] = mul(xj[i], beta(u)); }
      if (!invert_map(im, back)) return false;
      LinearMap M; M.set(back); for (int b = 0; b < nb; b++) { K u[64] = {}; for (int f = 0; f < 64 && 64 * b + f < S.rows(); f++) u[f] = e[32 * ((64 * b + f) / 25) + (64 * b + f) % 25]; aos2kv(u, &x); M.apply(&x, cj + b); } }
    if (P) { static thread_local V* z = alloc<V>(9 * 1024); for (int b = 0; b < nb; b++) { memset(z + 1024 * b, 0, 65536); for (int i = 0; i < 8; i++) memcpy(z + 1024 * b + 2 * S.mu * i, cj[b].p + 2 * i, 128); }
      P->com.combine(z, 1024, 7 * S.mu + 1, g[2]); }
    ch.send(g[2], 2 * n2); ch.grind(21, [](K) { return true; }); u16 draw[32]; ch.answer.read(1, draw, 64); lap();
    auto point = [&](int i) { int h = S.height(i); return ((S.t + i) << h) - POINTS + (draw[i] & ((1 << h) - 1)); };
    if (P) { for (int i = 0; i < S.t; i++) P->com.open(point(i), *ch.out); lap(); return ch.ok; }
    TreeLabel top[32]; static thread_local BM X[1024]; static thread_local u16 Xb[4096]; bool ok = true;
    for (int i = 0; i < S.t; i++) { int p = point(i); u8 c[1152], sib[32]; V col[18], z[18]; ch.raw(c, 2 * S.rows()); top[i] = column_label(S, p, c); column_pairs(S, c, col);
      for (int node = POINTS + p; node >= 2 * S.t; node >>= 1) { ch.raw(sib, LABEL); top[i] = node & 1 ? inner_label(node >> 1, sib, top[i].data()) : inner_label(node >> 1, top[i].data(), sib); }
      x_basis_b(p, std::max(ng, n2), Xb); for (int k = 0; k <= S.r; k++) X[k] = bm(Xb[k]);
      for (int a = 0; a < 3; a++) { u16 y = 0; for (int k = 0; k < (a < 2 ? ng : n2); k++) y ^= b16(g[a][k], Xb[k]);
        for (int b = 0; b < nb; b++) if (a < 2) value_at(Z + (a * nb + b) * zs, S.r + 1, X, z + 2 * b); else { V lo = ZV, hi = ZV; for (int k = 0; k < 8; k++) bma(cj[b].p[2 * k], cj[b].p[2 * k + 1], bm(Xb[S.mu * k]), lo, hi); z[2 * b] = lo; z[2 * b + 1] = hi; }
        ok &= y == column_dot(z, col, nb); } }
    ok &= ch.ok && ch.in == ch.end && Commitment::cap(S, top) == root;
    // <A-hat, Y>: A is a sum of sixteen products of a factor in eta and a factor in (lane, z)
    { K lanes[32] = {}, s = K0; std::vector<KV> bands(S.bands()); Ks rows(S.bands(), K0);
      for (int i = 0; i < runs; i++) { lanes[i & 31] ^= e[i]; if (i / 32 < S.bands()) rows[i / 32] ^= e[i]; }
      for (int R = 0; R < S.bands(); R++) { K t[64] = {}; for (int i = 0; i < kp && 16 * (kp * R + i) < S.J; i++) t[i] = eta[kp * R + i]; aos2kv(t, &bands[R]); }
      SE le[25]; for (int k = 0; k < 25; k++) sex(lanes[k], le + k);
      std::vector<KV> y(per); for (int h = 0; h < per; h++) { K t[64] = {}; for (int i = 0; i < kp; i++) t[i] = Y[per * i + h]; aos2kv(t, &y[h]); }
      for (int c = 0; c < 16; c++) { KV a = zero_kv(), b; for (int R = 0; R < S.bands(); R++) a = a ^ times(bands[R], rows[R]), bands[R] = times(bands[R], bands[R]);
        dots(Uf->p, 16, le, 1, 25, b.p); b = times(b, ez); if (c < 15) for (int k = 0; k < 25; k++) Uf[k] = times(Uf[k], Uf[k]);
        K u = K0; for (int h = 0; h < per; h++) u ^= mul(kdot(&a, &y[h], 1), masked_sum(b, (~0ULL >> (64 - S.mu)) << S.mu * h)); s ^= mul(gamma[c], u); }
      ok &= eq(s, nu); }
    { int n = H + 7; KV xz[2]; K xs[128]; x_basis(zeta, K1, (n + 63) / 64, xz); from_kv(xz, n, xs); K s = dot(xs, Y.data(), H), eps[64]; kv2aos(&ez, eps);
      for (int p = 0; p < S.mu; p++) { K t[128]; for (int i = 0; i < n; i++) t[i] = kfromb(g[2][p + S.mu * i]); s ^= mul(eps[p], dot(t, xs, n)); }
      ok &= is0(s); }
    lap(); return ok;
  }
  bool prove(const std::vector<Top>& tops, Bytes& out, decltype(Chain::lie) lie = {}) { Chain ch; out.clear(); ch.out = &out; ch.lie = lie; return run(tops, ch); }
  bool verify(const std::vector<Top>& tops, const u8* p, size_t n) { Chain ch; ch.in = p; ch.end = p + n; return run(tops, ch); }
};
