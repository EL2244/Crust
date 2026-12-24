// The steps that the lane shares with layers 3, 2 and 1, and its return at layer 0
#pragma once

namespace link_proof {
inline bool Prover::shared_steps(const u8* keys) {
  first.clear();
  for (int i = 0; i < 16; i++) first.push_back(transcript.log[i / 8].challenge(i % 8));
  F mu1 = challenge(1), blind[lane::BLINDS];
  mu2 = link.tie ? challenge(2) : F(), kappa = F(1);
  std::vector<F> on_pack = ::eq_table(first.data(), 9, mu2);
  for (int i = 0; i < lane::KEYS * L.packs(); i++) {
    F pack;
    memcpy((void*)&pack, keys + 16 * i, 16);
    claim += on_pack[256 * (i / L.packs()) + i % L.packs()] * pack;
  }
  int idle[4];
  for (int at = pads_used, n = 0; auto& s : plan) {
    for (int i = 0; i < s.lane.words; i++, at++) if (s.lane.values) blind[n++] = pad[f.pad_place(at)];
    if (s.wallet == Shared::FACTOR) idle[s.layer] = at++;
  }
  lane.start(first.data(), mu1, radix_constant(), blind);
  lane::Verifier<F> follow(L, first, mu1, radix_constant());
  alignas(64) F grid[Layers::GRID], by_point[Layers::GRID];
  F scale;  // the factors epsilon of this layer so far
  int left = 0, made = 0;
  for (const Shared& s : plan) {
    F m[11], xi, at0, at1;
    int b = s.index, n = POSITIONS / 2 >> s.index, l = s.layer;
    PairTable* extra = l == 3 ? &glue.products : l == 2 ? &glue.words : nullptr;
    lane.message(m), done("lane");
    if (s.wallet == Shared::EQ || s.wallet == Shared::RADIX) {
      xi = lane.coordinate();
      F q = inv(xi * (xi + 1));
      at0 = q * xi, at1 = q * (xi + 1);
    }
    if (s.wallet == Shared::EQ) {
      if (b == 0) {
        layers.begin(l, U, &weight[POSITIONS]);
        eq.clear(), wallet::eq_table(eq, &r[6], HASH_BITS - 6);
        layers.sum_grid(grid, eq);
        scale = by_point[0] = F(1), left = Layers::GRID, made = 1;
      }
      F g[3];
      if (b < 6) {
        wallet::eq_table(eq, &r[b + 1], 5 - b);
        for (int i = 0; i < 32 >> b; i++) add_scaled(g, eq[i], grid + 3 * Layers::ternary(i, 5), 3);
      }
      if (b == 6) layers.fold_low(r.data(), by_point);
      wallet::eq_table(eq, r.data() + b + 1, HASH_BITS - b - 1);
      if (b >= 6) layers.folded.values(g, 1, eq);
      if (extra) extra->values(g, 1, eq);
      g[1] += g[0] + g[2];
      F e0 = scale * (r[b] + 1) * at0, e1 = e0 + scale * r[b] * at1;  // epsilon(Y) = e0 + e1 Y
      m[0] += g[1] * e0 + g[0] * e1, m[1] += g[2] * e0 + g[1] * e1, m[2] += g[2] * e1;
    }
    if (s.wallet == Shared::RADIX) {
      F t[6];  // U at 0 and at 1, times the three coefficients of A B + C
      for (int i = 0; i < n; i++) {
        F q0 = A[i] * B[i] + C[i], q2 = (A[i] + A[n + i]) * (B[i] + B[n + i]), q1 = A[n + i] * B[n + i] + C[n + i] + q0 + q2;
        t[0] += U[i] * q0, t[1] += U[i] * q1, t[2] += U[i] * q2, t[3] += U[n + i] * q0, t[4] += U[n + i] * q1, t[5] += U[n + i] * q2;
      }
      for (int k = 0; k < 3; k++) m[k] += at0 * (t[k] + (k < 2 ? t[k + 1] : F())) + at1 * t[3 + k];
    }
    if (s.wallet == Shared::FACTOR) m[s.lane.words] = A[0];
    for (int i = 0; i < s.lane.words && !s.lane.values; i++) m[i] += pad[f.pad_place(pads_used + i)];
    done("layers");
    if (!send(m, s.words(), s.degree(), false)) return false;
    done("grinding");
    for (int i = 0; i < s.words(); i++) m[i] = sent(i, s.words());
    F y = challenge(0);
    if (s.lane.values) {
      std::vector<F> terms, pads;
      follow.values({m, m + s.lane.words}, y, terms, pads);
      claim += sum(terms);
      for (F w : pads) absorb(w, F());
    } else {
      F power = y, c = follow.coordinate();
      for (int i = 0; i < s.lane.words; i++, power *= y) absorb(power + c, m[i]);
      follow.bind(y);
    }
    lane.bind(y), done("lane");
    if (s.wallet == Shared::EQ) {
      scale *= (r[b] + 1) * (y + 1) * at0 + r[b] * y * at1, r[b] = y;
      if (b >= 6) layers.folded.fold(1, y, F());
      if (extra) extra->fold(1, y, F());
      if (b < 6) {
        F w[3] = {y + 1, y, square(y) + y};
        left /= 3;
        for (int g = 0; g < left; g++) grid[g] = dot(grid + 3 * g, w, 3);
        for (int j = 3; j--;)
          for (int i = 0; i < made; i++) by_point[j * made + i] = by_point[i] * w[j];
        made *= 3;
      }
      if (b == HASH_BITS - 1) {
        for (int j = 0; j < f.words && l == 2; j++) add_scaled(&weight[POSITIONS + 64 * (WIRES + j)], glue.words.p[j], constants().theta.data(), 64);
        fold_digit(U, U, &scale, 1, POSITIONS), fold_digit(&weight[POSITIONS], &weight[POSITIONS], &scale, 1, 128 * f.call_cells());
        kappa *= scale;
        fold_blocks(l, idle[l]);
      }
    }
    if (s.wallet == Shared::RADIX) {
      F secret[2] = {y + 1, y}, open[2] = {secret[0] * at0, y * at1};
      fold_digit(U, U, open, 2, n), fold_digit(A, A, secret, 2, n), fold_digit(B, B, secret, 2, n), fold_digit(C, C, secret, 2, n);
      for (int i = 1 << s.index; i--;) E[2 * i + 1] = E[i] * y, E[2 * i] = E[i] + E[2 * i + 1];
    }
    if (s.wallet == Shared::FACTOR) factor(l, m[s.lane.words], 1);
    done("layers");
  }
  claim += lane.constant();
  return true;
}

inline bool Prover::rejoin() {
  // the lane's weights and those of the constraints on t1, divided by eq(r, I)
  std::vector<F> undo(256), low(128), on_pack = ::eq_table(first.data(), 8, F(1));
  inverse_eq(undo.data());
  F top = r[7] + 1, q = inv(r[7] * top);
  fold_digit(low.data(), undo.data(), &top, 1, 128);
  on_lane.on_half[0] = (lane.key_point() + 1) * q * r[7], on_lane.on_half[1] = lane.key_point() * q * top;
  on_key.on_half[0] = mu2 * (first[8] + 1) * q * r[7], on_key.on_half[1] = mu2 * first[8] * q * top;
  lane.weights(low.data(), on_lane.weight.data(), on_lane.width, [&](int d, int i, const F8& w) {
    int bit = L.string_bit(d >> 4 & 7, d & 15, 8 * (i & 1), i / 2);  // of the first of eight entries, which lie 128 bits apart
    for (int h = 0; h < 2; h++) {
      int I = L.spec.hash_blocks[d >> 7][bit / 512 + h];
      F8 z = w * F8::all(undo[I]);
      for (int n = 0; n < 4; n++) on_message.weight[64 * I + bit % 512 / 8 + 16 * n].set(bit % 8, z.get(4 * h + n));
    }
  });
  F8 packs[32];
  for (int i = 0; i < 256; i++) packs[i / 8].set(i % 8, on_pack[i]);
  for (int d = 0; d < 128; d++)
    for (int p = 0; p < L.t1.planes; p++) {
      int at = L.string_bit(d >> 4, d & 15, 0, p);
      F8 c = F8::all(d >> 4 < L.spec.rows ? F::bit(at % 128) * low[d] : F());
      for (int h = 0; h < 2; h++) on_key.weight[d * on_key.width + 2 * p + h] = c * packs[at / 1024 + h];
    }
  on_lane.rows = on_key.rows = on_message.rows = 256;
  done("weights");
  lane_values = [&](F* h, const F* e) { on_lane.values(h, e), on_key.values(h, e), on_message.values(h, e), done("bit terms"); };
  lane_fold = [&](const F& x, const F& y) { on_lane.fold(x, y), on_key.fold(x, y), on_message.fold(x, y), done("bit terms"); };
  if (!eq_rounds(0)) return false;
  fold_blocks(0, pads_used + 54);
  for (size_t n = POSITIONS / 4, made = 1; n; n /= 4, made *= 4) {
    alignas(64) F h[10], secret[4], open[4];
    triple_product(h, U, A, B, C, n, space);
    if (!radix_message(h, 4, 9, true, secret, open)) return false;
    fold_digit(U, U, open, 4, n), fold_digit(A, A, secret, 4, n), fold_digit(B, B, secret, 4, n), fold_digit(C, C, secret, 4, n);
    for (size_t i = made; i--;)
      for (int d = 4; d--;) E[4 * i + d] = E[i] * secret[d];
  }
  F a = A[0];
  if (!send(&a, 1, 4, false)) return false;
  factor(0, sent(0), 0);
  // the digit that tells lane blocks from the two parts of hash blocks
  int n = 64 * ROW_WORDS, hash = 128 * f.call_cells();
  for (int i = 0; i < 512; i++) weight[POSITIONS + lane::HASH_MESSAGE + i] += on_message.weight[i / 8].get(i % 8);
  layers.fold_words(folded.data(), eq);
  open_table.clear(), secret_table.clear();
  for (int i = 0; i < 64 * words; i++) open_table[i] = on_lane.weight[i / 8].get(i % 8), secret_table[i] = on_lane.value[i / 8].get(i % 8);
  for (int i = 0; i < 8 * on_key.width; i++) open_table[L.t1.pos + i] += on_key.weight[i / 8].get(i % 8);
  std::copy_n(&weight[POSITIONS], hash, open_table + n), std::copy_n(folded.data(), hash, secret_table + n);
  F secret[KINDS], open[KINDS];
  if (!radix_round(KINDS, n, true, secret, open, [&](const Answer& a) { return Radix::of(KINDS).at(a.challenge(0), secret, open), !(secret[0] * secret[1] * secret[2]).zero(); })) return false;
  std::copy_n(open_table.p, n, &weight[POSITIONS]), std::copy_n(secret_table.p, n, folded.data());
  std::vector<F> by_block(eq.p, eq + LANE_BLOCKS);
  eq.clear();
  for (int k = 0; k < KINDS; k++) add_scaled(eq + link.first_row(k), secret[k], by_block.data(), link.first_row(k + 1) - link.first_row(k));
  std::fill(folded.begin() + n, folded.end(), F());
  for (int h = 0; h < 2; h++)  // the ring rows
    for (int c = 0; c < places; c++) {
      u64 x = commitment.row(2 * f.data_cells() + h)[f.mask_places() + c];
      for (int i = 0; i < 32; i++) { u64 k = -(x >> i & 1); folded[n + 64 * h + i] += F(eq[c].lo & k, eq[c].hi & k); }
    }
  folded_words = folded.data();
  std::fill(on_message.weight.begin(), on_message.weight.end(), F8::zero());
  done("layer 0");
  return true;
}
}  // namespace link_proof
