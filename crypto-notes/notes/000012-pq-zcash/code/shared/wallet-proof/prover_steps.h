// prover_steps.h: the eq rounds of step 2, and steps 3 to 5.
#pragma once

namespace wallet {
inline bool Prover::eq_rounds(int l) {
  int ni = f.layer_bits(), cb = f.block_bits;
  alignas(64) F grid[Layers::GRID], by_point[Layers::GRID] = {F(1)};
  PairTable* extra = l == 3 ? &glue.products : l == 2 ? &glue.words : nullptr;
  layers.begin(l, U, &weight[POSITIONS]);
  eq.clear();
  eq_table(eq, &r[6], ni - 6);
  layers.sum_grid(grid, eq);
  done("grid");
  for (int b = 0, left = Layers::GRID, made = 1; b < ni; b += 2) {
    int bits = std::min(2, ni - b), n = bits == 2 ? 9 : 3;
    F h[9] = {};
    if (b < 6) {
      eq_table(eq, &r[b + 2], 4 - b);
      for (int i = 0; i < 16 >> b; i++) add_scaled(h, eq[i], grid + 9 * Layers::ternary(i, 4), 9);
    }
    if (b == 6) layers.fold_low(r.data(), by_point);
    eq_table(eq, r.data() + b + bits, ni - b - bits);
    if (b >= 6) layers.folded.values(h, bits, eq);
    if (extra) extra->values(h, bits, eq);
    if (lane_values) lane_values(h, eq);
    for (int y = 0; y < n; y += 3) h[y + 1] += h[y] + h[y + 2];  // from values at 0, 1, infinity to coefficients
    for (int x = 0; x < 3 && bits == 2; x++) h[3 + x] += h[x] + h[6 + x];
    // (N1): in layer 0 the values eq(r_cb .. r_(cb + 5), .) stay independent, and (N2) can be met.
    Transcript::Test test;
    if (l == 0 && b + 2 > cb && b < cb + 6)
      test = [&](const Answer& a) {
        std::vector<F> s(r.begin(), r.begin() + b), v(64);
        s.push_back(a.challenge(0)), s.push_back(a.challenge(1));
        int j = std::min(b + 2 - cb, 6);
        eq_table(v.data(), &s[cb], j);
        bool pass = rank({v.begin(), v.begin() + (1 << j)}) == 1 << j;
        for (int i = 2; i < 8 && pass && j == 6; i++) pass = spans(a.challenge(i), v.data(), 64);
        return pass;
      };
    if (!send(h + 1, n - 1, 2 * bits, true, test)) return false;
    F x = challenge(0), y = challenge(1), xp[3] = {F(1), x, square(x)}, yp[3] = {F(1), y, square(y)};
    for (int i = 1; i < n; i++) absorb(xp[i % 3] * yp[i / 3] + (i % 3 ? r[b] : F(1)) * (i / 3 ? r[b + 1] : F(1)), sent(i - 1, n - 1));
    r[b] = x;
    if (bits == 2) r[b + 1] = y;
    if (b >= 6) layers.folded.fold(bits, x, y);
    if (extra) extra->fold(bits, x, y);
    if (lane_fold) lane_fold(x, y);
    if (b < 6) {
      F wx[3] = {x + F(1), x, x + xp[2]}, wy[3] = {y + F(1), y, y + yp[2]}, w[9];
      for (int i = 0; i < 9; i++) w[i] = wx[i % 3] * wy[i / 3];
      left /= 9;
      for (int g = 0; g < left; g++) grid[g] = dot(grid + 9 * g, w, 9);
      for (int j = 9; j--;)
        for (int i = 0; i < made; i++) by_point[j * made + i] = by_point[i] * w[j];
      made *= 9;
    }
  }
  if (l == 2)
    for (int j = 0; j < f.words; j++) add_scaled(&weight[POSITIONS + 64 * (WIRES + j)], glue.words.p[j], constants().theta.data(), 64);
  done("eq rounds");
  return true;
}

// Step 3: from bits to symbols.
inline bool Prover::ring_switch() {
  int ni = f.instance_bits, cb = f.block_bits, blocks = 1 << cb, words = 2 * f.block_cells() + 2, symbols = 8 * f.block_cells(), width = 16 * blocks;
  auto radix = f.symbol_radix();
  int total = radix[0] * radix[1] * radix[2] * radix[3];
  auto bit_of = [](int m, int c) { return 64 * (2 * (m / 8) + c / 8) + 8 * (m % 8) + c % 8; };
  // by_block[u][64 w + b]: bit b of word w of the blocks with low bits u, folded over the other bits
  Buffer<F> by_block(size_t(blocks) * 64 * words), folded(total);
  F on_block[Radix::MAX] = {F(1)}, secret[Radix::MAX], open[Radix::MAX], before[4][5];
  eq_table(on_block, r.data(), cb);
  if (!folded_words) eq_table(eq, &r[cb], ni - cb);
  for (int u = 0; u < blocks; u++) {
    other.clear();
    for (int c = 0; c < 1 << (ni - cb); c++) other[(c << cb) + u] = eq[c];
    if (folded_words) memcpy(by_block, folded_words, sizeof(F) * 64 * words);
    else layers.fold_words(by_block + u * 64 * words, other);
  }
  open_table.clear(), secret_table.clear();
  for (int m = 0; m < symbols + 4; m++)
    for (int c = 0; c < 16; c++) {
      if (m < symbols) open_table[16 * m + c] = weight[POSITIONS + bit_of(m, c)];
      for (int u = 0; u < blocks; u++) secret_table[16 * m + c] += on_block[u] * by_block[u * 64 * words + bit_of(m, c)];
    }
  for (int i = 0, n = total; i < 4; i++) {
    n /= radix[i];
    Transcript::Test spans_with_eq = [&](const Answer& a) { return spans(a.challenge(0), eq, 64); };  // (N2)
    if (!radix_round(radix[i], 16 * n, true, before[i], open, i == 3 ? spans_with_eq : nullptr, i == 3 ? 32 : 0)) return false;
  }
  auto tensor_of = [&](F* out, F (*part)[5]) {
    out[0] = F(1);
    for (int i = 0, made = 1; i < 4; made *= radix[i++])
      for (int k = made; k--;)
        for (int d = radix[i]; d--;) out[radix[i] * k + d] = out[k] * part[i][d];
  };
  tensor_of(folded, before);
  // (N4): the public weight at the first place and at digit 0 of the digits still to fold stays nonzero.
  F first_place[16], s[16], sigma[16];
  for (int j = 0; j < 16; j++) first_place[j] = j ? square(first_place[j - 1]) : eq[0];
  auto draw_sigma = [&](const Answer& a) { for (int j = 0; j < 16; j++) sigma[j] = a.challenge(j % 4) * a.challenge(4 + j / 4); };
  memcpy(s, secret_table, sizeof s);
  if (!send(s, 16, 2, false, [&](const Answer& a) {
        draw_sigma(a);
        F t = folded[0] * on_block[0] * eq[0], sum;
        for (int j = 0; j < 16; j++, t = square(t)) sum += sigma[j] * t;
        return !sum.zero();
      }))
    return false;
  draw_sigma(transcript.answer);
  for (int c = 0; c < 16; c++) s[c] = sent(c, 16);
  claim += dot(open_table, s, 16);
  for (int j = 0; j < 16; j++, square_all(s, 16)) claim += sigma[j] * dot(s, CANTOR, 16);
  // Tables over (symbol m, block u, conjugate j).
  open_table.clear(), secret_table.clear();
  for (int m = 0; m < total; m++)
    for (int u = 0; u < blocks; u++) {
      F t = folded[m] * on_block[u], *p = open_table + m * width + 16 * u, *q = secret_table + m * width + 16 * u;
      for (int j = 0; j < 16; j++, t = square(t)) p[j] = sigma[j] * t;
      if (m >= symbols + 4) continue;
      for (int c = 0; c < 16; c++) s[c] = by_block[u * 64 * words + bit_of(m, c)];
      for (int j = 0; j < 16; j++, square_all(s, 16)) q[j] = dot(s, CANTOR, 16);
    }
  F after[4][5], on_row[Radix::MAX] = {F(1)};
  auto fold_round = [&](int m, size_t n, F* on_secret, const F* previous) {
    F entry[Radix::MAX], with[64];
    for (int d = 0; d < m; d++) entry[d] = dot(open_table + d * n, first_place, 16);
    for (int i = 0; i < 64 && previous; i++) with[i] = previous[i / 16] * CANTOR[i % 16];
    return radix_round(m, n, true, on_secret, open, [&](const Answer& a) {
      Radix::of(m).at(a.challenge(0), secret, open);
      return !dot(open, entry, m).zero() && (!previous || spans(a.challenge(0), with, 64));  // (N4), (N3)
    });
  };
  for (int i = 0, n = total; i < 4; i++)
    if (!fold_round(radix[i], size_t(n /= radix[i]) * width, after[i], i == 3 ? after[2] : nullptr)) return false;
  if (cb && !fold_round(blocks, 16, on_row, nullptr)) return false;
  tensor_of(folded, after);
  for (int u = 0; u < blocks; u++)
    for (int m = 0; m < symbols + 4; m++) row_weight[u * SYMBOLS + m] = folded[m] * on_row[u];
  // alpha at place ZN + c is sum_j open_j eq(c)^(2^j), and psi combines the rows.
  ByteMap(LinearMap::of([&](int i) {
    F t = F::bit(i), sum;
    for (int j = 0; j < 16; j++, t = square(t)) sum += open_table[j] * t;
    return sum;
  })).apply(alpha + f.mask_places(), eq, places);
  std::vector<ByteMap> by_cell(f.data_cells() + 1);
  for (int u = 0; u <= f.data_cells(); u++) {
    F image[128];
    const F* y = u < f.data_cells() ? &row_weight[u / f.block_cells() * SYMBOLS + 8 * (u % f.block_cells())] : &row_weight[symbols];
    for (int j = 0; j < (u < f.data_cells() ? 8 : 4); j++) add_scaled(image + 8 * j, y[j], CANTOR, 8), add_scaled(image + 64 + 8 * j, y[j], CANTOR + 8, 8);
    by_cell[u] = ByteMap(image, 16);
  }
  for (int n = 0; n < f.dimension(); n += 8) {
    Split sum{zero(), zero()};
    for (int u = 0; u <= f.data_cells(); u++) by_cell[u].add(sum, wallet::load(commitment.row(2 * u) + n), 0), by_cell[u].add(sum, wallet::load(commitment.row(2 * u + 1) + n), 8);
    store_split(chi + n, ByteMap::finish(sum));
  }
  return true;
}

inline F Prover::claim_error() { return claim + dot(alpha, chi, f.dimension()) + dot(lambda, pad, f.dimension()); }

// Step 4: one short vector.
inline bool Prover::shorten() {
  int k = f.dimension(), length = f.folded_length();
  F e[3] = {dot(lambda, chi, k), dot(alpha, pad, k) + dot(lambda, mask, k), dot(alpha, mask, k)}, open[4];
  if (patch) e[1] += claim_error() * inv(*patch);
  if (!send(e, 3, 3, false)) return false;
  beta = challenge(0);
  add_scaled(chi, beta, pad, k), add_scaled(chi, square(beta), mask, k);
  int width = (length + 3) / 4 * 4;  // tables over (n mod 16, n div 16)
  open_table.clear(), secret_table.clear();
  for (int n = 0; n < k; n++) open_table[n % 16 * width + n / 16] = lambda[n] + beta * alpha[n], secret_table[n % 16 * width + n / 16] = chi[n];
  return radix_round(4, 4 * width, false, coarse, open) && radix_round(4, width, false, fine, open) && send(secret_table, length, f.seeds - 1 + length, false);
}

// Step 5: the opening.
inline bool Prover::open() {
  int k = f.dimension(), t = f.queries, rows = f.tested_rows(), nb = f.stratum_bits(), bits = f.sent_bits(), size = 1 << bits;
  // g2 by its values on the first 2^bits points
  F zeta = challenge(0), power[8] = {F(1)}, *y = eq, *part = space;
  for (int j = 1; j < 8; j++) power[j] = power[j - 1] * zeta;
  LinearMap decompose;
  if (!LinearMap::of([&](int i) { return CANTOR[i % 16] * power[i / 16]; }).invert(decompose)) abort();  // zeta is outside K
  std::fill(y, y + size, F());
  memcpy(y, chi, sizeof(F) * k);
  transform(y, bits);
  auto dual = [](const F* u, const F& a, const F& b) { return (u[0] + u[1] + u[2] + u[3]) + (u[0] + u[2]) * a + (u[0] + u[1] + u[0] * a) * b; };
  for (int x = 0; x < size; x += 4) {
    F c = dual(coarse, point(x >> 2), point(x >> 3));
    for (int i = x; i < x + 4; i++) y[i] *= c * dual(fine, point(i), point(i >> 1));
  }
  for (int x = 0; x < size; x++) other[x] = point(x >> 4);
  for (int j = 8; j--;) {
    F* sum = part + size;
    ByteMap(LinearMap::of([&](int i) { return point((j < 4 ? decompose.image[i].lo : decompose.image[i].hi) >> 16 * (j % 4)); })).apply(part, y, size);
    if (j < 7) multiply(sum, sum, other, size);
    for (int x = 0; x < size; x++) sum[x] = j < 7 ? sum[x] + part[x] : part[x];
  }
  inverse_transform(part + size, bits);
  MARK_PUBLIC(part + size, 16 * size);  // about to be sent
  std::vector<u16> packed(size);
  for (int n = 0; n < f.packed_length(); n++) packed[n] = symbol_of(part[size + n]);
  if (!transcript.send(packed.data(), 2 * f.packed_length(), f.point_grind)) return false;
  memcpy(packed.data(), transcript.out - Format::NONCE_BYTES - 2 * f.packed_length(), 2 * f.packed_length());
  done("g2");
  // The merged test, as tables over (n mod 1024, term): a term for each part of what was sent, and for each point and part of the rows.
  F gamma = challenge(0), factor = F(1);
  int width = closing_terms(), sent_parts = f.sent_parts();
  points.resize(t);
  std::vector<u64> columns(size_t(t) * commitment.width);
  Buffer<u64> z(multipliers.columns);
  open_table.clear(), secret_table.clear();
  static const TableMap embed(constants().word);
  MARK_PUBLIC(response.p, 8 * response.n);  // sent
  for (int n = 0; n < 1024 * sent_parts; n++)
    secret_table[n % 1024 * width + n / 1024] = (n < f.response_length() ? embed(F(response[n])) : F()) + (n < f.packed_length() ? times_x(point(packed[n])) : F());
  std::fill(part, part + size, F());
  for (int s = 0; s < t; s++) points[s] = u32(s) << nb | (transcript.answer.lane[f.point_lane(s)] >> f.point_shift(s) & ((1u << nb) - 1));
  commitment.columns(columns.data(), points.data(), t);
  MARK_PUBLIC(columns.data(), 8 * columns.size());  // opened below
  for (int s = 0; s < t; s++) {
    u32 x = points[s];
    u64* column = &columns[size_t(s) * commitment.width];
    F basis[16], image[64];
    auto term = [&](int i) { return i % 1024 * width + sent_parts + s * f.row_parts() + i / 1024; };
    factor *= gamma;
    for (int j = 0; j < bits; j++) basis[j] = point(x >> j);
    tensor_table(y, factor, nullptr, basis, bits);
    for (int n = 0; n < size; n++) part[n] += y[n];
    multipliers.at(z, x);
    for (int i = 0; i < 64; i++) image[i] = factor * constants().theta[i];
    ByteMap(image, 8).apply_words(y, z, multipliers.columns - 8);
    for (int i = 0; i < multipliers.columns - 8; i++) open_table[term(i)] = y[i];
    for (int i = 0; i < rows; i++) {
      int o = i < rows - 16 ? i : i + 4;
      secret_table[term(i)] = point(cell_symbol(F(column[o / 8 * 2], column[o / 8 * 2 + 1]), o % 8));
    }
  }
  for (int n = 0; n < 1024 * sent_parts; n++) open_table[n % 1024 * width + n / 1024] = part[n];
  done("columns");
  for (int n = 256; n; n /= 4) {
    F secret[4], open[4];
    if (!radix_round(4, size_t(n) * width, false, secret, open)) return false;
  }
  for (int s = 0; s < t; s++) transcript.out = commitment.open(transcript.out, points[s], &columns[size_t(s) * commitment.width]);
  return true;
}
}  // namespace wallet
