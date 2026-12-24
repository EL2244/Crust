// The compiled validator: the same own values and fingerprints as weights.h, computed with
// closed forms for the geometric sums and a fixed list of additions for the wiring.
#pragma once
#include "weights.h"

// An element of K in four 64-bit lanes (the fourth is unused), summed without reduction.
typedef __m256i K4;
AI K4 load4(const void *p) { return _mm256_loadu_si256((K4 *)p); }
AI K8 load8(const K4 *p) {
    const Z *z = (const Z *)p;
    Z a = P2(z[0], IX(0, 4, 8, 12, 1, 5, 9, 13), z[1]);
    Z b = P2(z[2], IX(0, 4, 8, 12, 1, 5, 9, 13), z[3]);
    Z third = IX(2, 6, 10, 14, 2, 6, 10, 14);
    return {{_mm512_shuffle_i64x2(a, b, 0x44), _mm512_shuffle_i64x2(a, b, 0xee),
             _mm512_mask_blend_epi64(0xf0, P2(z[0], third, z[1]), P2(z[2], third, z[3]))}};
}
AI K reduce4(K4 v) { // signed lanes below 2^62 in size
    K r;
    for (int c = 0; c < 3; c++) {
        u64 x = (u64)v[c] + (q << 14);
        x = (x >> 48) * 3663 + (x & ((1ULL << 48) - 1));
        r.a[c] = x >= q ? x - q : x;
    }
    return r;
}
// sum_b 2^b L[b]
AI K binary_sum(const K *L, int n) {
    K4 a = _mm256_setzero_si256();
    for (int b = n - 1; b >= 0; b--) {
        a = a + a + load4(L + b);
        if (b % 12 == 0)
            a = _mm256_madd52lo_epu64(a & _mm256_set1_epi64x((1ULL << 48) - 1), _mm256_srli_epi64(a, 48),
                                      _mm256_set1_epi64x(3663));
    }
    return reduce4(a);
}
AI K plain_sum(const K *L, int n) { // n even
    K4 a = _mm256_setzero_si256(), b = a;
    for (int i = 0; i < n; i += 2) a += load4(L + i), b += load4(L + i + 1);
    return reduce4(a + b);
}

// A list of steps out[to] += in[from] or -= in[from]. The first step on a target assigns.
struct Additions {
    struct Step {
        int to, from;
    };
    vector<Step> steps[4]; // set, set negated, add, subtract
    vector<char> touched;
    void add(int to, int from, bool negate = false) {
        if ((int)touched.size() <= to) touched.resize(to + 1);
        steps[2 * touched[to] + negate].push_back({to, from});
        touched[to] = 1;
    }
    void run(K4 *out, const K *in) const {
        for (auto &s : steps[0]) out[s.to] = load4(in + s.from);
        for (auto &s : steps[1]) out[s.to] = -load4(in + s.from);
        for (auto &s : steps[2]) out[s.to] += load4(in + s.from);
        for (auto &s : steps[3]) out[s.to] -= load4(in + s.from);
    }
    void spread() { // keeps steps on the same target apart
        mt19937 g(1);
        shuffle(steps[2].begin(), steps[2].end(), g);
        shuffle(steps[3].begin(), steps[3].end(), g);
    }
    size_t size() const { return steps[0].size() + steps[1].size() + steps[2].size() + steps[3].size(); }
};

class Validator {
  public:
    static constexpr int L_AT = 1344; // L follows the powers of r in one array
    K r_and_L[L_AT + M + 40];
    K *const r = r_and_L, *const L = r_and_L + L_AT;

    void compile() {
        for (size_t e = 0; e < program.wiring.size(); e++) compile_equation(e);
        // Every cell of a gets the weight tau^(64+i) below; take it back from quotient outputs.
        auto &quotients = program.quotient_rows;
        for (size_t n = 0; n < quotients.size(); n++) {
            wiring.add(n, E_WIRING + quotients[n], true);
            quotient_L.add(n, quotients[n]);
        }
        compile_sites();
        for (int p = 0; p < 5; p++)
            for (int a = 0; a < 16; a++) {
                auto it = program.own_index.find({GROUP, p < 4 ? MA + p : WIRES, a, NOT_GEO});
                group[p][a] = it == program.own_index.end() ? -1 : it->second;
            }
        entry_length = pos(program.own.size());
        if (kHashed) compile_hash();
        assert(scaled.size() < 790 && E_WIRING + program.wiring.size() + 32 < SCALED_AT);
    }
    size_t additions() const { return wiring.size(); }

    // Powers and Lagrange values at the challenges of rounds 1 and 2.
    void prepare(const Record &c) {
        vpow(c.r, M + 1, r);
        vpow(c.xi, 129, xi);
        nu324 = square_n(pow81(c.nu), 2);
        LJ jobs[3] = {{c.r, r[M], M, L}, {c.nu, kHashed ? nu324 * nu324 : nu324, NQ, LQ}, {r[81], r[M], 16, L16}};
        vlag(jobs, 3);
        K d[INVERSES] = {c.xi,
                         r[M],
                         c.r - c.kappa,
                         r[324] - K(1),
                         r[324] - K(om[648]),
                         r[81] - K(1),
                         r[81] - K(om[162]),
                         c.xi - c.r,
                         c.xi - r[3],
                         c.xi * c.r - K(1),
                         c.xi - K(1),
                         nu324 + K(1)};
        K prefix[INVERSES], s(1);
        for (int i = 0; i < INVERSES; i++) prefix[i] = s, s *= d[i];
        // The closed forms have poles at a few challenges that are not degenerate.
        use_plain = s.z() || kControl == FREE_IDLE_ROWS || kControl == ONE_CLAIM;
        s = kinv(s);
        for (int i = INVERSES - 1; i >= 0; i--) inverse[i] = s * prefix[i], s *= d[i];

        // L_u^(324)(nu_0) for the rows of cp, up to a common factor, in limbs of 16 bits.
        for (int i = 0; i <= CP_ROWS; i++) {
            int u = i < P        ? copy_row(0, 16 + i) / 4
                    : i < P + 16 ? copy_row(0, i - P) / 4
                    : i < P + 97 ? 4 * (i - P - 16)
                                 : copy_row(0, i - 81) / 4;
            for (int e = 0; e < 3; e++) {
                i64 v = i < CP_ROWS ? LQ[u * (NQ / 324)].a[e] : 0;
                if (v >= (1LL << 47) - (1LL << 31) - (1 << 15)) v -= q;
                for (int k = 0; k < 3; k++) {
                    i16 limb = v;
                    cp_weight[i / 2][3 * e + k][i & 1] = limb;
                    v = (v - limb) >> 16;
                }
            }
        }
    }

    // FP(I, cp) under the prepared challenges. Cells of cp are at most 128 in size.
    K fingerprint(const Record &parent, const KV &I, const Copy &cp) {
        if (use_plain) return plain_fingerprint(parent, I, cp);
        const int pairs = (CP_ROWS + 1) / 2;
        const i16 *w = cp.c[0];
        A8 total;
        for (int g = 0; g < 4; g++) {
            Z lo[9], hi[9];
            for (int k = 0; k < 9; k++) lo[k] = hi[k] = ZI;
            for (int i = 0; i < pairs; i++) {
                bool last_alone = (CP_ROWS & 1) && i == pairs - 1;
                Z x = _mm512_loadu_si512(w + 2 * i * D + 32 * g);
                Z y = last_alone ? ZI : _mm512_loadu_si512(w + (2 * i + 1) * D + 32 * g);
                Z l = _mm512_unpacklo_epi16(x, y), h = _mm512_unpackhi_epi16(x, y);
#pragma GCC unroll 9
                for (int k = 0; k < 9; k++) {
                    DPB(lo[k], l, *(int *)cp_weight[i][k]);
                    DPB(hi[k], h, *(int *)cp_weight[i][k]);
                }
            }
            for (int b = 0; b < 4; b++) {
                K8 v;
                Z pick = _mm512_setr_epi32(4 * b, 4 * b + 1, 4 * b + 2, 4 * b + 3, 16 + 4 * b, 17 + 4 * b, 18 + 4 * b,
                                           19 + 4 * b, 0, 0, 0, 0, 0, 0, 0, 0);
                for (int e = 0; e < 3; e++) {
                    Z sum = ZI;
                    for (int k = 0; k < 3; k++) {
                        Z limb = _mm512_permutex2var_epi32(lo[3 * e + k], pick, hi[3 * e + k]);
                        limb = _mm512_cvtepi32_epi64(_mm512_castsi512_si256(limb));
                        sum = AD(sum, _mm512_slli_epi64(limb, 16 * k));
                    }
                    v.a[e] = nr1(sum);
                }
                kmac(total, v, ld8(xi + 32 * g + 8 * b));
            }
        }
        K scale = kHashed ? inverse[INV_NU324] + inverse[INV_NU324] : K(1);
        return vdot(I.data(), L, (entry_length + 7) & ~7) + parent.theta * scale * hsum(total);
    }

    // The list I under the prepared challenges.
    void entry(const Record &c, KV &I) {
        if (use_plain) {
            I = plain_entry(c);
            return;
        }
        I.resize(M);
        vpow(c.tau, E_WIRING + program.wiring.size(), tau);
        tau_slot = square_n(tau[1024], 2);
        sigma[0] = K(1);
        for (int i = 1; i < 20; i++) sigma[i] = sigma[i - 1] * c.sigma;
        ones = (xi[128] - K(1)) * inverse[INV_XI_1];
        K kappa648 = square_n(pow81(c.kappa), 3);
        kappa = (K(1) + (c.kappa * r[M] - kappa648 * kappa648 * c.r) * inverse[INV_KAPPA]).s(M_INV);
        for (K &x : rows) x = K();
        memset((void *)grouped, 0, sizeof(K) * program.own.size());

        wiring_weights();
        slot_claims();
        if (kHashed) {
            K k = K(1) - (c.kappa * r[648] - kappa648 * c.r) * inverse[INV_KAPPA];
            k *= tau[E_GATES] * (K(1) - kappa648) * (K(1) - r[648]);
            rows[ON_ODD_GATES] = k.s(mu(M_INV, q / 2 + 1));
            hash_claims(c);
            for (size_t h = 0; h < hashing.tests.size(); h++) I[2 * (SLOTS * D + h)] = lane[hashing.tests[h].a];
        }
        write_own_values(c, I);
    }

  private:
    static constexpr int CP_ROWS = 100 + P, SCALED_AT = 3200, MAX_SITES = 1408;
    enum {
        INV_XI,
        INV_RM,
        INV_KAPPA,
        INV_324,
        INV_81 = INV_324 + 2,
        INV_XI_R = INV_81 + 2,
        INV_XI_R3,
        INV_XI_TIMES_R,
        INV_XI_1,
        INV_NU324,
        INVERSES
    };
    const u64 M_INV = inv(M);

    // ---- Compiled once

    struct Scaled { // tau^exponent times size times t^power
        int exponent, power;
        i64 size;
    };
    vector<Scaled> scaled;
    Additions wiring, quotient_L, site_factor, to_bucket;
    Additions word_steps, carry_steps, triple_steps, offset_steps;
    int c_rows = 0, I_cells = 0, entry_length = 0;
    // Sites with the same destination and shape are summed in a bucket.
    vector<int> bucket_shape, bucket_target;
    int kernel_bucket[SITE_KINDS][SLOTS], group[5][16];
    alignas(64) i64 carry_scale[32 * CARRY_LANES];
    static constexpr int NO_FACTOR = 4; // after the four fixed shapes

    // Targets: the outputs of quotients, then c, I and the sites, at multiples of m.
    void compile_equation(int e) {
        auto &form = program.wiring[e];
        auto &quotients = program.quotient_rows;
        for (size_t n = e < 2 * M; n < form.size(); n++) { // the first term is the cell itself
            auto [var, factor] = form[n];
            assert(var.kind != WIRE_B);
            int to = var.kind * M + var.index;
            if (var.kind == WIRE_A) to = find(quotients.begin(), quotients.end(), var.index) - quotients.begin();
            if (var.kind == WIRE_C) c_rows = max(c_rows, var.index + 1);
            if (var.kind == INPUT) I_cells = max(I_cells, var.index + 1);
            int power = 0;
            while (!factor.a[power]) power++;
            i64 size = ce(factor.a[power]);
            assert(factor == T_POW[power].s(fq(size)) && abs(size) <= M);
            if (!power && abs(size) == 1) {
                wiring.add(to, E_WIRING + e, size < 0);
                continue;
            }
            size_t i = 0;
            while (i < scaled.size() &&
                   !(scaled[i].exponent == E_WIRING + e && scaled[i].power == power && scaled[i].size == abs(size)))
                i++;
            if (i == scaled.size()) scaled.push_back({E_WIRING + e, power, abs(size)});
            wiring.add(to, SCALED_AT + i, size < 0);
        }
    }

    void compile_sites() {
        map<array<int, 2>, int> buckets;
        for (size_t i = 0; i < program.sites.size(); i++) {
            auto &s = program.sites[i];
            int target = -1 - i, shape = NO_FACTOR, factor = 0; // r^0 for kernel sites
            if (s.on_coefficients()) {
                bool geo = s.kind == GEOMETRIC;
                target = program.own_index.at({GROUP, s.page, s.lane, geo ? s.shape : NOT_GEO});
                shape = geo ? (GEO[s.shape].over_K() ? ONE_ELEMENT : ONE_COEFFICIENT) : s.shape;
                factor = M - 1 - s.at;
            } else if (s.kind == ROW) {
                target = program.own_index.at({ROWS, ON_MB, 0, 0});
                factor = L_AT + s.at;
            }
            auto [it, fresh] = buckets.insert({{target, shape}, buckets.size()});
            if (fresh) bucket_shape.push_back(shape), bucket_target.push_back(target);
            if (s.kind > ROW) kernel_bucket[s.kind][s.at] = it->second;
            to_bucket.add(it->second, i);
            site_factor.add(i, factor);
        }
        to_bucket.spread();
        assert(buckets.size() < 250 && program.sites.size() + 8 < MAX_SITES);
    }

    void compile_hash() {
        for (size_t e = 0; e < hashing.equations.size(); e++) {
            auto &eq = hashing.equations[e];
            for (auto [n, sign] : eq.lanes) word_steps.add(n, e, sign < 0);
            for (int j = 0; j < eq.carries; j++) {
                carry_steps.add(eq.first_carry + j, e);
                carry_scale[eq.first_carry + j] = 1LL << (32 + j);
            }
        }
        for (size_t h = 0; h < hashing.tests.size(); h++) {
            auto &t = hashing.tests[h];
            if (t.b == NO_LANE) continue;
            triple_steps.add(t.a, SLOTS * D + h, true);
            triple_steps.add(t.b, SLOTS * D + h, true);
            triple_steps.add(t.out, SLOTS * D + h);
        }
        for (int n = 0; n < 512; n++) offset_steps.add(n, hashing.offset[n]);
        entry_length = max<int>(entry_length, 2 * (SLOTS * D + hashing.tests.size()));
    }

    // ---- Per node

    bool use_plain;
    K LQ[664], L16[24], xi[170], tau[4000], sigma[21], inverse[INVERSES];
    K nu324, tau_slot, ones, kappa, over_K; // over_K = (1 + t / r + t^2 / r^2) / m
    K rows[ROW_LISTS], grouped[700], bucket[256], site[MAX_SITES], lane[520];
    K fold_t, fold_yv, hash_constant;
    i16 cp_weight[(CP_ROWS + 2) / 2][9][2];
    alignas(64) K4 sums[4 * M + MAX_SITES], factors[MAX_SITES], bucket_sums[256];
    alignas(64) K4 word_sums[512], triple_sums[512], carry_sums[352], offset_words[512];

    K r_inverse(int n) const { return r[M - n] * inverse[INV_RM]; }
    const K &at(int k) const { return r[M - 1 - k]; } // the factor for coefficient k
    K &on(int page, int a) { return grouped[group[page_index(page)][a]]; }

    void wiring_weights() {
        u64 *out = tau[SCALED_AT].a;
        for (auto &s : scaled) {
            const u64 *x = tau[s.exponent].a;
            u64 shifted[5] = {2 * x[1], 2 * x[2], x[0], x[1], x[2]};
            for (int e = 0; e < 3; e++) *out++ = s.size * shifted[2 + e - s.power];
        }
        wiring.run(sums, tau);
        quotient_L.run(factors, L);
        A8 a, c, I;
        for (size_t i = 0; i < program.quotient_rows.size(); i += 8) kmac(a, nr8(load8(sums + i)), load8(factors + i));
        for (int i = 0; i < c_rows; i += 8) kmac(c, nr8(load8(sums + 2 * M + i)), ld8(L + i));
        for (int i = 0; i < I_cells; i += 8) kmac(I, nr8(load8(sums + 3 * M + i)), ld8(L + i));
        K all = vdot(tau + E_WIRING, L, M);
        rows[ON_A] = hsum(a) + all, rows[ON_B_WIRE] = all * tau[M];
        rows[ON_C] = hsum(c), rows[ON_I] = hsum(I);

        site_factor.run(factors, r_and_L);
        for (size_t i = 0; i < program.sites.size(); i += 8)
            st8(site + i, mul8(nr8(load8(sums + 4 * M + i)), load8(factors + i)));
        to_bucket.run(bucket_sums, site);

        K x = r_inverse(1), lane_sum, slack_sum, factor[NO_FACTOR + 1];
        over_K = (K(1) + T_POW[1] * x + T_POW[2] * x * x).s(M_INV);
        for (int i = 7; i >= 0; i--) lane_sum = lane_sum.s(64) + r[M - 3 * i];
        for (int i = 26; i >= 0; i--) slack_sum = slack_sum + slack_sum + r[M - 3 * i];
        factor[ONE_COEFFICIENT] = K(M_INV), factor[ONE_ELEMENT] = over_K;
        factor[FIELD_LANE] = lane_sum * over_K * inverse[INV_RM];
        factor[SLACK_BITS] = slack_sum * over_K * inverse[INV_RM];
        factor[NO_FACTOR] = K(1);
        int n = bucket_shape.size();
        K by_bucket[256];
        for (int i = 0; i < n; i++) by_bucket[i] = factor[bucket_shape[i]];
        for (int i = 0; i < n; i += 8) st8(bucket + i, mul8(nr8(load8(bucket_sums + i)), ld8(by_bucket + i)));
        for (int i = 0; i < n; i++)
            if (bucket_target[i] >= 0) grouped[bucket_target[i]] += bucket[i];
    }

    void slot_claims() {
        // Geometric sums of (xi / r)^l over 128 and 64 terms, of (xi / r^3)^l over K, and of
        // (xi r)^l for the reversed half of g, all divided by m.
        K modulus = xi[128] + K(1), x128 = r_inverse(128), ratio128 = xi[128] * x128;
        K step = (r[1] * inverse[INV_XI_R]).s(M_INV);
        K geo128 = (ratio128 - K(1)) * step, geo64 = (xi[64] * r_inverse(64) - K(1)) * step;
        K geo_K = (xi[128] * r_inverse(384) - K(1)) * r[3] * inverse[INV_XI_R3] * over_K;
        K reversed = (((xi[64] * r[64] - K(1)) * inverse[INV_XI_TIMES_R] - K(1)) * x128).s(M_INV);
        K quotient = modulus * geo128;
        K &B = rows[ON_B];
        K one, one_ones; // weights on I_one, alone and times the all-ones element
        auto bits = [&](int row, int n) { return binary_sum(L + row, n); };

        K rows8, rows4;
        for (int i = 0; i < KA; i++) {
            if (i == 4) rows4 = rows8;
            rows8 += sigma[i] * at(D * i);
        }
        fold_t = tau[E_T] * geo128 * rows8;
        fold_yv = K() - (tau[E_Y] * geo_K + tau[E_V] * geo128 * r_inverse(384));
        on(WIRES, 12) -= modulus * fold_t + tau[E_V] * quotient * (K(1) + ratio128) * at(QUOT_V);
        for (int n = 0; n < 2; n++) on(M3, (P + n) / 2) -= tau[E_TABLE + n] * geo_K * at(y_at(P + n));
        if (kHashed) {
            rows[ON_T_LOW] = (r[648] - K(1)) * r_inverse(648) * tau[E_T] * geo128 * rows4;
            rows[ON_T_HIGH] = rows[ON_T_LOW] * sigma[4];
        }

        for (int p = 0; p < 4; p++)
            B += tau[E_P + p] *
                 (bits(row_p(p, 0), 48) + sigma[1] * bits(row_p(p, 1), 48) + sigma[2] * bits(row_p(p, 2), 48));
        K prefix = plain_sum(L, 144), weights, placed, canonical, canonical_ones;
        for (int n = 0; n < 3; n++) {
            prefix += plain_sum(L + 144 * (n + 1), 144);
            for (int i = 0; i < 2; i++) {
                K w = tau[E_B2 + 2 * n + i], o = bits(ROW_O + 16 * n + 8 * i, 8);
                rows[ON_T0_B + i] += w * prefix;
                B -= w * (o + bits(ROW_Q + (2 * n + i) * 10, 10).s(251));
                weights += w, placed += w * at(QUOT_O + (2 * n + i) * D);
                canonical += sigma[2 * n + i] * (o + bits(ROW_OC + 16 * n + 8 * i, 8));
                canonical_ones += sigma[2 * n + i];
            }
        }
        one_ones = weights.s(251 * 512);
        on(WIRES, 13) += tau[E_Y] * modulus * geo_K * at(QUOT_Y) - quotient * placed;

        weights = placed = K();
        for (int n = 0; n < 4; n++) {
            K w = tau[E_B3 + n];
            one_ones += w.s((kHashed && n < 3 ? 251 : 250) * 128);
            if (kHashed && kClaims61And63 && n < 3) { // claim 63 has the same rows as 17-19
                K w63 = tau[E_CANON_E] * sigma[n];
                B += w63 * bits(ROW_EC + 8 * n, 8);
                one_ones += w63.s(251 * 128 - 250);
                w += w63;
            }
            rows[ON_T0_B] += w * plain_sum(L + ROW_O + 16 * n, 16);
            weights += w * bits(ROW_QE + 8 * n, 8), placed += w * at(n * D);
        }
        B -= weights.s(251);
        on(WIRES, 14) -= quotient * placed;

        if (kClaims61And63) {
            constexpr int top = 1 << TOP_BITS;
            K top_ones;
            for (int n = 0; n < 12; n++) {
                K sum = plain_sum(L + 48 * n + 48 - top, top) + bits(ROW_TOP + n * TOP_BITS, TOP_BITS);
                canonical += sigma[8 + n] * sum, top_ones += sigma[8 + n];
            }
            B += tau[E_CANON] * canonical;
            one_ones -= tau[E_CANON] * (canonical_ones.s(250) + top_ones.s(top - 1));
        }

        K g_pair = (reversed - geo64) * (at(g_at(0)) + xi[64] * at(g_at(1)));
        K g0 = at(g_at(0)).s(M_INV), g1 = at(g_at(1)).s(M_INV);
        weights = K();
        for (int h = 0; h < GATED / 2; h++) {
            K w = tau[E_G + h];
            B += w * bits(ROW_G + h * G_BITS, G_BITS);
            weights += w;
            on(MA, h) += w * g_pair + tau[E_SLACK + 2 * h] * g0 + tau[E_SLACK + 2 * h + 1] * g1;
        }
        one_ones -= weights.s(1 << (G_BITS - 1));
        rows[ON_B_SLACK] = vdot(tau + E_SLACK, L + ROW_S, GATED);
        for (int j = 0; j < GATED; j++) one -= tau[E_SLACK + j].s(norm_bound(j % 6));

        K v[2] = {geo128 * at(v_at(0)), geo128 * at(v_at(1))}, vz = v[0] + v[1].s(64);
        for (int s = 0; s < SLOTS; s++)
            for (int n = 0; n < 5; n++) {
                K w = tau[E_VRANGE + 5 * s + n];
                int j = 8 * s + (n ? n + 1 : 0);
                B += w * bits(row_v(s, n), v_bits(n));
                one_ones -= w.s(1ULL << (v_bits(n) - 1));
                on(M3, j / 2) -= w * (n ? v[j % 2] : vz);
            }

        K bases;
        for (int n = 0; n <= BASE_U; n++) bases += xi[n] * L[pos(n)];
        if (kClaim62) one += tau[E_ONE];
        rows[ON_I] += tau[E_X] * bases + (one + one_ones * ones) * L[pos(CELL_ONE)] - tau[E_SYMBOL] * L[pos(CELL_S)];
        K passed;
        for (int n = 0; n < 4; n++) passed += xi[17 + n] * at(X_AT + 3 * PASSED_ON[n]);
        passed *= tau[E_X] * over_K;
        on(MA, X_LANE) += passed;
        on(MA, X_LANE + 1) += passed * xi[4];
    }

    void hash_claims(const Record &c) {
        K calls[2], message[CALLS], digest[CALLS], digests, digest_ones;
        for (int u = 0; u < CALLS; u++) calls[u & 1] += sigma[u];
        for (int l = 0; l < DIGEST; l++) digest_ones += xi[l];
        for (int u = 0; u < CALLS; u += 2) {
            K slot = u >= 6 ? tau_slot : K(1);
            message[u] = tau[E_B3 + u % 6 / 2] * slot, message[u + 1] = message[u] * xi[64];
            digests += digest[u + 1] = tau[E_DIGEST + u % 6 / 2] * slot;
        }
        // Sums over the calls of L at bit i: all calls, even calls, digests and messages. Two of
        // them are written twice, so that a rotation is a shift of the pointer.
        K all[65], even[65], odd[65], words[33];
        for (int i = 0; i < 32; i += 8) {
            A8 e, o, d, m;
            for (int u = 0; u < CALLS; u++) {
                K8 l = ld8(L + 32 * u + i);
                kmac(u & 1 ? o : e, l, bc8(sigma[u]));
                kmac(m, l, bc8(message[u]));
                if (u & 1) kmac(d, l, bc8(digest[u]));
            }
            K8 t = fin8(e);
            st8(even + i, t), st8(even + 32 + i, t), st8(all + i, add8(t, fin8(o)));
            t = fin8(d);
            st8(odd + i, t), st8(odd + 32 + i, t), st8(words + i, fin8(m));
        }
        K word[33]; // the weight of a whole word at each offset
        word[0] = binary_sum(all, 32);
        vscale(all + 32, all, K(0xffffffffULL), 32);
        for (int o = 31; o > 0; o--) word[o] = word[(o + 1) % 32] + word[(o + 1) % 32] - all[32 + o];

        K eq[290];
        vscale(eq, tau + 1, tau_slot * tau_slot, 248);
        word_steps.run(word_sums, eq);
        carry_steps.run(carry_sums, eq);
        triple_steps.run(triple_sums, LQ);
        offset_steps.run(offset_words, word);
        K8 triple = bc8(kappa * tau[E_BITS] * c.sigma);
        for (int n = 0; n < 512; n += 8) {
            A8 s;
            kmac(s, nr8(load8(word_sums + n)), load8(offset_words + n));
            kmac(s, nr8(load8(triple_sums + n)), triple);
            st8(lane + n, fin8(s));
        }
        for (int j = 0; j < CARRY_LANES; j++) {
            A8 s;
            for (int i = 0; i < 32; i += 8) {
                A8 t;
                fmac(t, ld8(all + i), _mm512_load_si512(carry_scale + 32 * j + i));
                kmac(s, load8(carry_sums + 32 * j + i), fin8(t));
            }
            lane[j] += hsum(s);
        }
        K bytes;
        for (int i = 0; i < 4; i++) bytes += xi[i] * binary_sum(words + 8 * i, 8);
        for (int n = 0; n < 16; n++) lane[MESSAGE_LANE + n] -= bytes * xi[4 * n];
        for (int e = 0; e < 8; e++) {
            int o = hashing.offset[hashing.output_lane + e];
            K w = K() - eq[e] * c.sigma * binary_sum(even + o, 32);
            for (int n = 4 * e; n < 4 * e + 4 && n < DIGEST; n++) w += xi[n] * binary_sum(odd + o + n % 4 * 8, 8);
            lane[hashing.output_lane + e] += w;
        }
        K constant[2];
        for (size_t e = 0; e < hashing.equations.size(); e++)
            for (int i = 0; i < 2; i++)
                if (u32 k = hashing.equations[e].constant[i]) constant[i] += eq[e].s(k);
        hash_constant = constant[0] * calls[0] + constant[1] * calls[1];
        hash_constant += (digests * digest_ones).s(128);
    }

    void write_own_values(const Record &c, KV &I) {
        K base[] = {c.xi,
                    xi[128],
                    inverse[INV_XI],
                    square_n(inverse[INV_XI], 7),
                    c.sigma,
                    sigma[8],
                    sigma[3],
                    xi[BASES],
                    c.r,
                    r[M],
                    c.nu,
                    nu324,
                    r[16],
                    c.a,
                    c.am,
                    square_n(c.am, 7),
                    c.u};
        K vanishing = (r[M] - K(1)).s(M_INV);
        for (size_t i = 0; i < program.own.size(); i++) {
            auto [kind, k1, k2, k3] = program.own[i];
            K &v = I[pos(i)];
            switch (kind) {
            case HASH_WEIGHT: v = lane[hashing.tests[k1].b]; break;
            case GROUP: v = grouped[i]; break;
            case BASE: v = base[k1]; break;
            case ONE: v = K(1); break;
            case SYMBOL: v = c.s; break;
            case R_INVERSE: v = r_inverse(k1); break;
            case TAU:
                v = k1 == EXPONENT_SLOT ? tau_slot : tau[k1];
                if (k2) v = v.s(M_INV);
                break;
            case LAGRANGE16: v = L16[k1]; break;
            case ROWS: v = k1 == ON_MB ? grouped[i] : rows[k1]; break;
            case COSET_POWER: v = k1 ? r[k2].s(om[(M - 2 * k2 % M) % M]) : r[k2]; break;
            case KAPPA_KERNEL: v = kappa * tau[k1]; break;
            case KERNEL:
                v = bucket[kernel_bucket[k1][k2]];
                if (k1 == BILINEAR)
                    v = (v * (r[648] + K(1))).s(q / 2 + 1);
                else if (k1 == QUADRATIC && kHashed)
                    v = (v * (r[648] + K(1))).s(M_INV);
                else if (k1 == COSET81)
                    v = (v * vanishing * inverse[INV_81 + k2]).s(om[k2 * 162]);
                else
                    v = (v * vanishing * inverse[INV_324 + k2]).s(om[k2 * 648]);
                break;
            case HASH_CONSTANT: v = hash_constant; break;
            case FINGERPRINT: v = c.fp[k1]; break;
            case THETA: v = c.theta; break;
            case PAYLOAD: {
                A8 s;
                for (int l = 0; l < D; l += 8)
                    fmac(s, ld8(xi + l), _mm512_cvtepu8_epi64(_mm_loadl_epi64((__m128i *)(c.x[k1] + l))));
                v = (hsum(s) - ones.s(128)) * tau[E_PAYLOAD];
                break;
            }
            case FOLD: v = k1 ? fold_yv * at(y_at(k1 - 1)) : fold_t; break;
            }
        }
    }
};

static Validator validator;
