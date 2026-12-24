// The weights of the claims as lists over rows and coefficients. The prover multiplies them
// into Phi, and plain_entry evaluates them at r, as the definition of the own values.
#pragma once
#include "program.h"

constexpr int page_index(int page) { return page == WIRES ? 4 : page - MA; }

// tau^e ker_{m,1}(kappa, kappa^m)(r), without the power of tau.
static K kappa_kernel(const Record &c, const K &rm) {
    K km = kpw(c.kappa, M);
    return (K(1) + (c.kappa * rm - km * c.r) * kinv(c.r - c.kappa)).s(inv(M));
}

struct Weights {
    KV tau, xi;            // powers
    K tau_slot;            // tau^4096
    KV coefficient[5][16]; // by page and lane, for fixed weights
    KV row[ROW_LISTS];
    KV site;            // the weight that the wiring gives to each site
    KV fold_t, fold_yv; // claims 1 to 3, before the factor c'_j
    // Hashed variant only.
    KV Lkappa, LQ, call; // L_i(kappa), L_u(nu_0), sigma^u
    KV word, triple;     // by lane: weight in the word equations and in the XOR triples
    KV carry_rows[CARRY_LANES], message_rows, output_rows[8];
    K hash_constant;

    K *on(int page, int lane, int k) {
        auto &v = coefficient[page_index(page)][lane];
        if (v.empty()) v.resize(M);
        return &v[k];
    }
    K kernel_site(SiteKind kind, int slot) const { return site[program.kernel_site(kind, slot)]; }

    explicit Weights(const Record &c) {
        for (auto &r : row) r.resize(M);
        tau = powers(c.tau, E_WIRING + program.wiring.size());
        if (kControl == ONE_CLAIM && dropped_claim && dropped_claim < tau.size()) tau[dropped_claim] = K();
        tau_slot = kpw(c.tau, EXPONENT_SLOT);
        xi = powers(c.xi, 257);
        slot_claims(c);
        wiring();
        if (kHashed) hash_claims(c);
    }

    void slot_claims(const Record &c) {
        KV sigma = powers(c.sigma, 24), xi_K = geo_weights(K_XI, &c.xi);
        K modulus = xi[128] + K(1), ones; // X^128 + 1 and the all-ones element, at xi
        for (int l = 0; l < D; l++) ones += xi[l];
        K &one = row[ON_I][pos(CELL_ONE)];
        auto bits = [&](int first, int n, K w) {
            for (int b = 0; b < n; b++, w += w) row[ON_B][first + b] += w;
        };
        auto at_xi = [&](int page, int lane, int k, int n, K w) { vaxpy(on(page, lane, k), xi.data(), w, n); };
        auto at_xi_K = [&](int page, int lane, int k, K w) { vaxpy(on(page, lane, k), xi_K.data(), w, 3 * D); };
        auto B3_rows = [&](int n, K w) { // B_3 bits - 251 quotient - multiple of X^128 + 1
            for (int i = 0; i < 16; i++) row[ON_T0_B][ROW_O + 16 * n + i] += w;
            bits(ROW_QE + 8 * n, 8, MINUS * w.s(251));
            at_xi(WIRES, 14, n * D, D, MINUS * w * modulus);
        };

        fold_t.resize(1024), fold_yv.resize(512);
        for (int r = 0; r < KA; r++) {
            K w = tau[E_T] * sigma[r];
            vscale(&fold_t[r * D], xi.data(), w, D);
            at_xi(WIRES, 12, QUOT_T + r * D, D, MINUS * w * modulus);
        }
        vscale(&fold_yv[0], xi_K.data(), MINUS * tau[E_Y], 384);
        vscale(&fold_yv[384], xi.data(), MINUS * tau[E_V], D);
        at_xi_K(WIRES, 13, QUOT_Y, tau[E_Y] * modulus);
        at_xi(WIRES, 12, QUOT_V, 256, MINUS * tau[E_V] * modulus);
        for (int n = 0; n < 2; n++) at_xi_K(M3, (P + n) / 2, y_at(P + n), MINUS * tau[E_TABLE + n]);
        row[ON_I][pos(CELL_S)] -= tau[E_SYMBOL];
        if (kClaim62) one += tau[E_ONE];

        for (int p = 0; p < 4; p++)
            for (int r = 0; r < 3; r++) bits(row_p(p, r), 48, tau[E_P + p] * sigma[r]);
        for (int n = 0; n < 3; n++)
            for (int r = 0; r < 2; r++) {
                K w = tau[E_B2 + 2 * n + r];
                for (int i = 0; i < (n + 2) * 144; i++) row[ON_T0_B + r][i] += w;
                bits(ROW_O + 16 * n + 8 * r, 8, MINUS * w);
                bits(ROW_Q + (2 * n + r) * 10, 10, MINUS * w.s(251));
                one += (w * ones).s(251 * 512);
                at_xi(WIRES, 13, QUOT_O + (2 * n + r) * D, D, MINUS * w * modulus);
            }
        for (int n = 0; n < 4; n++) { // bytes that come with 128 subtracted leave 250 * 128
            K w = tau[E_B3 + n];
            B3_rows(n, w);
            one += (w * ones).s((kHashed && n < 3 ? 251 : 250) * 128);
        }

        for (int n = 0; n < 3 && kClaims61And63; n++) {
            for (int r = 0; r < 2; r++) {
                K w = tau[E_CANON] * sigma[2 * n + r];
                bits(ROW_O + 16 * n + 8 * r, 8, w);
                bits(ROW_OC + 16 * n + 8 * r, 8, w);
                one -= (w * ones).s(250);
            }
            if (!kHashed) continue;
            K w = tau[E_CANON_E] * sigma[n];
            B3_rows(n, w);
            bits(ROW_EC + 8 * n, 8, w);
            one += (w * ones).s(251 * 128 - 250);
        }
        for (int n = 0; n < 12 && kClaims61And63; n++) {
            K w = tau[E_CANON] * sigma[8 + n];
            for (int i = 48 - (1 << TOP_BITS); i < 48; i++) row[ON_B][n * 48 + i] += w;
            bits(ROW_TOP + n * TOP_BITS, TOP_BITS, w);
            one -= (w * ones).s((1 << TOP_BITS) - 1);
        }

        for (int j = 0; j < GATED; j++) {
            K w = tau[E_G + j / 2];
            if (j % 2 == 0) {
                bits(ROW_G + j / 2 * G_BITS, G_BITS, w);
                one -= (w * ones).s(1 << (G_BITS - 1));
            }
            w *= xi[j % 2 * 64];
            vaxpy(on(MA, j / 2, g_at(j)), xi.data(), MINUS * w, 64);
            vaxpyr(on(MA, j / 2, g_at(j) + D - 1), &xi[1], w, 63);
            w = tau[E_SLACK + j];
            row[ON_B_SLACK][ROW_S + j] = w;
            *on(MA, j / 2, g_at(j)) += w;
            one -= w.s(norm_bound(j % 6));
        }
        for (int s = 0; s < SLOTS; s++)
            for (int n = 0; n < 5; n++) {
                K w = tau[E_VRANGE + 5 * s + n];
                int j = 8 * s + (n ? n + 1 : 0);
                bits(row_v(s, n), v_bits(n), w);
                one -= (w * ones).s(1ULL << (v_bits(n) - 1));
                at_xi(M3, j / 2, v_at(j), D, MINUS * w);
                if (!n) at_xi(M3, j / 2, v_at(j + 1), D, MINUS * w.s(64));
            }
        for (int n = 0; n < BASES; n++) {
            K w = tau[E_X] * xi[n];
            if (n <= BASE_U) {
                row[ON_I][pos(n)] += w;
                continue;
            }
            K *cell = on(MA, X_LANE + (n - 17) / 4, X_AT + 3 * PASSED_ON[(n - 17) % 4]);
            for (int e = 0; e < 3; e++) cell[e] += w * T_POW[e];
        }

        if (!kHashed) return;
        // t'_16 to t'_19 are coefficients on the coset of odd rows.
        static u64 h[648 * 8];
        memset(h, 0, sizeof h);
        for (int k = 0; k < 512; k++)
            for (int a = 0; a < 6; a++) h[(k + 1) * 8 + a] = mu(fold_t[a / 3 * 512 + k].a[a % 3], om[M - 1 - k]);
        ntt(h, 648, 8, -1);
        for (int u = 0; u < 648; u++)
            for (int a = 0; a < 6; a++) row[ON_T_LOW + a / 3][2 * u + 1].a[a % 3] = h[u * 8 + a];
    }

    void wiring() {
        site.resize(program.sites.size());
        for (size_t e = 0; e < program.wiring.size(); e++)
            for (auto &[var, factor] : program.wiring[e]) {
                K w = tau[E_WIRING + e];
                if (factor == MINUS)
                    w = K() - w;
                else if (!(factor == K(1)))
                    w *= factor;
                (var.kind == SITE ? site : row[ON_A + var.kind])[var.index] += w;
            }
        for (size_t i = 0; i < program.sites.size(); i++) {
            auto &s = program.sites[i];
            if (s.kind == ROW) row[ON_MB][s.at] += site[i];
            if (s.kind != FIXED) continue;
            K *cell = on(s.page, s.lane, s.at), w = site[i];
            if (s.shape == ONE_COEFFICIENT) {
                *cell += w;
                continue;
            }
            for (int j = 0; j < FIXED_TERMS[s.shape]; j++, cell += 3) {
                cell[0] += w, cell[1] += times_t(w), cell[2] += times_t2(w);
                w = w.s(1 << FIXED_SHIFT[s.shape]);
            }
        }
    }

    void hash_claims(const Record &c) {
        Lkappa = lagrange(c.kappa, M), LQ = lagrange(c.nu, NQ);
        vscale(row[ON_ODD_GATES].data(), Lkappa.data(), tau[E_GATES], M);
        for (int i = 0; i < M; i += 2) row[ON_ODD_GATES][i] = K();
        call = powers(c.sigma, CALLS + 1);
        word.resize(512), triple.resize(512), message_rows.resize(M);
        for (auto &r : carry_rows) r.resize(M);
        for (auto &r : output_rows) r.resize(M);
        // Writes w, 2w, 4w, ... on the bits of output word e of call u, from bit first on.
        auto output_bits = [&](int e, int u, int first, int n, K w) {
            int offset = hashing.offset[hashing.output_lane + e];
            for (int i = 0; i < n; i++, w += w) output_rows[e][32 * u + (first + i + offset) % 32] = w;
        };

        K calls[2], digest_ones, power = tau_slot * tau_slot;
        for (int u = 0; u < CALLS; u++) calls[u & 1] += call[u];
        for (int l = 0; l < DIGEST; l++) digest_ones += xi[l];
        KV carry(32 * CARRY_LANES);
        for (size_t e = 0; e < hashing.equations.size(); e++) {
            auto &eq = hashing.equations[e];
            K w = power *= c.tau;
            if (kControl == ONE_CLAIM && dropped_claim == E_WORD + e) w = K();
            for (auto [lane, sign] : eq.lanes) word[lane] += sign > 0 ? w : K() - w;
            for (int j = 0; j < eq.carries; j++) carry[eq.first_carry + j] = w.s(1ULL << (32 + j));
            hash_constant += w * (calls[0].s(eq.constant[0]) + calls[1].s(eq.constant[1]));
            if (e < 8) // the chaining value of an odd call is the output of the call before
                for (int u = 0; u < CALLS; u += 2) output_bits(e, u, 0, 32, MINUS * w * call[u + 1]);
        }
        for (int u = 0; u < CALLS; u++) {
            for (int j = 0; j < CARRY_LANES; j++) vscale(&carry_rows[j][32 * u], &carry[32 * j], call[u], 32);
            K slot = u >= 6 ? tau_slot : K(1);
            K message = MINUS * slot * tau[E_B3 + u % 6 / 2] * xi[u % 2 * 64];
            for (int i = 0; i < 32; i++) message_rows[32 * u + i] = (message * xi[i / 8]).s(1 << i % 8);
            if (u % 2 == 0) continue;
            K digest = slot * tau[E_DIGEST + u % 6 / 2];
            hash_constant += (digest * digest_ones).s(128);
            for (int n = 0; n < DIGEST; n++) output_bits(n / 4, u, n % 4 * 8, 8, digest * xi[n]);
        }
        for (size_t h = 0; h < hashing.tests.size(); h++) {
            auto &t = hashing.tests[h];
            if (t.b == NO_LANE) continue;
            K x = LQ[SLOTS * D + h] * c.sigma;
            triple[t.a] -= x, triple[t.b] -= x, triple[t.out] += x;
        }
    }
};

// The list I of the entry, straight from the definitions.
static KV plain_entry(const Record &c) {
    Weights w(c);
    KV I(M), L = lagrange(c.r, M), r = powers(c.r, M + 1), L16 = lagrange(r[81], 16);
    const u64 m_inv = inv(M);
    K xi_inv = kinv(c.xi), r_inv = kinv(c.r), kappa = kappa_kernel(c, r[M]);
    K over_K = K(1) + T_POW[1] * r_inv + T_POW[2] * r_inv * r_inv;
    K base[] = {c.xi,
                w.xi[128],
                xi_inv,
                kpw(xi_inv, 128),
                c.sigma,
                kpw(c.sigma, 8),
                kpw(c.sigma, 3),
                w.xi[BASES],
                c.r,
                r[M],
                c.nu,
                kpw(c.nu, 324),
                r[16],
                c.a,
                c.am,
                kpw(c.am, 128),
                c.u};
    auto on_rows = [&](const KV &p) { return vdot(p.data(), L.data(), M); };
    auto on_coefficients = [&](const KV &p, int at) { // Lemma 4(a)
        K s;
        for (size_t k = 0; k < p.size(); k++) s += p[k] * r[M - 1 - at - k];
        return s.s(m_inv);
    };

    KV lane(512); // the weight of y on each hash lane
    if (kHashed) {
        K bit[32], word[32];
        for (int i = 0; i < 32 * CALLS; i++) bit[i % 32] += w.call[i / 32] * L[i];
        for (int o = 0; o < 32; o++)
            for (int i = 31; i >= 0; i--) word[o] = word[o] + word[o] + bit[(i + o) % 32];
        K message = on_rows(w.message_rows);
        for (int n = 0; n < hashing.lanes; n++)
            lane[n] = w.word[n] * word[hashing.offset[n]] + kappa * w.tau[E_BITS] * w.triple[n];
        for (int n = 0; n < CARRY_LANES; n++) lane[n] += on_rows(w.carry_rows[n]);
        for (int n = 0; n < 16; n++) lane[MESSAGE_LANE + n] += message * w.xi[4 * n];
        for (int n = 0; n < 8; n++) lane[hashing.output_lane + n] += on_rows(w.output_rows[n]);
        for (size_t h = 0; h < hashing.tests.size(); h++) I[2 * (SLOTS * D + h)] = lane[hashing.tests[h].a];
    }

    for (size_t i = 0; i < program.own.size(); i++) {
        auto [kind, k1, k2, k3] = program.own[i];
        K &v = I[pos(i)];
        switch (kind) {
        case BASE: v = base[k1]; break;
        case ONE: v = K(1); break;
        case SYMBOL: v = c.s; break;
        case R_INVERSE: v = kpw(r_inv, k1); break;
        case TAU:
            v = k1 == EXPONENT_SLOT ? w.tau_slot : w.tau[k1];
            if (k2) v = v.s(m_inv);
            break;
        case LAGRANGE16: v = L16[k1]; break;
        case GROUP:
            if (k3 == NOT_GEO) {
                v = on_coefficients(w.coefficient[page_index(k1)][k2], 0);
                break;
            }
            for (size_t j = 0; j < program.sites.size(); j++) {
                auto &s = program.sites[j];
                if (s.kind == GEOMETRIC && s.page == k1 && s.lane == k2 && s.shape == k3)
                    v += w.site[j] * r[M - 1 - s.at];
            }
            v = v.s(m_inv);
            if (GEO[k3].over_K()) v *= over_K;
            break;
        case ROWS: v = on_rows(w.row[k1]); break;
        case COSET_POWER: v = r[k2].s(om[(M - 2 * k1 * k2 % M) % M]); break;
        case KERNEL:
            v = w.kernel_site(SiteKind(k1), k2);
            if (k1 == BILINEAR) {
                v = (v * (r[648] + K(1))).s(q / 2 + 1);
            } else {
                int n = k1 == COSET81 ? 81 : k1 == QUADRATIC ? NQ : 324;
                u64 gn = om[2 * k2 * n % M];
                v = (v * (r[M] - K(1)) * kinv(r[n] - K(gn))).s(mu(gn, m_inv));
            }
            break;
        case KAPPA_KERNEL: v = kappa * w.tau[k1]; break;
        case FINGERPRINT: v = c.fp[k1]; break;
        case THETA: v = c.theta; break;
        case PAYLOAD:
            for (int l = 0; l < D; l++) v += w.xi[l].s(fq(c.x[k1][l] - 128));
            v *= w.tau[E_PAYLOAD];
            break;
        case FOLD: v = k1 ? on_coefficients(w.fold_yv, y_at(k1 - 1)) : on_coefficients(w.fold_t, 0); break;
        case HASH_WEIGHT: v = lane[hashing.tests[k1].b]; break;
        case HASH_CONSTANT: v = w.hash_constant; break;
        }
    }
    return I;
}

// FP(I, cp) under the parent's challenges, straight from the definition.
static K plain_fingerprint(const Record &parent, const KV &I, const Copy &cp) {
    KV L = lagrange(parent.r, M), L324 = lagrange(parent.nu, 324), xi = powers(parent.xi, D);
    K rows;
    for (int n = 0; n < Copy::ROWS; n++) rows += L324[copy_row(0, n) / 4] * eval_row(cp.row(n), xi.data());
    for (int n = 0; n < 81; n++) rows += L324[4 * n] * eval_row(cp.psi2[n], xi.data());
    return vdot(I.data(), L.data(), M) + parent.theta * rows;
}

// The identifier binds the variant, the parameters, the matrices, the sampler's table, the
// hash lanes and the program. The weights of claims 1 to 63 are code and not tables, so they
// enter through the entry at one fixed record.
static void compute_identifier() {
    Oracle g(IDENTIFIER);
    for (i64 w : {(i64)kHashed, (i64)kLate, (i64)kControl, (i64)P, (i64)WT, (i64)DIGEST, (i64)TAG, S0, S1, (i64)Z_CAP,
                  (i64)COPY_CAP, (i64)G_BITS, (i64)VZ_BITS, (i64)VM_BITS, (i64)TOP_BITS})
        g.word(w);
    g.absorb(matrix_seed, 32).absorb(psi_table, sizeof psi_table);
    g.word(hashing.equations.size());
    for (auto &eq : hashing.equations) {
        g.word(eq.lanes.size()).word(eq.first_carry).word(eq.carries);
        g.word(eq.constant[0]).word(eq.constant[1]);
        for (auto [lane, sign] : eq.lanes) g.word(lane).word(sign);
    }
    g.word(hashing.tests.size());
    for (auto &t : hashing.tests) g.word(t.a).word(t.b).word(t.out).word(t.b_weighed_here);
    g.absorb(hashing.offset, sizeof hashing.offset);
    g.word(program.gates).word(program.sites.size()).word(program.own.size());
    for (auto &s : program.sites)
        for (int w : s.key()) g.word(w);
    for (auto &key : program.own)
        for (int w : key) g.word(w);
    g.word(program.wiring.size());
    for (auto &form : program.wiring) {
        g.word(form.size());
        for (auto &[var, factor] : form) g.word(var.kind).word(var.index).absorb(&factor, sizeof(K));
    }
    static Record fixed;
    Oracle points = g;
    for (K *k : {&fixed.tau, &fixed.xi, &fixed.sigma, &fixed.nu, &fixed.kappa, &fixed.r}) *k = points.element();
    KV I = plain_entry(fixed);
    g.absorb(I.data(), M * sizeof(K)).squeeze(identifier, 32);
}
