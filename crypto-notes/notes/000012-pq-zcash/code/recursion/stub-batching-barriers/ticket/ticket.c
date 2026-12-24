// Tests and measurements of the ticket's prototype.
// Usage: ticket check|rates|wiring|rejection RUNS, or ticket time
#include "ticket.h"

#define PUB 5 // the public word of the statement

enum witness { RANDOM, ZEROS, ONES, REPEATED };
static void draw_witness(enum witness w) {
    for (int j = 0; j < CALLS; j++)
        for (int i = 0; i < 16; i++)
            values.in[j][i] = w == ZEROS ? 0 : w == ONES ? ~0u : w == REPEATED && j ? values.in[0][i] : rnd();
}

static void evaluate_and_prove(void) {
    run(&values, EVALUATE, PUB);
    prove(PUB, values.out);
}

// Honest messages over all wirings and witnesses, then altered and false ones.
// A false message must fail the named test and no other test but the norms.
static void test_check(int runs) {
    int honest = 0, coset_ = 0, flipped = 0, one = 0, zeroed_ = 0, forced = 0, two = 0, input = 0, output = 0;
    int parity = 0, long_mask = 0, plain = 0;
    int exact = BAD_DIAGONAL | BAD_EQUATION | BAD_COSET;
    double inner, norm2;
    for (int t = 0; t < runs; t++) {
        wiring = t % 3;
        make_ticket();
        draw_witness(t % 4);
        evaluate_and_prove();
        while (!keep_try(&inner, &norm2)) draw_opening_mask(), apply_key(U, TU), open_try();
        honest += !check(PUB, values.out) && !op_exceeds(S);

        Z[AT(0, 1, 1)]++;
        coset_ += (check(PUB, values.out) & BAD_COSET) != 0;
        Z[AT(0, 1, 1)]--;
        masked.and_out[rnd() % ADDS] ^= 1u << rnd() % 31;
        flipped += (check(PUB, values.out) & BAD_EQUATION) != 0;

        // One false gate, with everything after it consistent: the doubled diagonal term is -2b.
        wiring = CHAIN;
        make_ticket();
        int row = rnd() % (M - 1);
        fault[0] = (long)row * GROUPS * D + rnd() % (GROUPS * D);
        evaluate_and_prove();
        int32_t *diagonal = Z + AT(row, row, 0), shift = -*diagonal;
        one += (check(PUB, values.out) & exact) == BAD_DIAGONAL && *diagonal == -2 * sign;
        *diagonal = 0;
        zeroed_ += (check(PUB, values.out) & exact) == BAD_EQUATION;
        if (LOG_Q < 31) { // restore the equation through the rows of I_k, which then fit 32 bits
            for (int k = 0; k < RANK; k++)
                for (int c = 0; c < D; c++) {
                    int32_t *z = Z + AT(M + FREE_ROWS + k, row, c);
                    *z = centered(*z - (__int128)shift * A[k][row][c]);
                }
            forced += (check(PUB, values.out) & (exact | BAD_NORM)) == BAD_NORM;
        }

        // Two false gates in one row, one turning 0 to 1 and the other 1 to 0, do not cancel.
        for (;;) {
            fault[1] = (long)row * GROUPS * D + rnd() % (GROUPS * D);
            run(&values, EVALUATE, PUB);
            int a = values.and_out[fault[0] / 31] >> fault[0] % 31 & 1,
                b = values.and_out[fault[1] / 31] >> fault[1] % 31 & 1;
            if (fault[0] != fault[1] && a != b) break;
        }
        prove(PUB, values.out);
        two += (check(PUB, values.out) & exact) == BAD_DIAGONAL && *diagonal == -4 * sign;
        fault[0] = fault[1] = -1;

        run(&values, EVALUATE, PUB);
        prove(PUB ^ 1, values.out);
        input += (check(PUB ^ 1, values.out) & exact) == BAD_DIAGONAL;
        u32 claimed[8];
        memcpy(claimed, values.out, 32);
        claimed[rnd() % 8] ^= 1u << rnd() % 32;
        prove(PUB, claimed);
        output += (check(PUB, claimed) & exact) == BAD_DIAGONAL;
    }
    // Tickets that registration would refuse, each with true gates and a true equation.
    for (int t = 0; t < runs; t++) {
        wiring = t % 3;
        draw_witness(RANDOM);
        make_ticket();
        U[AT(0, 1, 1)]++, apply_key(U, TU), evaluate_and_prove();
        parity += check(PUB, values.out) == BAD_COSET;
        U[AT(0, 1, 1)]--, U[AT(M, 1, 1)] += sqrt(Bz2), apply_key(U, TU), open_try();
        long_mask += check(PUB, values.out) == BAD_NORM;
        mask = values, run(&mask, MASKS, 0), finish_ticket(), evaluate_and_prove();
        plain += (check(PUB, values.out) & ~BAD_NORM) == BAD_ROW;
    }
    printf(
        "of %d runs: honest accepted %d; refused: off the coset %d, d changed after proving %d, one false gate %d,\n"
        "  its diagonal zeroed %d, then the equation forced %d (run only for log Q < 31), two opposite false gates %d,\n"
        "  false public input %d, false output %d; largest rounding error %.3f\n",
        runs, honest, coset_, flipped, one, zeroed_, forced, two, input, output, max_rounding);
    printf("  refused by one test: a mask off the integers %d, a long mask %d, masks chosen to make d zero %d\n",
           parity, long_mask, plain);
}

// How often each bound fails, and how close honest runs come to it.
static void test_rates(int runs) {
    int over_r = 0, over_u = 0, over_s = 0, tight_s = 0, kept = 0, lost = 0, refused = 0;
    double r = 0, u = 0, z = 0, f = 0, inner, norm2;
    for (int t = 0; t < runs; t++) {
        wiring = t % 3;
        make_ticket();
        draw_witness(t % 4);
        evaluate_and_prove();
        over_s += op_exceeds(S), tight_s += op_exceeds(0.9 * S);
        r = fmax(r, randomness_norm2()), over_r += randomness_norm2() > Br2;
        int long_mask = 0, sent = 0;
        for (int l = 0; l < TRIES; l++) {
            if (l) draw_opening_mask(), open_try();
            u = fmax(u, largest_column2(U)), long_mask |= largest_column2(U) > Bu2;
            if (!keep_try(&inner, &norm2)) continue;
            kept++;
            if (sent++) continue;
            apply_key(U, TU);
            refused += check(PUB, values.out) != 0;
            z = fmax(z, largest_column2(Z)), f = fmax(f, row_bound());
        }
        over_u += long_mask, lost += !sent;
    }
    printf("of %d tickets: over B_r %d, over B_u %d, over S %d (over 0.9 S %d), no try kept %d, refused by Check %d;"
           " tries kept %d of %d\n  largest norm over its bound: B_r %.3f, B_u %.3f, B_z %.3f, S_f %.3f\n",
           runs, over_r, over_u, over_s, tight_s, lost, refused, kept, TRIES * runs, sqrt(r / Br2), sqrt(u / Bu2),
           sqrt(z / Bz2), sqrt(f / Sf2));
}

// Why the handle binds id.  The ticket is well formed for the wiring FREE.  Its masks make each
// call's masked input equal the previous masked output, so the message also reads as one for CHAIN.
static void test_wiring(int runs) {
    int accepted = 0, false_output = 0;
    static view chain;
    for (int t = 0; t < runs; t++) {
        u32 out[CALLS][8], mask_out[8];
        draw_witness(RANDOM);
        begin(&values, EVALUATE);
        for (int j = 0; j < CALLS; j++) compress(values.in[j], PUB ^ j, 64, out[j]);
        memcpy(values.out, out[CALLS - 1], 32);

        wiring = FREE;
        draw_mask();
        begin(&mask, MASKS);
        for (int j = 0; j < CALLS; j++) {
            for (int i = 0; j && i < 8; i++) mask.in[j][i] = mask_out[i] ^ out[j - 1][i] ^ values.in[j][i];
            compress(mask.in[j], 0, 64, mask_out);
        }
        memcpy(mask.out, mask_out, 32);
        finish_ticket();

        wiring = CHAIN;
        prove(PUB, values.out);
        accepted += !check(PUB, values.out);
        chain = values;
        run(&chain, EVALUATE, PUB);
        false_output += memcmp(chain.out, values.out, 32) != 0;
    }
    printf("ticket for another wiring, %d runs: accepted for the chain %d, output is not the chain's %d\n", runs,
           accepted, false_output);
}

// The rejection step at widths near |P'|, where its effect shows.  Along P', kept openings should
// have mean 0, variance 1 and fourth moment 3, in units of the width.
static void test_rejection(int runs) {
    make_ticket();
    draw_witness(ZEROS);
    evaluate_and_prove();
    shift_bound = 1.02 * M * sqrt(D * (K * D / 4.0));
    for (double ratio = 1; ratio <= 2; ratio += 0.5) {
        int kept = 0, flip = 1;
        double m1 = 0, m2 = 0, m4 = 0, all2 = 0, inner, norm2;
        dev_top = ratio * shift_bound;
        for (int t = 0; t < runs; t++) {
            if (rnd() >> 63) { // a fresh sign b
                flip = -flip, sign = -sign;
                for (long j = 0; j < TOP_SIZE; j++) P[j] = -P[j];
            }
            draw_opening_mask();
            open_try();
            int keep = keep_try(&inner, &norm2);
            double x = flip * inner / (dev_top * sqrt(norm2));
            all2 += x * x;
            if (keep) kept++, m1 += x, m2 += x * x, m4 += x * x * x * x;
        }
        printf("width %.1f times the bound: kept %.3f (1/M = %.3f); mean %.3f, variance %.3f, fourth moment %.2f;"
               " variance without rejection %.3f\n",
               ratio, (double)kept / runs, exp(-1 / (2 * ratio * ratio)), m1 / kept, m2 / kept, m4 / kept, all2 / runs);
    }
}

#define BEST_OF(result, code)                 \
    double result = 1e9;                      \
    for (int n_ = 0; n_ < 9; n_++) {          \
        double t_ = now_ms();                 \
        code;                                 \
        result = fmin(result, now_ms() - t_); \
    }

// All of a ticket but its handle.  Returns whether it must be resampled.
static int whole_ticket(void) {
    make_ticket();
    int bad = randomness_norm2() > Br2 || largest_column2(U) > Bu2;
    for (int l = 1; l < TRIES; l++) draw_opening_mask(), apply_key(U, TU), bad |= largest_column2(U) > Bu2;
    return bad;
}

static void one_try(void) {
    double inner, norm2;
    evaluate_and_prove();
    op_exceeds(S);
    keep_try(&inner, &norm2);
}

static void time_all(void) {
    int bad = 0;
    draw_witness(RANDOM);
    BEST_OF(ticket, bad |= whole_ticket())
    BEST_OF(rebuilt, (draw_mask(), commit_tables(), draw_opening_mask(), one_try()))
    apply_key(U, TU);
    BEST_OF(cached, one_try())
    BEST_OF(checking, bad |= check(PUB, values.out))
    double cache = sizeof(c8) * H * EVEN(ROWS) * KB + TRIES * 4.0 * OPENING_SIZE;
    printf(
        "D = %d, ms: ticket %.0f, one try of Prove %.0f with a cache of %.0f MB or %.0f rebuilding the ticket, Check %.0f%s\n",
        D, ticket, cached, cache / 1e6, rebuilt, checking, bad ? " (a bound failed)" : "");
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "";
    int runs = argc > 2 ? atoi(argv[2]) : 1;
    if (runs < 1) mode = "";
    u32 zero[16] = {0}, out[8];
    begin(&values, EVALUATE);
    compress(zero, 0, 0, out);
    if (out[0] != 0xb94913af) return puts("wrong BLAKE3 hash of the empty input"), 1;
    memset(&values, 0, sizeof values);
    setup();
    if (!strcmp(mode, "check")) {
        printf("D = %d: m, K, k, nu = %d, %d, %d, %d; Q = %llu, j = %d, s0 = %.1f, N = %d\n", D, M, K, RANK, NU,
               (unsigned long long)Q, DROP, s0, GATES);
        printf("log B_r, B_u, B_z, beta = %.2f, %.2f, %.2f, %.2f\n", log2(Br2) / 2, log2(Bu2) / 2, log2(Bz2) / 2,
               log2(sqrt(Bz2) + sqrt(Bu2) + sqrt(Sf2 * (GATES + Br2))));
        test_check(runs);
    } else if (!strcmp(mode, "rates")) {
        test_rates(runs);
    } else if (!strcmp(mode, "wiring")) {
        test_wiring(runs);
    } else if (!strcmp(mode, "rejection")) {
        test_rejection(runs);
    } else if (!strcmp(mode, "time")) {
        time_all();
    } else {
        return puts("usage: ticket check|rates|wiring|rejection RUNS, or ticket time"), 1;
    }
    return 0;
}
