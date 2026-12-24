// Making a ticket, Prove and Check (Section G1), without registration or handle.
// The top rows are held doubled (2X, 2U_m, 2Z_m), with the factor 1/2 taken into A_m.
#pragma once
#include "circuit.h"

#define TRIES 8
#define RATE 1.6
#define AT(row, i, c) ((((long)(row) * MB + (i) / 8) * D + (c)) * 8 + (i) % 8)
#define TOP_SIZE ((long)M * MB * D * 8)
#define OPENING_SIZE ((long)EVEN(ROWS) * MB * D * 8)
#define RANDOM_SIZE ((long)NU * K * D)

static view values, mask, masked;                              // the trace, a and d
static int sign, row_gates[M];                                 // b and n_i
static int8_t *X, *Phi, *coset;                                // coset: the parity of 2 Z_m
static int32_t *R, *U, *Z;                                     // r', one mask U^l and the opening
static i64 *P, *T1, *TU, *AZ;                                  // Y Phi^*, T_1, T_U and A Z
static c8 *Y_hat, *Phi_hat, *P_hat, *T_hat, *Z_hat, *TPhi_hat; // transforms
static i64 limb[3][D * 8] __attribute__((aligned(64)));

// The key [A_m A'], and its transforms in two and three signed limbs.
typedef double key_limb[RANK][M + FREE_ROWS][H][2];
static u64 A[RANK][M + FREE_ROWS][D];
static key_limb A2[2], A3[3];
enum { WIDTH2 = (LOG_Q + 1) / 2, WIDTH3 = (LOG_Q + 2) / 3 };

// Deviations of r, U_r and 2U_m; the bound on |2P'|; S; squares of S_f, B_r, B_u and B_z.
static double s0, dev_r, dev_u, dev_top, shift_bound, S, Sf2, Br2, Bu2, Bz2;

static void split_key(int limbs, int width, key_limb *out) {
    static c8 hat[H];
    for (int k = 0; k < RANK; k++)
        for (int r = 0; r < M + FREE_ROWS; r++) {
            memset(limb[0], 0, sizeof limb[0]);
            for (int c = 0; c < D; c++) {
                i64 x = centered(A[k][r][c]);
                for (int l = 0; l < limbs; l++) {
                    i64 y = l == limbs - 1 ? x : low_bits(x, width);
                    limb[0][8 * c + l] = y;
                    x = (x - y) >> width;
                }
            }
            forward64(limb[0], hat, 1);
            for (int l = 0; l < limbs; l++)
                for (int e = 0; e < H; e++) out[l][k][r][e][0] = hat[e].re[l], out[l][k][r][e][1] = hat[e].im[l];
        }
}

// Row k of one limb of the key, times the column x[0], x[stride], ..., at embedding e.
static inline c8 key_times(key_limb *a, int k, int e, const c8 *x, long stride) {
    c8 s = {ALL(0), ALL(0)};
    for (int r = 0; r < M + FREE_ROWS; r++) {
        vd re = ALL((*a)[k][r][e][0]), im = ALL((*a)[k][r][e][1]);
        c8 v = x[r * stride];
        s.re += re * v.re - im * v.im, s.im += re * v.im + im * v.re;
    }
    return s;
}

// out = A z mod Q, for a matrix z with m columns.
static void apply_key(const int32_t *z, i64 *out) {
    static c8 s[H];
    for (int b = 0; b < MB; b++) {
        for (int r = 0; r < M + FREE_ROWS; r++) forward32(z + AT(r, 8 * b, 0), Z_hat + (long)r * H, 1);
        for (int k = 0; k < RANK; k++) {
            for (int l = 0; l < 3; l++) {
                for (int e = 0; e < H; e++) s[e] = key_times(A3 + l, k, e, Z_hat + e, H);
                inverse(s, limb[l]);
            }
            const int32_t *last = z + AT(M + FREE_ROWS + k, 8 * b, 0);
            for (int j = 0; j < D * 8; j++)
                out[AT(k, 8 * b, 0) + j] =
                    combine(combine(limb[2][j], WIDTH3, limb[1][j]), WIDTH3, limb[0][j] + last[j]);
        }
    }
}

static void transform_tables(void) {
    for (int r = 0; r < M; r++)
        for (int k = 0; k < KB; k++)
            forward8(X + ((long)r * KB + k) * D * 8, Y_hat + r * KB + k, (long)EVEN(ROWS) * KB);
}

static void selectors(u32 pub, const u32 *claimed) {
    run(&masked, MASKED, pub);
    make_selectors(Phi, &masked, claimed);
    for (int r = 0; r < M; r++)
        for (int k = 0; k < KB; k++)
            forward8(Phi + ((long)r * KB + k) * D * 8, Phi_hat + r * KB + k, (long)EVEN(M) * KB);
}

// Steps 1 and 2 for the current mask: T = A (X; r) = 2^j T_1 + T_0, and r' = r - (0; T_0).
static void commit_tables(void) {
    static c8 s[H];
    long stride = (long)EVEN(ROWS) * KB;
    make_tables(X, &mask, sign);
    gaussian(R, RANDOM_SIZE, dev_r, 1);
    transform_tables();
    for (int r = 0; r < FREE_ROWS; r++)
        for (int k = 0; k < KB; k++) forward32(R + ((long)r * KB + k) * D * 8, Y_hat + (M + r) * KB + k, stride);
    for (int k = 0; k < RANK; k++)
        for (int b = 0; b < KB; b++) {
            for (int l = 0; l < 2; l++) {
                for (int e = 0; e < H; e++) s[e] = key_times(A2 + l, k, e, Y_hat + e * stride + b, KB);
                inverse(s, limb[l]);
            }
            int32_t *last = R + ((long)(FREE_ROWS + k) * KB + b) * D * 8;
            i64 *high = T1 + ((long)k * KB + b) * D * 8;
            for (int j = 0; j < D * 8; j++) {
                i64 t = combine(limb[1][j], WIDTH2, limb[0][j] + last[j]);
                if (t > (i64)Q / 2) t -= Q;
                i64 low = low_bits(t, DROP);
                high[j] = (t - low) >> DROP;
                last[j] -= low;
            }
            forward32(last, Y_hat + (M + FREE_ROWS + k) * KB + b, stride);
        }
}

// Step 3 for one try, without the commitment T_U.
static void draw_opening_mask(void) {
    static int32_t g[D];
    for (int r = 0; r < ROWS; r++)
        for (int i = 0; i < M; i++) {
            gaussian(g, D, r < M ? dev_top : dev_u, r < M ? 2 : 1);
            for (int c = 0; c < D; c++) U[AT(r, i, c)] = g[c];
        }
    for (int i = 0; i < M; i++) U[AT(i, i, 0)] = -sign * row_gates[i];
}

static void draw_mask(void) {
    for (int j = 0; j < CALLS; j++)
        for (int i = 0; i < 16; i++) mask.in[j][i] = rnd();
    for (int j = 0; j < ADDS; j++) mask.and_out[j] = rnd() & 0x7fffffff;
    run(&mask, MASKS, 0);
}

// A ticket for the current mask, with its first try.
static void finish_ticket(void) {
    sign = rnd() >> 63 ? 1 : -1;
    commit_tables();
    draw_opening_mask();
    apply_key(U, TU);
}
static void make_ticket(void) { draw_mask(), finish_ticket(); }

static void open_try(void) {
    for (long j = 0; j < OPENING_SIZE; j++) Z[j] = U[j] + P[j];
}

// d = values + a, P = Y Phi^* and Z = U + P.
static void prove(u32 pub, const u32 *claimed) {
    for (int j = 0; j < CALLS; j++)
        for (int i = 0; i < 16; i++) masked.in[j][i] = values.in[j][i] ^ mask.in[j][i];
    for (int j = 0; j < ADDS; j++) masked.and_out[j] = values.and_out[j] ^ mask.and_out[j];
    selectors(pub, claimed);
    product(Y_hat, EVEN(ROWS), EVEN(ROWS), Phi_hat, P_hat);
    for (int r = 0; r < ROWS; r++)
        for (int b = 0; b < MB; b++) inverse(entry(P_hat, r, 8 * b, 0), P + AT(r, 8 * b, 0));
    open_try();
}

// The rejection step.  It also returns <Z', P'> and |P'|^2, both for the doubled rows.
static int keep_try(double *inner, double *norm2) {
    double a = 0, p = 0, v = dev_top * dev_top;
    for (long j = 0; j < TOP_SIZE; j++) a += (double)Z[j] * P[j], p += (double)P[j] * P[j];
    for (int i = 0; i < M; i++) {
        double c = P[AT(i, i, 0)];
        p -= c * c, a -= c * Z[AT(i, i, 0)];
    }
    *inner = a, *norm2 = p;
    return uniform() * exp((shift_bound * shift_bound - p) / (2 * v)) * cosh(a / v) < 1;
}

static double column_norm2(const int32_t *z, int i) {
    double top = 0, rest = 0;
    for (int r = 0; r < ROWS; r++)
        for (int c = 0; c < D; c++) {
            double x = z[AT(r, i, c)];
            *(r < M ? &top : &rest) += x * x;
        }
    return top / 4 + rest;
}
static double largest_column2(const int32_t *z) {
    double n = 0;
    for (int i = 0; i < M; i++) n = fmax(n, column_norm2(z, i));
    return n;
}
static double randomness_norm2(void) {
    double n = 0;
    for (long j = 0; j < RANDOM_SIZE; j++) n += (double)R[j] * R[j];
    return n;
}

// The largest n_i + sqrt(D) |alpha_i - n_i|.
static double row_bound(void) {
    double worst = 0;
    for (int i = 0; i < M; i++) {
        double s = 0;
        for (int e = 0; e < H; e++) {
            const c8 *f = Phi_hat + ((long)e * EVEN(M) + i) * KB;
            vd a = ALL(0);
            for (int k = 0; k < KB; k++) a += f[k].re * f[k].re + f[k].im * f[k].im;
            double x = _mm512_reduce_add_pd(a) - row_gates[i];
            s += x * x;
        }
        worst = fmax(worst, row_gates[i] + sqrt(s / H * D));
    }
    return worst;
}

// Whether op(Phi) exceeds the bound: bound^2 I - Phi Phi^* has no Cholesky factor at some embedding.
static int op_exceeds(double bound) {
    product(Phi_hat, EVEN(M), EVEN(M), Phi_hat, P_hat);
    for (int e = 0; e < H; e++) {
        double re[M][M], im[M][M];
        for (int r = 0; r < M; r++)
            for (int i = 0; i <= r; i++) {
                c8 *p = entry(P_hat, r, i, e);
                double a = (r == i ? bound * bound : 0) - p->re[i % 8], b = -p->im[i % 8];
                for (int k = 0; k < i; k++) {
                    a -= re[r][k] * re[i][k] + im[r][k] * im[i][k];
                    b -= im[r][k] * re[i][k] - re[r][k] * im[i][k];
                }
                if (r > i) {
                    re[r][i] = a / re[i][i], im[r][i] = b / re[i][i];
                } else {
                    if (a <= 0) return 1;
                    re[r][r] = sqrt(a), im[r][r] = 0;
                }
            }
    }
    return 0;
}

// Check, against the ticket's T_1 and T_U in place of a handle.  Returns the tests that fail.
enum { BAD_DIAGONAL = 1, BAD_NORM = 2, BAD_EQUATION = 4, BAD_ROW = 8, BAD_COSET = 16 };
static int check(u32 pub, const u32 *claimed) {
    int bad = 0;
    selectors(pub, claimed);
    for (int k = 0; k < RANK; k++)
        for (int b = 0; b < KB; b++)
            forward64(T1 + ((long)k * KB + b) * D * 8, T_hat + k * KB + b, (long)EVEN(RANK) * KB);
    product(T_hat, EVEN(RANK), EVEN(RANK), Phi_hat, TPhi_hat);
    apply_key(Z, AZ);
    for (int i = 0; i < M; i++)
        if (Z[AT(i, i, 0)]) bad |= BAD_DIAGONAL;
    if (largest_column2(Z) > Bz2) bad |= BAD_NORM;
    if (fmin(row_bound(), (double)K * D * D / 4) > Sf2) bad |= BAD_ROW;
    for (long j = 0; j < TOP_SIZE; j++)
        if ((Z[j] ^ coset[j]) & 1) bad |= BAD_COSET;
    for (int k = 0; k < RANK; k++)
        for (int b = 0; b < MB; b++) {
            long o = AT(k, 8 * b, 0);
            inverse(entry(TPhi_hat, k, 8 * b, 0), limb[0]);
            for (int j = 0; j < D * 8; j++)
                if (b * 8 + j % 8 < M && combine(limb[0][j], DROP, TU[o + j]) != AZ[o + j]) bad |= BAD_EQUATION;
        }
    return bad;
}

// mean + 2 sqrt(v x) + c x at e^-x = 2^-143, as in Lemma 11.
static double tail_bound(double mean, double v, double c) {
    double x = 143 * M_LN2;
    return mean + 2 * sqrt(v * x) + c * x;
}

// The modulus, the key, and the widths and bounds of ticket_sizes.py.
static void setup(void) {
    size_t hat = sizeof(c8) * H;
    transform_init();
    seed(7);
    X = zeroed((long)M * K * D), Phi = zeroed((long)M * K * D), coset = zeroed(TOP_SIZE);
    R = zeroed(RANDOM_SIZE * 4), U = zeroed(OPENING_SIZE * 4), Z = zeroed(OPENING_SIZE * 4);
    P = zeroed(OPENING_SIZE * 8), T1 = zeroed((long)RANK * K * D * 8);
    TU = zeroed((long)RANK * MB * D * 64), AZ = zeroed((long)RANK * MB * D * 64);
    Y_hat = zeroed(hat * EVEN(ROWS) * KB), Phi_hat = zeroed(hat * EVEN(M) * KB), P_hat = zeroed(hat * EVEN(ROWS) * MB);
    T_hat = zeroed(hat * EVEN(RANK) * KB), Z_hat = zeroed(hat * ROWS), TPhi_hat = zeroed(hat * EVEN(RANK) * MB);
    for (long g = 0; g < GATES; g++) row_gates[row_of(g)]++;

    // The largest Q = 5 mod 8 below 2^LOG_Q that passes four Fermat tests.
    for (Q = (1ULL << LOG_Q) - 3;; Q -= 8)
        if (power(2, Q - 1) == 1 && power(3, Q - 1) == 1 && power(5, Q - 1) == 1 && power(7, Q - 1) == 1) break;
    for (int k = 0; k < RANK; k++)
        for (int r = 0; r < M + FREE_ROWS; r++)
            for (int c = 0; c < D; c++) A[k][r][c] = rnd() % Q;
    split_key(2, WIDTH2, A2);
    split_key(3, WIDTH3, A3);

    double N = GATES, n = K * D / 4.0, x = 143 * M_LN2;
    s0 = fmax(6, exp2((RANK * LOG_Q + 400.0 / D) / NU));
    S = 1.25 * sqrt(D / 4.0) * (sqrt(K) + sqrt(M));
    Sf2 = n * (1 + 3 * sqrt((double)D / K));
    dev_r = s0 / sqrt(M_PI), dev_u = dev_r * S;
    shift_bound = 2 * sqrt(S * S * N - N * N / (4 * M));
    dev_top = shift_bound / sqrt(2 * log(RATE));
    double vm = dev_top * dev_top / 4, v1 = dev_r * dev_r, v2 = dev_u * dev_u;
    double v0 = (exp2(2 * DROP) / 12 + 1 / 6.0) * (1 + exp2(DROP + 1 - LOG_Q));
    double t0 = RANK * K * D * v0 + exp2(2 * DROP - 2) * sqrt(RANK * K * D * x / 2);
    Br2 = tail_bound(RANDOM_SIZE * v1 + t0, RANDOM_SIZE * v1 * v1 + 2 * v1 * t0, 2 * v1);
    Bu2 = n * n / 4 + tail_bound(D * (M * vm + NU * v2), D * (M * vm * vm + NU * v2 * v2), 2 * fmax(vm, v2));
    Bz2 = 1.04 * 1.04 * D * (M * vm + NU * (v2 + v1 * n) + RANK * v0 * n);

    // The parity of 2 X Phi^* depends only on the layout (Lemma 9(b)): read it at zero masks and values.
    static const u32 zero[8];
    make_tables(X, &mask, 1);
    transform_tables();
    prove(0, zero);
    for (long j = 0; j < TOP_SIZE; j++) coset[j] = P[j] & 1;
}
