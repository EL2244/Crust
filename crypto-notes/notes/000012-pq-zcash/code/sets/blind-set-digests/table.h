// The table digest of Section B at the parameters of Section G: s = 16, w = 128, 576 rows, polynomials of degree below
// 2^14.
#pragma once
#include "arith.h"
enum {
    DEG = 64,
    RING_ROWS = 9,
    ROWS = RING_ROWS * DEG,
    WINDOWS = 128,
    POLYS = 7,
    LOG_H = 14,
    LEN_H = 1 << LOG_H,
    COLUMNS = WINDOWS * 65536 / DEG,
    WORDS = 8 * (POLYS + 1)
};
static const u64 CAP = 1 << 13; // the capacity n
struct Slot {
    u32 word[WORDS];
}; // x, h_1(x), ..., h_7(x); its 16-bit halves are the windows
static inline int window(const Slot &s, int a) { return ((const u16 *)s.word)[a]; }
static inline E slot_value(const Slot &s, int k) {
    E e;
    for (int c = 0; c < 8; c++) ((u64 *)&e)[c] = s.word[8 * k + c] % Q;
    return e;
}
static u32 *B; // ring column c holds ROWS words from B + c * ROWS
static vector<E> hpoly[POLYS];
static Hash network; // the identifier, which starts every transcript

static void table_setup(const Hash &id) {
    network = id;
    Xof r(id, 0);
    B = alloc<u32>((size_t)COLUMNS * ROWS);
    for (size_t i = 0; i < (size_t)COLUMNS * ROWS; i++) B[i] = r.f();
    for (auto &p : hpoly) {
        p.resize(LEN_H);
        for (auto &c : p) c = r.e();
    }
}
// the slots of eight elements, by Horner's rule
static void features8(const E *x, Slot *out) {
    VE m;
    for (int l = 0; l < 8; l++) put(&m, l, x[l]);
    for (int k = 0; k <= POLYS; k++) {
        VE a = m;
        if (k) {
            a = broadcast(E0);
            for (int j = LEN_H - 1; j >= 0; j--) a = a * m + broadcast(hpoly[k - 1][j]);
        }
        for (int l = 0; l < 8; l++)
            for (int c = 0; c < 8; c++) out[l].word[8 * k + c] = lane(((V *)&a)[c], l);
    }
}
// Lemma 5: every top window is below floor(q / 2^16)
static bool admitted(const Slot &s) {
    for (u32 w : s.word)
        if (w >> 16 >= Q >> 16) return false;
    return true;
}
// the slots of n admitted elements drawn from r
static vector<Slot> random_slots(Xof &r, size_t n) {
    vector<Slot> s;
    while (s.size() < n) {
        E x[8];
        Slot t[8];
        for (auto &e : x) e = r.e();
        features8(x, t);
        for (auto &u : t)
            if (admitted(u) && s.size() < n) s.push_back(u);
    }
    return s;
}
// acc += m * B phi(slot), as polynomials of degree below 128 with integer coefficients
struct Wide {
    u64 c[RING_ROWS][2 * DEG];
};
static void add_columns(const Slot &s, u64 m, Wide &acc) {
    for (int a = 0; a < WINDOWS; a++) {
        const u32 *p = B + (size_t)(a * 1024 + (window(s, a) >> 6)) * ROWS;
        if (a + 1 < WINDOWS) {
            const char *next = (const char *)(B + (size_t)((a + 1) * 1024 + (window(s, a + 1) >> 6)) * ROWS);
            for (int i = 0; i < ROWS * 4; i += 64) _mm_prefetch(next + i, _MM_HINT_T0);
        }
        int shift = window(s, a) & 63;
        for (int r = 0; r < RING_ROWS; r++)
            for (int i = 0; i < DEG; i += 8) {
                V v = _mm512_cvtepu32_epi64(_mm256_load_si256((const __m256i *)(p + r * DEG + i)));
                u64 *o = acc.c[r] + shift + i;
                _mm512_storeu_si512(o, _mm512_loadu_si512(o) + (m == 1 ? v : _mm512_mul_epu32(v, BC(m))));
            }
    }
}
// the same for a list: columns are first added by shift, so that every access is aligned
static void add_list(const vector<Slot> &slot, const vector<i64> &mult, Wide &acc) {
    static V *by_shift = alloc<V>(DEG * ROWS / 8);
    memset(by_shift, 0, DEG * ROWS * 8);
    for (int a = 0; a < WINDOWS; a++)
        for (size_t e = 0; e < slot.size(); e++) {
            if (e + 2 < slot.size()) {
                const char *next = (const char *)(B + (size_t)(a * 1024 + (window(slot[e + 2], a) >> 6)) * ROWS);
                for (int i = 0; i < ROWS * 4; i += 64) _mm_prefetch(next + i, _MM_HINT_T0);
            }
            if (!mult[e]) continue;
            const u32 *p = B + (size_t)(a * 1024 + (window(slot[e], a) >> 6)) * ROWS;
            V *o = by_shift + (window(slot[e], a) & 63) * (ROWS / 8);
            for (int i = 0; i < ROWS / 8; i++) {
                V v = _mm512_cvtepu32_epi64(_mm256_load_si256((const __m256i *)(p + 8 * i)));
                o[i] += mult[e] == 1  ? v
                        : mult[e] > 0 ? _mm512_mul_epu32(v, BC(mult[e]))
                                      : _mm512_mul_epu32(BC(Q) - v, BC(-mult[e]));
            }
        }
    memset(&acc, 0, sizeof acc);
    for (int s = 0; s < DEG; s++)
        for (int r = 0; r < RING_ROWS; r++)
            for (int i = 0; i < DEG; i++) acc.c[r][s + i] += ((u64 *)by_shift)[s * ROWS + r * DEG + i];
}
typedef vector<u64> Vec;           // words modulo q
static Vec wrap(const Wide &acc) { // reduce modulo X^64 + 1 and q
    Vec y(ROWS);
    for (int r = 0; r < RING_ROWS; r++)
        for (int i = 0; i < DEG; i++) y[r * DEG + i] = sub(acc.c[r][i] % Q, acc.c[r][DEG + i] % Q);
    return y;
}
