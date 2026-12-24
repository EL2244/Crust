// Parameters, switches and the layout of the columns (Section C).
#pragma once
#define FAST
#include "../arith.h"

#include <malloc.h>

#include <array>
#include <climits>
#include <map>
#include <memory>
#include <random>
#include <string>
using namespace std;

#include "vector.h"

// ---- Switches

#ifdef HASHED // the parent proves the BLAKE3 calls behind its children's digests
constexpr bool kHashed = true;
#else // riding: the preimages stay on chain
constexpr bool kHashed = false;
#endif

#ifdef LATE // Proposition 15: one more column in place of the polynomial f
constexpr bool kLate = true;
#else
constexpr bool kLate = false;
#endif

// A control drops one of the rules for a program (Section F), so that a test can break it.
enum Control {
    SOUND,
    NO_CLAIM_62,         // the cell I_one is left free
    NO_CLAIMS_61_63,     // bit strings need not be canonical
    NO_PUBLIC_RANGES,    // Verify does not check the range of public fields
    SYMBOL_OUTSIDE_LINK, // the entry holds s, but the link query does not
    SYMBOL_READS_PLANES, // the symbol reads Z0 + 65 Z1, which depends on how z is split
    FREE_IDLE_ROWS,      // idle wire rows are not forced to zero
    NO_PLANE_CAP,        // the decider tests only the norm of z, not its planes
    ONE_CLAIM,           // the claim with the exponent dropped_claim has weight zero
};
#ifndef CONTROL
#define CONTROL SOUND
#endif
constexpr Control kControl = CONTROL;
int dropped_claim = 0;

// ---- Sizes

constexpr int SLOTS = 2;
constexpr int P1 = 8 * SLOTS + (kHashed ? 4 : 0); // columns committed in round 1
constexpr int P = P1 + kLate;                     // all columns; the late column is the last
constexpr int GATED = 6 * SLOTS;
constexpr int CELLS = M * D;
constexpr int CALLS = 6 * SLOTS;        // compressions of BLAKE3
constexpr int NQ = kHashed ? 648 : 324; // n_Q
constexpr int NQ_STEP = M / NQ;
constexpr int BASES = 25;
constexpr int DIGEST = 21, TAG = 14; // bytes
constexpr int EXPONENT_SLOT = 4096;  // slot 1 adds this to the exponent of tau

constexpr i64 S0 = 65000000, S1 = 60LL * CELLS; // bounds on squared norms
constexpr int Z_CAP = 8000, COPY_CAP = 128;     // the decider's caps on cells
constexpr double PSI_WIDTH = 12.7;
constexpr int SYMBOL_RADIX = kControl == SYMBOL_READS_PLANES ? 65 : 64;

// The eight columns of a slot.
enum Role { Z0, Z1, MA, MB, M2, M3, BITS, WIRES };
constexpr i64 norm_bound(int role) { return role == Z1 ? S1 : S0; }

// Rows of the bit column B.
constexpr int G_BITS = 27, VZ_BITS = 30, VM_BITS = 26;
constexpr int TOP_BITS = kHashed ? 4 : 5; // a word has a zero among its top 2^TOP_BITS bits
constexpr int ROW_O = 576;                // o_1, o_2, o_3 and the payload's witness
constexpr int ROW_W = ROW_O + 48;
constexpr int ROW_Q = ROW_O + 64;   // quotients q of claims 11-16
constexpr int ROW_QE = ROW_Q + 60;  // quotients q', q'' of claims 17-20
constexpr int ROW_G = ROW_QE + 32;  // claims 21-26
constexpr int ROW_S = 894;          // claims 27-38
constexpr int ROW_V = 906;          // claims 39-48
constexpr int ROW_OC = 1174;        // 250 - o_n
constexpr int ROW_EC = ROW_OC + 48; // 250 - e_n
constexpr int ROW_TOP = ROW_EC + (kHashed ? 24 : 0);
constexpr int ROWS_USED = ROW_TOP + 12 * TOP_BITS;
constexpr int row_p(int page, int r) { return (page * 3 + r) * 48; }
constexpr int v_bits(int n) { return n ? VM_BITS : VZ_BITS; }
constexpr int row_v(int slot, int n) { return ROW_V + slot * 134 + (n ? VZ_BITS + (n - 1) * VM_BITS : 0); }

// Field lanes 12, 13 and 14 of the wire column hold quotients, at these coefficients.
constexpr int QUOT_T = 0, QUOT_V = 1024; // lane 12: claims 1 and 3
constexpr int QUOT_Y = 0, QUOT_O = 384;  // lane 13: claims 2 and 11-16; lane 14: 17-20

// Position in I of the n-th base or own value. The hashed variant keeps even rows for the
// weights of the bilinear site.
constexpr int pos(int n) { return kHashed ? 2 * n + 1 : n; }
constexpr int BASE_U = 16, CELL_ONE = 17, CELL_S = 18;

// Row of M_b for copy row n of a slot, where n counts psi1, then c, then the digest rows.
constexpr int copy_row(int slot, int n) { return 2 * slot + 4 * (n + n / 3 + 1); }
constexpr int psi2_row(int slot, int n) { return 2 * slot + 16 * n; }
constexpr int gate_row(int g) { return kHashed ? 2 * g + 1 : g + g / 3 + 1; }

// Entries of X that become bases 17 to 24 of the node.
constexpr int PASSED_ON[4] = {0, 1, 14, 15};

typedef uint32_t u32;
typedef vector<i16> Column;
const K T_POW[3] = {K(1), K(0, 1), K(0, 0, 1)}; // 1, t, t^2
const K MINUS(q - 1);

static double now_ms() {
    return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count() * 1e3;
}

static KV powers(K x, int n) {
    KV p(n + 32);
    vpow(x, n, p.data());
    p.resize(n);
    return p;
}

// The values at x of the Lagrange polynomials of H_n.
static KV lagrange(K x, int n) {
    KV p(n + 8);
    LJ job = {x, kpw(x, n), n, p.data()};
    vlag(&job, 1);
    p.resize(n);
    return p;
}

// x t and x t^2, using t^3 = 2.
static K times_t(const K &x) { return K(ad(x.a[2], x.a[2]), x.a[0], x.a[1]); }
static K times_t2(const K &x) { return K(ad(x.a[1], x.a[1]), ad(x.a[2], x.a[2]), x.a[0]); }

static K square_n(K x, int n) {
    while (n--) x *= x;
    return x;
}
static K pow81(K x) {
    for (int i = 0; i < 4; i++) x = x * x * x;
    return x;
}

// A row of cells, evaluated with the given powers.
static K eval_row(const i16 *w, const K *pw_) {
    A8 s;
    for (int l = 0; l < D; l += 8)
        fmac(s, ld8(pw_ + l), posq(_mm512_cvtepi16_epi64(_mm_loadu_si128((__m128i *)(w + l)))));
    return hsum(s);
}

static i64 squared_norm(const i16 *w) {
    Z s = ZI;
    for (int i = 0; i < CELLS; i += 512) {
        Z a = ZI;
        for (int j = 0; j < 512; j += 32) {
            Z x = _mm512_loadu_si512(w + i + j);
            DP(a, x, x);
        }
        s = AD(s, AD(_mm512_srli_epi64(a, 32), a & BC(0xffffffff)));
    }
    return _mm512_reduce_add_epi64(s);
}
