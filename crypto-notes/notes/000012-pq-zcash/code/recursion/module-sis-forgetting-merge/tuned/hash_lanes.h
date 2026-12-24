// The hash lanes: BLAKE3 written as bits, XOR triples and word equations.
// Call u uses rows 32u to 32u + 31. Lane n is lane n % 128 of column 16 + n / 128.
#pragma once
#include "oracle.h"

constexpr int CARRY_LANES = 11, MESSAGE_LANE = 11, NO_LANE = -1;

// sum of sign * word(lane) + sum of 2^(32+j) carry(first_carry + j) = constant
struct WordEquation {
    vector<pair<int, int>> lanes; // (lane, sign)
    int first_carry, carries;
    u32 constant[2]; // for even and for odd calls
};

// One term of claim 56: lane a is a bit, and if b is a lane then out = a xor b.
struct BitTest {
    int a, b, out;
    bool b_weighed_here; // b is never an a, so its linear weight C_u sits on this row
};

struct HashLayout {
    vector<WordEquation> equations;
    vector<BitTest> tests;
    int offset[512] = {0}; // the offset at which a lane's word is read
    int lanes = 0, output_lane = 0;
} hashing;

// Walks one compression. With columns == nullptr it records the layout, and otherwise it
// writes the bits of call u.
static void trace_call(i16 *const *columns, int u, const u32 *cv, const u32 *block, u32 flags, u32 *out) {
    const bool layout = !columns;
    int lanes = CARRY_LANES, carry = 0;
    int lane[16], message_lane[16], offset[16] = {0};
    u32 v[16], m[16];
    alignas(64) u32 stored[512] = {0};

    // A new lane that stores w at offset o and is read at offset read_at.
    auto put = [&](u32 w, int o, int read_at) {
        if (layout) hashing.offset[lanes] = read_at & 31;
        stored[lanes] = rotr(w, 32 - (o & 31));
        return lanes++;
    };
    auto test = [&](int a, int b = NO_LANE, int c = NO_LANE) {
        if (layout) hashing.tests.push_back({a, b, c, false});
    };
    auto equation = [&](vector<pair<int, int>> t, int carries, u32 even, u32 odd) {
        hashing.equations.push_back({t, carry, carries, {even, odd}});
    };

    memcpy(v, cv, 32);
    memcpy(v + 8, B3_IV, 16);
    v[12] = v[13] = 0, v[14] = 64, v[15] = flags;
    memcpy(m, block, 64);
    for (int i = 0; i < CARRY_LANES; i++) test(i);
    for (int i = 0; i < 16; i++) test(message_lane[i] = put(m[i], 0, 0));
    for (int i = 0; i < 16; i++) {
        lane[i] = NO_LANE;
        if (i / 4 == 2) continue; // words 8 to 11 are constants
        test(lane[i] = put(v[i], 0, 0));
        if (!layout) continue;
        // For odd calls, words 0 to 7 are tied to the previous output by the weights.
        if (i < 8)
            equation({{lane[i], 1}}, 0, B3_IV[i], 0);
        else if (i < 14)
            equation({{lane[i], 1}}, 0, 0, 0);
        else if (i == 14)
            equation({{lane[i], 1}}, 0, 64, 64);
        else
            equation({{lane[i], 1}}, 0, B3_START, B3_END_ROOT);
    }

    // a += b (+ message word); d = (d xor a) >>> n
    auto step = [&](int a, int b, int word, int d, int n) {
        u64 sum = (u64)v[a] + v[b] + (word < 0 ? 0 : m[word]);
        int carries = word < 0 ? 1 : 2, x = put(sum, offset[d], offset[d]);
        if (layout) {
            vector<pair<int, int>> t = {{x, 1}, {lane[b], -1}};
            if (word >= 0) t.push_back({message_lane[word], -1});
            if (lane[a] != NO_LANE) t.push_back({lane[a], -1});
            u32 k = lane[a] == NO_LANE ? B3_IV[a - 8] : 0;
            equation(t, carries, k, k);
        }
        for (int j = 0; j < carries; j++) stored[(carry + j) / 32] |= (u32)(sum >> (32 + j) & 1) << (carry + j) % 32;
        carry += carries;
        v[a] = sum, lane[a] = x, offset[a] = offset[d];
        int y = put(v[d] ^ v[a], offset[d], offset[d] + n);
        test(x, lane[d], y);
        v[d] = rotr(v[d] ^ v[a], n), lane[d] = y, offset[d] += n;
    };
    for (int r = 0; r < 7; r++) {
        for (int g = 0; g < 8; g++) {
            const int *i = B3_G[g];
            step(i[0], i[1], 2 * g, i[3], 16);
            step(i[2], i[3], -1, i[1], 12);
            step(i[0], i[1], 2 * g + 1, i[3], 8);
            step(i[2], i[3], -1, i[1], 7);
        }
        u32 t[16];
        int tl[16];
        for (int i = 0; i < 16; i++) t[i] = m[B3_PERM[i]], tl[i] = message_lane[B3_PERM[i]];
        memcpy(m, t, 64);
        memcpy(message_lane, tl, 64);
    }

    int output_lane = lanes;
    for (int i = 0; i < 8; i++) test(put(out[i] = v[i] ^ v[i + 8], offset[i], offset[i]));
    for (int i = 0; i < 8; i++) { // realign word i + 8 to the offset of word i
        int x = put(v[i + 8], offset[i], offset[i]);
        if (layout) equation({{x, 1}, {lane[i + 8], -1}}, 0, 0, 0);
        test(x, lane[i], output_lane + i);
        if (i > 3) test(lane[i + 8]);
    }

    if (layout) {
        hashing.lanes = lanes, hashing.output_lane = output_lane;
        vector<char> seen(512);
        for (auto &t : hashing.tests) assert(!seen[t.a]), seen[t.a] = 1;
        for (auto &t : hashing.tests)
            if (t.b != NO_LANE && !seen[t.b]) t.b_weighed_here = seen[t.b] = 1;
        for (int i = 0; i < lanes; i++) assert(seen[i]); // every lane can carry a weight
        return;
    }
    for (int i = 0; i < 32; i++)
        for (int g = 0; g < 16; g++) {
            Z bit = _mm512_set1_epi32(1u << i);
            u32 lo = _mm512_test_epi32_mask(_mm512_load_si512(stored + 32 * g), bit);
            u32 hi = _mm512_test_epi32_mask(_mm512_load_si512(stored + 32 * g + 16), bit);
            _mm512_storeu_si512(columns[g / 4] + (32 * u + i) * D + g % 4 * 32,
                                _mm512_maskz_set1_epi16(lo | hi << 16, 1));
        }
}
