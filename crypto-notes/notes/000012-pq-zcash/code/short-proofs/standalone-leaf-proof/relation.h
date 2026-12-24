// relation.h: the index (calls, links, gates, single equations), its well-formedness, and the check of a witness.
#pragma once
#include "hash.h"

#define NS (24 / NL)                       // segments of a call
#define WIDTH (1600 * NS)
#define M0 (1600 * (NS - 1))
#define CALLBITS (1280 + M0)
#define SC ((CALLBITS + KAPPA - 1) / KAPPA)   // symbols of a call

enum { ZERO, WIT, PUB, SEL };              // PUB addresses the statement; SEL names a selection
typedef struct { u32 kind, at; } Str;
typedef struct { Str left, right; } Link;  // "left" is unused in the link of a call's output
typedef struct { u32 call, e[4], eq; } Sel;
typedef struct { Str e, e2; u32 ec; Str a, a2, pub; u32 len; } Gate;
typedef struct { u32 x, y, z, n, ny, cin, eq; } Adder;
typedef struct { u32 n, c, eq; Str term[6]; } Affine;   // the sum of the n bits equals c
enum { MAXCALL = 1 << NU, MAXEQ = 4 << NU };
typedef struct {
    char context[32];
    u32 nc, stlen, aux, nlink, nsel, ngate, nadd, naff, nsingle;
    u64 lane16[MAXCALL], lane20[MAXCALL];
    Link out[MAXCALL], link[MAXEQ];
    Sel sel[MAXCALL];
    Gate gate[MAXEQ];
    Adder add[MAXCALL];
    Affine aff[MAXCALL];
} Index;

AI u32 call_at(u32 j) { return j * SC * KAPPA; }
static u32 wit_symbols(const Index *x) { return x->nc * SC + (x->aux + KAPPA - 1) / KAPPA; }
static u32 wit_bytes(const Index *x) { return (wit_symbols(x) * KAPPA + 7) / 8; }
static u32 glue_len(const Index *x) {
    u32 n = 4 * x->nsel + x->ngate;
    for (u32 i = 0; i < x->nadd; i++) n += x->add[i].n;
    return n;
}
AI u32 getbit(const u8 *p, u64 i) { return p[i / 8] >> i % 8 & 1; }
AI u64 get64(const u8 *p, u64 i) {   // buffers have slack past their end
    u64 a;
    memcpy(&a, p + i / 8, 8);
    return i % 8 ? a >> i % 8 | (u64)p[i / 8 + 8] << (64 - i % 8) : a;
}
static void putbits(u8 *p, u64 i, const u64 *v, int n) {
    for (int b = 0; b < n; b++) p[(i + b) / 8] = (p[(i + b) / 8] & ~(1 << (i + b) % 8)) | (v[b / 64] >> b % 64 & 1) << (i + b) % 8;
}
typedef struct { u64 w[4]; } Bits;
static Bits str_bits(Str s, u32 len, const u8 *w, const u8 *st) {
    Bits r = {{0}};
    if (s.kind == ZERO) return r;
    for (u32 i = 0; 64 * i < len; i++) r.w[i] = get64(s.kind == WIT ? w : st, s.at + 64 * i);
    if (len % 64) r.w[len / 64] &= (1ull << len % 64) - 1;
    return r;
}
AI Bits bx(Bits a, Bits b) { for (int i = 0; i < 4; i++) a.w[i] ^= b.w[i]; return a; }
AI int bzero_(Bits a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
AI Str slot(u32 j, int s) { return (Str){WIT, call_at(j) + 256 * s}; }
AI u32 str_bit(Str s, const u8 *w, const u8 *st) { return s.kind == ZERO ? 0 : getbit(s.kind == WIT ? w : st, s.at); }
AI u32 adder_y(const Adder *a, const u8 *w, u32 i) { return i < a->ny ? getbit(w, a->y + i) : 0; }

// A committed string lies in the slots of one call or in the auxiliary bits.
static int str_ok(const Index *x, Str s, u32 len, int kinds) {
    if (s.kind > PUB || !(kinds >> s.kind & 1)) return 0;
    if (s.kind == PUB) return (u64)s.at + len <= 8ull * x->stlen;
    if (s.kind == ZERO) return 1;
    u32 end = call_at(x->nc);
    return s.at >= end ? (u64)s.at + len <= (u64)end + x->aux : s.at % (SC * KAPPA) + len <= 1280;
}
static int well_formed(const Index *x) {
    enum { Z = 1 << ZERO, W = 1 << WIT, P = 1 << PUB };
    if (x->nc < 1 || x->nc > MAXCALL || x->nlink > MAXEQ || x->ngate > MAXEQ || x->nsel > MAXCALL || x->nadd > MAXCALL || x->naff > MAXCALL || x->aux >> 30) return 0;
    u32 eq = 0, nsel = 0, ok = 1;
    for (u32 i = 0; i < x->nc + x->nlink; i++) {
        const Link *l = i < x->nc ? &x->out[i] : &x->link[i - x->nc];
        if (i >= x->nc) ok &= str_ok(x, l->left, 256, W);
        if (l->right.kind == SEL) ok &= l->right.at == nsel++;   // each selection is used once, in order
        else ok &= str_ok(x, l->right, 256, Z | W | P);
    }
    ok &= nsel == x->nsel;
    for (u32 i = 0; i < x->nsel; i++, eq += 6) {
        ok &= x->sel[i].call < x->nc && x->sel[i].eq == eq;
        for (int k = 0; k < 4; k++) ok &= str_ok(x, (Str){WIT, x->sel[i].e[k]}, 1, W);
    }
    for (u32 i = 0; i < x->ngate; i++) {
        const Gate *g = &x->gate[i];
        ok &= g->len <= 256 && g->ec <= 1 && str_ok(x, g->e, 1, Z | W) && str_ok(x, g->e2, 1, Z | W) &&
              str_ok(x, g->a, g->len, Z | W) && str_ok(x, g->a2, g->len, Z | W) && str_ok(x, g->pub, g->len, Z | P);
    }
    for (u32 i = 0; i < x->nadd; eq += x->add[i++].n + 1) {
        const Adder *a = &x->add[i];
        ok &= a->n >= 1 && a->n <= 256 && a->ny <= a->n && a->cin <= 1 && a->eq == eq && str_ok(x, (Str){WIT, a->x}, a->n, W) &&
              str_ok(x, (Str){WIT, a->y}, a->ny, W) && str_ok(x, (Str){WIT, a->z}, a->n, W);
    }
    for (u32 i = 0; i < x->naff; i++, eq++) {
        ok &= x->aff[i].n <= 6 && x->aff[i].c <= 1 && x->aff[i].eq == eq;
        for (u32 k = 0; ok && k < x->aff[i].n; k++) ok &= str_ok(x, x->aff[i].term[k], 1, W | P);
    }
    return ok && eq == x->nsingle;
}

// The states of eight calls. lin[l] receives the linear layer's output in round l of each segment,
// one byte for each bit of the state, whose bit c belongs to call 8b + c. end receives the last states.
static void trace8(const Index *x, const u8 *w, u32 b, u8 *lin, size_t stride, u64 (*end)[8]) {
    u8 idx[64];
    __mmask8 live = 0;
    for (int i = 0; i < 64; i++) idx[i] = (7 - i % 8) * 8 + i / 8;
    for (int c = 0; c < 8; c++) live |= (8 * b + c < x->nc) << c;
    for (int g = 0; g < NS; g++) {
        u64 s[25][8] = {{0}};
        V a[25], t[25];
        for (u32 c = 0, j = 8 * b; c < 8 && j < x->nc; c++, j++) {
            for (int i = 0; i < (g ? 25 : 20); i++) s[i][c] = get64(w, call_at(j) + (g ? 1600 * g - 320 : 0) + 64 * i);
            if (!g) s[16][c] ^= x->lane16[j], s[20][c] = x->lane20[j];
        }
        for (int i = 0; i < 25; i++) a[i] = vld(s[i]);
        for (int l = 0; l < NL; l++) {
            keccak_linear(t, a);
            if (lin)
                for (int i = 0; i < 25; i++)
                    vst(lin + l * stride + 1600 * g + 64 * i, _mm512_gf2p8affine_epi64_epi8(vq(0x8040201008040201ull),
                        _mm512_permutexvar_epi8(vld(idx), _mm512_maskz_mov_epi64(live, t[i])), 0));
            keccak_chi(a, t, RC[g * NL + l]);
        }
        for (int i = 0; i < 25; i++) vst(end[25 * g + i], a[i]);
    }
}
static Bits selected(const Index *x, u32 i, const u8 *w) {
    const Sel *s = &x->sel[i];
    Bits s0 = str_bits(slot(s->call, 0), 256, w, 0), r = s0;
    for (int k = 0; k < 4; k++)
        if (getbit(w, s->e[k])) r = bx(r, bx(s0, str_bits(slot(s->call, k + 1), 256, w, 0)));
    return r;
}
static int is_witness(const Index *x, const u8 *st, const u8 *w) {
    u64 bad = 0, end[25 * NS][8];
    for (u32 i = 0; i < x->nc + x->nlink; i++) {
        const Link *l = i < x->nc ? &x->out[i] : &x->link[i - x->nc];
        Bits left, right = l->right.kind == SEL ? selected(x, l->right.at, w) : str_bits(l->right, 256, w, st);
        if (i < x->nc) {
            if (i % 8 == 0) trace8(x, w, i / 8, 0, 0, end);
            for (int k = 0; k < M0 / 64; k++) bad |= end[k][i % 8] ^ get64(w, call_at(i) + 1280 + 64 * k);
            for (int k = 0; k < 4; k++) left.w[k] = end[M0 / 64 + k][i % 8];
        } else left = str_bits(l->left, 256, w, st);
        bad |= !bzero_(bx(left, right));
    }
    for (u32 i = 0; i < x->nsel; i++) {
        int n = 0;
        for (int k = 0; k < 4; k++) n += getbit(w, x->sel[i].e[k]);
        bad |= n > 1;
    }
    for (const Gate *g = x->gate; g < x->gate + x->ngate; g++)
        bad |= (str_bit(g->e, w, st) ^ str_bit(g->e2, w, st) ^ g->ec) &&
               !bzero_(bx(bx(str_bits(g->a, g->len, w, st), str_bits(g->a2, g->len, w, st)), str_bits(g->pub, g->len, w, st)));
    for (const Adder *a = x->add; a < x->add + x->nadd; a++) {
        u32 c = a->cin;
        for (u32 i = 0; i < a->n; i++) {
            u32 s = getbit(w, a->x + i) + adder_y(a, w, i) + c;
            bad |= (s & 1) ^ getbit(w, a->z + i), c = s >> 1;
        }
        bad |= c;
    }
    for (const Affine *a = x->aff; a < x->aff + x->naff; a++) {
        u32 s = a->c;
        for (u32 k = 0; k < a->n; k++) s ^= str_bit(a->term[k], w, st);
        bad |= s;
    }
    return !bad;
}
