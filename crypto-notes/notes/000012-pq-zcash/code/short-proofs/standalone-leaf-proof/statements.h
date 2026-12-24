// statements.h: the payment and the larger statements. Each builder writes the index, and with it
// a statement and a witness drawn from a test seed. The index does not depend on the seed.
#pragma once
#include "relation.h"

typedef struct { Index *x; u8 *st, *w; u64 seed; u32 ncalls; int trapdoor; } Build;
static const Str NONE = {ZERO, 0};
enum { VB = 53, EB = 32, WINDOW = 7 };   // bits of a sum of amounts, bits of a period, periods with an exclusion proof
// Tests break one rule of the payment at a time: LIE is 1 at the place numbered "lie", and the rest follows from it.
static long lie = -1, lies;
#define LIE ((u64)(lies++ == lie))
static u64 rnd64(Build *b) {   // SplitMix64
    u64 z = b->seed += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9, z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
static Bits rnd(Build *b) { return (Bits){{rnd64(b), rnd64(b), rnd64(b), rnd64(b)}}; }
static Bits num(u64 v) { return (Bits){{v}}; }
static Bits lying(Bits v) { return v.w[0] ^= LIE, v; }
static Str off(Str s, u32 d) { return (Str){s.kind, s.at + d}; }
static Str set(Build *b, Str s, Bits v, int n) { return putbits(s.kind == WIT ? b->w : b->st, s.at, v.w, n), s; }
static Bits get(Build *b, Str s, int n) { return str_bits(s, n, b->w, b->st); }
static Str aux(Build *b, Bits v, int n) { return b->x->aux += n, set(b, (Str){WIT, call_at(b->ncalls) + b->x->aux - n}, v, n); }
static Str pub(Build *b, Bits v, int bytes) { return b->x->stlen += bytes, set(b, (Str){PUB, 8 * (b->x->stlen - bytes)}, v, 8 * bytes); }
static void link_(Build *b, Str l, Str r) { b->x->link[b->x->nlink++] = (Link){l, r}; }
static void gate(Build *b, Str e, Str e2, int ec, Str a, Str a2, Str p, int len) { b->x->gate[b->x->ngate++] = (Gate){e, e2, ec, a, a2, p, len}; }
static void adder(Build *b, Str x, Str y, Str z, int n, int cin) { b->x->add[b->x->nadd++] = (Adder){x.at, y.at, z.at, n, n, cin, 0}; }
static void copy(Build *b, Str to, Str from) { link_(b, set(b, to, lying(get(b, from, 256)), 256), from); }
// A call with n slots in use. The others are linked to zero. Five slots make it SHAKE128, fewer SHAKE256.
static u32 call(Build *b, const char *tag, int n) {
    u32 j = b->x->nc++;
    u64 pad = (u64)tag[0] | tag[1] << 8 | tag[2] << 16 | 0x1full << 24 | 0x80ull << 56;
    if (n == 5) b->x->lane20[j] = pad; else b->x->lane16[j] = pad;
    for (int s = n; s < 5; s++) link_(b, set(b, slot(j, s), num(LIE), 256), NONE);
    return j;
}
static Bits run(Build *b, u32 j) {   // fills in the checkpoints of call j and returns its output
    u64 end[25 * NS][8], v[25];
    for (int g = 0; g < NS; g++) {
        trace8(b->x, b->w, j / 8, 0, 0, end);
        for (int i = 0; i < 25; i++) v[i] = end[25 * g + i][j % 8];
        if (g < NS - 1) putbits(b->w, call_at(j) + 1280 + 1600 * g, v, 1600);
    }
    return (Bits){{v[0], v[1], v[2], v[3]}};
}
static Str output(Build *b, u32 j, Str to) { return b->x->out[j].right = set(b, to, lying(run(b, j)), 256); }
static Str output_aux(Build *b, u32 j) { return output(b, j, aux(b, num(0), 256)); }
// The output of call j becomes a public string, unless the trapdoor bit s is set.
static void publish(Build *b, Str s, Str out) { gate(b, s, NONE, 1, out, NONE, pub(b, b->trapdoor ? rnd(b) : lying(get(b, out, 256)), 32), 256); }
// The output of call j is child p of a new node, whose other children are random.
static u32 parent(Build *b, u32 j, int p, const char *tag) {
    u32 up = call(b, tag, 5), i = b->x->nsel++;
    for (int s = 0; s < 5; s++) set(b, slot(up, s), s == p ? lying(run(b, j)) : rnd(b), 256);
    b->x->sel[i].call = up;
    for (int k = 0; k < 4; k++) b->x->sel[i].e[k] = aux(b, num(p == k + 1), 1).at;
    b->x->out[j].right = (Str){SEL, i};
    return up;
}
// Paths from calls j[0] and j[1] to one root. The root of input i is checked when the bit m[i] is set.
static void paths(Build *b, const u32 *j, int levels, const Str *m) {
    u32 top[2];
    Str root[2];
    for (int i = 0; i < 2; i++) {
        top[i] = j[i];
        for (int l = 0; l < levels; l++) top[i] = parent(b, top[i], rnd64(b) % 5, "nod");
        top[i] = parent(b, top[i], i, "top");
        for (int s = 2; s < 5 && i; s++) set(b, slot(top[1], s), get(b, slot(top[0], s), 256), 256);
    }
    set(b, slot(top[0], 1), get(b, slot(top[1], 1), 256), 256), set(b, slot(top[1], 0), get(b, slot(top[0], 0), 256), 256);
    u64 first = LIE;   // a lie here gives one input a root of its own
    if (first | LIE) set(b, slot(top[!first], 4), num(0), 256);
    for (int i = 0; i < 2; i++) root[i] = output_aux(b, top[i]);
    Str p = pub(b, b->trapdoor ? rnd(b) : lying(get(b, root[first], 256)), 32);
    for (int i = 0; i < 2; i++) gate(b, m[i], NONE, 0, root[i], NONE, p, 256);
}
// The nullifier of a note in a period: a key for the era (the period without its low 8 bits), then the period.
static u32 nullifier(Build *b, Str mk, Str era, Str period) {
    u32 k = call(b, "era", 2), n = call(b, "nul", 2);
    if (mk.at != slot(k, 0).at) copy(b, slot(k, 0), mk);
    copy(b, slot(k, 1), era), output(b, k, slot(n, 0)), copy(b, slot(n, 1), period);
    return n;
}
static void less(Build *b, Str x, Str z, int n) {   // x < z, through a free y with x + y + 1 = z
    Bits p = get(b, x, n), q = get(b, z, n), y;
    unsigned long long t;
    u8 c = 1;
    for (int i = 0; i < 4; i++) c = _subborrow_u64(c, q.w[i], p.w[i], &t), y.w[i] = t;
    adder(b, x, aux(b, y, n), z, n, 1);
}
// Slot 1 of a note's commitment holds 64 bits of amount and 192 of asset. Splits the amount by asset.
static void amount(Build *b, u32 cm, u64 v, int native, Str asset, Str *part) {
    Str s = slot(cm, 1), n = aux(b, num(native), 1);
    u64 w = v ^ LIE;
    set(b, s, num(w ^ LIE << 60), 64), set(b, off(s, 64), lying(native ? num(0) : get(b, asset, 192)), 192);
    for (int i = 51; i < 64; i++) b->x->aff[b->x->naff++] = (Affine){1, 0, 0, {off(s, i)}};
    gate(b, n, NONE, 0, off(s, 64), NONE, NONE, 192), gate(b, n, NONE, 1, off(s, 64), asset, NONE, 192);
    for (int a = 0; a < 2; a++) {
        part[a] = aux(b, num(native == !a ? v : LIE), VB);
        gate(b, n, NONE, a, part[a], s, NONE, VB), gate(b, n, NONE, !a, part[a], NONE, NONE, VB);
    }
}
static Str sum(Build *b, Str x, Str y) {
    Str z = aux(b, num(get(b, x, VB).w[0] + get(b, y, VB).w[0] + LIE), VB);
    return adder(b, x, y, z, VB, 0), z;
}
typedef struct { int levels, preimage, exclusion; } Shape;
static u32 payment_calls(Shape h) { return 21 + 2 * (h.levels + 1) + h.preimage + h.exclusion * 2 * (1 + WINDOW * 20); }
static void payment(Build *b, Shape h) {
    u64 e = 1000 + rnd64(b) % 100000, v[4] = {rnd64(b) >> 14, rnd64(b) >> 14}, cut[2] = {1000, 7};
    v[0] |= LIE << 51;
    Str s = aux(b, num(b->trapdoor), 1), m[2], mk[2], ak[2], nf0 = NONE, part[4][2], born[2];
    Str digest = pub(b, rnd(b), 32), per[2][2];
    u32 leaf[2], psi[2];
    for (int k = 0; k < 2; k++) per[k][0] = pub(b, num((e + k) >> 8), 32), per[k][1] = pub(b, num(e + k), 32);
    u32 t = call(b, "trp", 4), as = call(b, "ast", 2);                 // the trapdoor and the second asset
    for (int k = 0; k < 4; k++) set(b, slot(t, k), rnd(b), 256);
    gate(b, s, NONE, 0, output_aux(b, t), NONE, NONE, 256);
    set(b, slot(as, 0), rnd(b), 192), set(b, slot(as, 1), rnd(b), 256);
    gate(b, NONE, NONE, 1, set(b, off(slot(as, 0), 192), num(LIE), 64), NONE, NONE, 64);
    publish(b, s, output_aux(b, as));
    for (int i = 0; i < 2; i++) psi[i] = call(b, i ? "ps1" : "ps0", 2);
    for (int i = 0; i < 2; i++) {                                      // inputs: one of each asset
        u32 pk = call(b, "adr", 3), cm = call(b, "com", 4), k = call(b, "key", 2);
        for (int j = 0; j < 3; j++) set(b, slot(pk, j), rnd(b), 256);   // ak, nk, diversifier
        ak[i] = slot(pk, 0);
        if (h.preimage) {
            u32 a = call(b, "ask", 1);
            set(b, slot(a, 0), rnd(b), 256), output(b, a, ak[i]);
        }
        output(b, pk, slot(cm, 0)), amount(b, cm, v[i], !i, slot(as, 0), part[i]);
        set(b, slot(cm, 2), rnd(b), 256), set(b, slot(cm, 3), rnd(b), 256);
        copy(b, slot(k, 0), slot(pk, 1)), copy(b, slot(k, 1), slot(cm, 2));
        u32 era = b->x->nc;                                            // the next call takes the note's key in slot 0
        mk[i] = output(b, k, slot(era, 0));
        for (int p = 0; p < 2; p++) {
            u32 n = nullifier(b, mk[i], per[p][0], per[p][1]);
            Str o = i + p ? output_aux(b, n) : (nf0 = output(b, n, slot(psi[0], 0)));
            publish(b, s, o);
        }
        m[i] = aux(b, num(!b->trapdoor && !LIE), 1);                   // a dummy has m = 0 and no amount
        gate(b, m[i], s, 1, slot(cm, 1), NONE, NONE, 64);
        leaf[i] = cm;
        if (h.exclusion) {                                             // the tree also holds the period of birth
            leaf[i] = call(b, "lef", 2), output(b, cm, slot(leaf[i], 0));
            u64 early = LIE, both = LIE;
            born[i] = set(b, slot(leaf[i], 1), num((e - WINDOW - early - both) | LIE << EB), 256);
            gate(b, NONE, NONE, 1, off(born[i], EB), NONE, NONE, 256 - EB);
            Str first = aux(b, num(e - WINDOW - 1 - both), EB);
            gate(b, m[i], NONE, 0, first, NONE, pub(b, num(e - WINDOW - 1), EB / 8), EB), less(b, first, born[i], EB);
        }
    }
    paths(b, leaf, h.levels, m);
    copy(b, slot(psi[1], 0), nf0);
    for (int i = 0; i < 2; i++) {                                      // outputs
        u32 cm = call(b, "com", 4);
        set(b, slot(psi[i], 1), rnd(b), 256), output(b, psi[i], slot(cm, 2));
        set(b, slot(cm, 0), rnd(b), 256), set(b, slot(cm, 3), rnd(b), 256);
        amount(b, cm, v[i] - cut[i], !i, slot(as, 0), part[2 + i]);
        publish(b, s, output_aux(b, cm));
    }
    for (int a = 0; a < 2; a++) {                                      // balance, with a public fee and a public burn
        Str fee = aux(b, num(0), VB), shown = pub(b, num(0), 8);
        gate(b, s, NONE, 1, fee, NONE, shown, VB);
        Str in = sum(b, part[0][a], part[1][a]), out = sum(b, part[2][a], part[3][a]);
        set(b, fee, lying(num(get(b, in, VB).w[0] - get(b, out, VB).w[0])), VB), set(b, shown, lying(get(b, fee, VB)), 64);
        adder(b, out, fee, in, VB, 0);
    }
    if (!h.preimage) {                                                 // binds the keys that must authorize
        u32 a = call(b, "aut", 4);
        copy(b, slot(a, 0), ak[0]), copy(b, slot(a, 1), ak[1]), set(b, slot(a, 2), rnd(b), 256), copy(b, slot(a, 3), digest);
        publish(b, s, output_aux(b, a));
    }
    for (int p = 1; h.exclusion && p <= WINDOW; p++) {                 // lo < nullifier < hi in the tree of period e - p
        Str era = pub(b, num((e - p) >> 8), 32), period = pub(b, num(e - p), 32), on[2];
        for (int i = 0; i < 2; i++) {
            Str nf = output_aux(b, nullifier(b, mk[i], era, period));
            Bits lo = get(b, nf, 256), hi = lo;
            if (!LIE) lo.w[0] = 0;
            if (!LIE) hi.w[0] = ~0ull;
            leaf[i] = call(b, "gap", 2);
            less(b, set(b, slot(leaf[i], 0), lo, 256), nf, 256), less(b, nf, set(b, slot(leaf[i], 1), hi, 256), 256);
            u64 l0 = LIE, l1 = LIE, l2 = LIE;
            on[i] = aux(b, num(get(b, m[i], 1).w[0] && !(l0 | l1 | l2)), 1);   // off only if the note was born later
            Str x = aux(b, num(l1 | l2 ? e - p : 0), EB), z = aux(b, num(l0 | l2 ? e - WINDOW : l1 ? e : 1), EB);
            gate(b, on[i], m[i], 0, x, NONE, period, EB), gate(b, on[i], m[i], 0, z, born[i], NONE, EB), less(b, x, z, EB);
        }
        paths(b, leaf, 16, on);
    }
}
static void hash_chain(Build *b) {   // each output is the first slot of the next call, and the last is public
    for (u32 j = 0; j < b->ncalls; j++) {
        call(b, "chn", 5);
        for (int s = !!j; s < 5; s++) set(b, slot(j, s), rnd(b), 256);
        output(b, j, j + 1 < b->ncalls ? slot(j + 1, 0) : pub(b, num(0), 32));
    }
}
static void number_equations(Index *x) {   // selections in the order of their links, then the single equations
    Sel *s = malloc(sizeof x->sel);
    u32 n = 0, eq = 0;
    for (u32 j = 0; j < x->nc; j++)
        if (x->out[j].right.kind == SEL) s[n] = x->sel[x->out[j].right.at], s[n].eq = eq, eq += 6, x->out[j].right.at = n++;
    memcpy(x->sel, s, n * sizeof *s), free(s);
    for (u32 i = 0; i < x->nadd; eq += x->add[i++].n + 1) x->add[i].eq = eq;
    for (u32 i = 0; i < x->naff; i++) x->aff[i].eq = eq++;
    x->nsingle = eq;
}
// Builds the statement of this parameter set. st and w must be zero. With "trapdoor", the public outputs are
// random, and the witness meets every equation but gate 0, which asks for a preimage of zero.
static void build(Index *x, u8 *st, u8 *w, u64 seed, int trapdoor) {
    Shape h = SHAPE;
    Build b = {x, st, w, seed, CHAIN ? CHAIN : payment_calls(h), trapdoor};
    memset(x, 0, sizeof *x), lies = 0;
    strcpy(x->context, CHAIN ? "hash chain" : "payment");
    if (CHAIN) hash_chain(&b); else payment(&b, h);
    if (x->nc != b.ncalls) abort();
    number_equations(x);
}
