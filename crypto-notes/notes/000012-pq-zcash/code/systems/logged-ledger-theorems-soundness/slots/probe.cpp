// probe.cpp: the merge library of the chain, with entry points that expose one slot to slots.py.
// A child (record and body) is laid into slot 0 of a merge proof. The caller chooses every coin of the slot's equations.
#include "library.cpp"
#define EXPORT extern "C" __attribute__((visibility("default")))

static NT *NODE;
static Rec *CHILD;
static Body *BODY;
static C2 COINS;
std::vector<std::pair<int, K>> DEFECTS;      // filled by Check of a merge proof (see build.sh)

// Lays out a child under a merge proof of type node. Returns the child's own Check, or -1 if the body does not parse.
EXPORT int slot_open(int node, void *rec, const u8 *body, size_t n, const u8 *approval, size_t na) {
    prep();
    NODE = (NT *)TY[node], CHILD = rec ? (Rec *)rec : &VO->r;
    DEFECTS.clear();
    static Body none;
    int mask = open_(CHILD, {body, n, approval, na}, 0, &BODY);
    if (!BODY) BODY = &none;
    return mask;
}
EXPORT int slot_defects(int *mask, u8 *value) {
    for (size_t i = 0; i < DEFECTS.size(); i++) mask[i] = DEFECTS[i].first, memcpy(value + 16 * i, &DEFECTS[i].second, 16);
    return DEFECTS.size();
}
// sizes: j, calls of the child, wide rows; cell: the cell of each call
EXPORT void slot_layout(int *sizes, short *cell) {
    Lay *L = CHILD->ty->get(NODE->G, CHILD);
    sizes[0] = NODE->G, sizes[1] = CHILD->ty->nc, sizes[2] = NODE->W;
    memcpy(cell, L->m, 2 * CHILD->ty->nc);
}
// The cells of a type's calls in a slot of another size
EXPORT int type_cells(int type, int j, short *cell) { return memcpy(cell, TY[type]->get(j, 0)->m, 2 * TY[type]->nc), TY[type]->nc; }
EXPORT u64 *slot_inputs() { return (u64 *)BODY->In; }      // 25 lanes a call, in the child's order; may be overwritten
// Rows from the inputs, and the wide row as the prover fills it (out: 1,664 elements)
EXPORT void slot_fill(K *wide) {
    const Rec *ch[4] = {CHILD, &VO->r, &VO->r, &VO->r};
    Body none = {};
    const Body *cb[4] = {BODY, &none, &none, &none};
    WRE = 0, witness(*NODE, ch, cb);
    for (int l = 0; l < 26; l++) kv2aos(WV[0][0] + l, wide + 64 * l);
}
EXPORT void slot_wide(const K *wide) {
    NT &T = *NODE;
    for (int l = 0; l < 26; l++) aos2kv(wide + 64 * l, WV[0][0] + l);
    for (int w = 0; w < 2; w++) for (int l = 0; l < 26; l++) for (int o = 0; o < 8; o++) PLp(4 * T.G + w, l)[o] = WV[0][0][l].p[8 * w + o];
}
// coins: wa, wb, uz, UF (2 x 64), lq, then 896 scalars
EXPORT void slot_coins(const K *c) {
    memset((void *)&COINS, 0, sizeof COINS);
    aos2kv(c, &COINS.wa), aos2kv(c + 64, &COINS.wb), aos2kv(c + 128, &COINS.uz), aos2kv(c + 192, COINS.UF), aos2kv(c + 256, COINS.UF + 1), aos2kv(c + 320, &COINS.lq);
    memcpy(COINS.s, c + 384, 16 * 896);
}
// The sum of the slot's weighted equations on the present rows, as the prover's first sumcheck message gives it
EXPORT void slot_sum(K *out) {
    alignas(64) K g[64], P[320];
    kv2aos(&COINS.wb, g);
    for (int l = 0; l < 26; l++) sex(g[32 + l], ULs + l);
    SP->run(&COINS, CHILD, NODE->G);
    p1(*NODE, &COINS, *SP, 0, 0, P);
    *out = P[63];
}
// The gate weights on inputs and outputs of calls: 72 for each cell and side
static void tables(std::vector<K> &t) {
    int G = NODE->G;
    SP->run(&COINS, CHILD, G);
    t.assign(64 * G * 144 + 64, K0);
    for (int c = 0; c < 64 * G; c++) for (int io = 0; io < 2; io++) {
        K *o = &t[144 * c + 72 * io];
        int k = 2 * (c >> 6) + io;
        if (SP->TU[k]) kv2aos((KV *)(SP->TR + 64 * k + (c & 63)), o);
        memcpy(o + 64, SP->ts(c, io), 128);
    }
}
// The weights that the cell (a, j) brings: those at wa = e_a, wb = e_j less those at wa = wb = 0. Entries: place 144 cell + 72 side + gate
EXPORT int slot_local(int a, int j, int *place, K *weight) {
    static std::vector<K> base, t;
    static Rec *who;
    k0(&COINS.wa), k0(&COINS.wb);
    if (a < 0 || who != CHILD) tables(base), who = CHILD;
    if (a < 0) return 0;
    kset(&COINS.wa, a, K1), kset(&COINS.wb, j < 32 ? j : j + 26, K1);
    tables(t);
    int n = 0;
    for (size_t i = 0; i + 64 < t.size(); i++) if (!kz(kx(t[i], base[i]))) place[n] = i, _mm_storeu_si128(weight + n++, kx(t[i], base[i]));
    return n;
}
// The weights of all rows of strip a, as round 2 folds them: for each row 4 vectors on gates 0-143 and one of scalars
EXPORT void slot_rows(int a, K *out) {
    NT &T = *NODE;
    static NRec r;
    k0(&r.LA), kset(&r.LA, a, K1);
    for (int i = 0; i < 64; i++) sex(i == a ? K1 : K0, LE + i);
    SP->run(&COINS, CHILD, T.G);
    for (int i = 0; i < (T.G + 3) / 4 * 64; i++) aos2kv(SP->TS[i], (KV *)SP->TS[i]);
    static KV *fs = (KV *)big(90 * 1024);
    FS = fs, FR = 0, fold1(T, &r, &COINS, *SP, 0, AL[0]);
    for (int b = 0; b < 4 * T.G; b++) for (int i = 0; i < 5; i++) kv2aos(AL[0][b] + i, out + 64 * (5 * b + i));
}
// Gates 0-241 on a row of 1,664 elements
EXPORT void gate_values(const K *row, K *out) {
    static KV v[26], s[4];
    for (int l = 0; l < 26; l++) aos2kv(row + 64 * l, v + l);
    sym(v, s), s2a(s, out), memcpy(out + PX_, GX, 16 * NX);
}
// The four bit rows of call number i, 26 lanes each
EXPORT void call_rows(int i, u64 *out) {
    int c = CHILD->ty->get(NODE->G, CHILD)->m[i], a = c & 63;
    for (int s = 0; s < 4; s++) for (int l = 0; l < 26; l++) {
        u64 x = 0;
        for (int z = 0; z < 64; z++) x |= (u64)(((u8 *)(PLp(4 * (c >> 6) + s, l) + (a >> 3)))[z] >> (a & 7) & 1) << z;
        out[26 * s + l] = x;
    }
}
// The value of committed polynomial number k at point x, from a fresh commitment, and the bit rows that it packs
EXPORT int packing(int k, int x, u64 *rows) {
    NT &T = *NODE;
    tof(T), commit(T, 0);
    int b = k >> 6, z = k & 63, n = 16 * T.mu;
    for (int g = 0; g < n; g++) for (int l = 0; l < 26; l++) {
        int row = (16 * b + (z >> 2)) * T.mu + g % T.mu, strip = 16 * (z & 3) + g / T.mu;
        u64 y = 0;
        for (int e = 0; e < 64 && row < T.NG; e++) y |= (u64)(((u8 *)(PLp(row, l) + (strip >> 3)))[e] >> (strip & 7) & 1) << e;
        rows[26 * g + l] = y;
    }
    const u8 *c = (u8 *)(CW0 + ((long)b * 2048 * T.mu + x) * 2);
    return c[z] | c[64 + z] << 8;
}
