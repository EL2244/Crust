// The package of a cell in row form: the cell proof, two key proofs, the calls of the nullifiers and the copy of the
// link before. The wallet proofs compute in a tower basis of K; what crosses to the front end goes through the map
// between the two bases. With -DVALUE, the package of a value proof (Appendix K of the sealed-cell design): one proof,
// and the gate tie beside the calls of the nullifiers.
#ifdef VALUE
#include "value.h"
typedef ValueSystem Proofs;
enum { NULLIFIER_TAG = V_NULLIFIER, TIES = 3 };
static Slot32 name_of(const Word *t, const u8 *after) {
    Slot32 anchor;
    memcpy(anchor.data(), after, 32);
    return table_name(t, anchor);
}
#else
#include "cell.h"
typedef Systems Proofs;
enum { NULLIFIER_TAG = C_NULLIFIER, TIES = 2 };
static Slot32 name_of(const Word *t, const u8 *) {
    Slot32 s;
    memcpy(s.data(), Blake("end-to-end ledger: table").head(t, 64 * ROOTS).b, 32);
    return s;
}
#endif
#include "package.h"
typedef Proofs::Statement Statement;
static Proofs *Y;
static Package P;
static LinearMap to_k, from_k;
static K basis_k[128], inverse_k[128];
static LeafCalls *at[3];
static int nf_call, cp_call;
static Slot32 table_id;
static std::vector<Fix> fixes;
static std::vector<u8> chained;
// Column q starts at q stride, with its mask and position after the rows. Runs of powers start at multiples of 32, so
// that a validator folds them by blocks.
struct Parts {
    int stride, gamma[32], message, p, port, read, second, path, one, length, n;
    std::vector<Weights::PortRun> ports;
} parts[3];
struct Coins {
    K lambda[32], b[32], theta, a[320], n[4], gate[32];
} coin[3]; // gate: eg times the gate's basis element
struct Handle {
    struct One {
        LeafCoins c;
        K kappa[2], gamma[32], pub, port[16];
        ColumnWeights w;
    } leaf[NTY];
    Statement x;
    u8 head[sizeof(Statement) + 32];
};
static Proofs::Record scratch[NTY];
static K map1(const K *t, K a) {
    K r = K0;
    for (int h = 0; h < 2; h++)
        for (u64 m = a[h]; m; m &= m - 1) r ^= t[64 * h + __builtin_ctzll(m)];
    return r;
}
static void emit(const KV *v, int n, K *o) {
    for (int i = 0; i < n; i += 64) {
        KV t;
        to_k.apply(v + i / 64, &t);
        from_kv(&t, std::min(64, n - i), o + i);
    }
}
static void fix(int sa, int a, int sb, int b, int len, const void *c = 0, int rec = -1) {
    for (int i = 0; i < len; i += 16) {
        Fix f{sa, a + i, sb, b < 0 ? -1 : b + i, std::min(16, len - i), rec < 0 ? -1 : rec + i};
        if (c) memcpy(f.c, (const u8 *)c + i, f.len);
        fixes.push_back(f);
    }
}
static void lane(int call, u64 v) { fix(ABS, 136 * call + 128, 0, -1, 8, &v); }
static void string(const StringShape &f, int c) {
    int n = f.calls();
    for (int k = 1; k < n; k++) chained[c + k] = 1;
    if (f.aligned) {
        for (int k = 0; k < n - 1; k++) lane(c + k, 0);
        fix(ABS, 136 * (c + n - 1) + f.bytes - 128 * (n - 1), 0, -1, 128 * n - f.bytes);
    } else
        fix(ABS, 136 * c + f.bytes, 0, -1, 136 * n - 8 - f.bytes);
    lane(c + n - 1, pad_lane(f.tag));
}
static int slot_at(int i, int u) { return 136 * (at[i]->top + u / 2) + 64 * (u & 1); } // word u of the top
const Package *pk_init(int set, const u8 *table, const K *images, const K *inverse) {
    leaf_kernels_init();
    static Proofs y(set);
    Y = &y;
    static Word t[ROOTS];
    memcpy(t, table, sizeof t);
    y.cell.set_table(t);
    table_id = name_of(t, table + sizeof t);
    memcpy(basis_k, images, 2048);
    memcpy(inverse_k, inverse, 2048);
    to_k.set(images);
    int c = 0;
    for (int i = 0; i < NTY; i++) at[i] = new LeafCalls(y.of(i).s, c), c = at[i]->end;
    nf_call = c;
    cp_call = c + TIES;
    P.calls = cp_call + 1;
    chained.assign(P.calls, 0);
    for (int i = 0; i < NTY; i++) {
        const RowSystem &r = y.of(i);
        const RowShape &s = r.s;
        const LeafCalls &a = *at[i];
        Parts &p = parts[i];
        for (int q = 0; q < s.t; q++) {
            string(s.column(), a.at[q]);
            for (int d = 0; d < s.depth(q); d++) lane(a.at[q] + s.column().calls() + d, pad_lane(T_LEAF_NODE));
        }
        string(s.top(), a.top);
        for (int m = 0; m < 3; m++) string(s.message(m), a.message[m]);
        for (int k = 0, o = y.stub[i]; k < 4; o += s.digest[k++]) {
            int x = 136 * (a.chain + k);
            u64 w = chain_lane(0);
            if (k)
                fix(ABS, x, OUT_, 200 * (a.chain + k - 1), 64);
            else
                fix(ABS, x + 32, 0, -1, 32, r.id.b);
            fix(ABS, x + 64, OUT_, 200 * ((k < 3 ? a.message[k] : a.chain) - 1), 64);
            fix(ABS, x + 134, 0, -1, 2, (u8 *)&w + 6);
            fix(OUT_, 200 * (a.chain + k), 0, -1, s.digest[k], 0, o);
        }
        if (i) {
            fix(ABS, slot_at(i, 0), ABS, slot_at(0, PORT_RK + i - 1), 64);
            for (int h = 0; h < 4; h++) p.ports.push_back({0, 128 * h, 128, K0, K0});
        } // T2
        else
            for (auto &[e, h] : y.cell.port_terms) p.ports.push_back({h.call, h.lo, h.n, K0, K1});
        p.n = s.z_len() / s.step;
        p.length = std::max(s.g_len(), s.z_len());
        for (p.stride = 64; p.stride < s.rows + 2;) p.stride *= 2;
        int e = s.t * p.stride, gap = (s.rows + 33) & ~31;
        for (size_t g = 0; g < r.read.size(); g++)
            if (g < s.t && gap + p.n <= p.stride)
                p.gamma[g] = g * p.stride + gap;
            else
                p.gamma[g] = e, e += p.n;
        p.message = e;
        p.p = e += p.length;
        p.read = e += 2 * s.m;
        p.second = e += p.n;
        p.port = e += p.n;
        for (auto &h : p.ports) e += is0(h.v) ? 1 : h.n;
        p.path = e;
        p.one = (p.path + 3 * (s.steps(s.t) + s.t)) | 127;
        P.ne[i] = p.one + 1;
        P.ng[i] = s.gates;
        P.ncoin[i] = 2 * s.t + 5 + s.steps(s.t) + s.t;
    }
    for (int j = 0; j < 2; j++) {
        int x = 136 * (nf_call + j);
        fix(ABS, x, ABS, slot_at(0, PORT_NF + j), 64);
        fix(ABS, x + 64, 0, -1, 64);
        lane(nf_call + j, lane16(NULLIFIER_TAG));
        fix(OUT_, 200 * (nf_call + j), 0, -1, 32, 0, offsetof(Statement, nf) + 32 * j);
    } // T1
#ifdef VALUE
    for (int j = 0; j < 2; j++)
        fix(ABS, 136 * (nf_call + 2) + 64 * j, ABS, slot_at(0, PORT_GATE + j), 64); // the gate tie
    lane(nf_call + 2, lane16(V_GATES, GATES_WORD));
    fix(OUT_, 200 * (nf_call + 2), 0, -1, 32, 0, offsetof(Statement, fg));
#endif
    fix(ABS, 136 * cp_call + 64, 0, -1, 64);
    lane(cp_call, lane16(31));
    for (int k = 0; k < P.calls; k++) fix(IN_, 200 * k + 136, OUT_, chained[k] ? 200 * (k - 1) + 136 : -1, 64);
    P.nrec = y.record;
    P.nbody = y.body;
    P.nfix = fixes.size();
    P.fix = fixes.data();
    P.chained = chained.data();
    P.lk_in = slot_at(0, PORT_IN);
    P.lk_out = slot_at(0, PORT_OUT);
    P.cp = 136 * cp_call;
    u8 b[64];
    memcpy(b, y.cell.id.b, 32);
    memcpy(b + 32, y.of(NTY - 1).id.b, 32);
    memcpy(P.id, Blake("short block proof: package").head(b, 64).b, 32);
    return &P;
}
void *pk_new() { return new (alloc<Handle>(1)) Handle(); }
static void expand(Handle &h, int i) {
    LeafRecord &r = scratch[i];
    auto &o = h.leaf[i];
    Y->of(i).expand(r);
    memcpy(o.gamma, r.gamma_c, sizeof o.gamma);
    o.pub = r.weights.pub;
    for (size_t k = 0; k < r.weights.ports.size(); k++) o.port[k] = r.weights.ports[k].c;
}
int pk_derive(void *h_, const u8 *rec, Place *pl, int prover) {
    Handle &h = *(Handle *)h_;
    memcpy(&h.x, rec, sizeof h.x);
    memcpy(h.head, rec, sizeof h.head);
    if (!h.x.sane() || h.x.table != table_id || !Y->read(rec, scratch[0])) return 0;
    Bytes all(rec, rec + P.nrec);
    for (int i = 0; i < NTY; i++) {
        LeafRecord &r = scratch[i];
        const RowSystem &y = Y->of(i);
        auto &o = h.leaf[i];
#ifndef VALUE
        if (i) r.x.assign(h.x.sighash.begin(), h.x.sighash.end());
#endif

        memset(r.d, 0, sizeof r.d);
        for (int k = 0, a = Y->stub[i]; k < 4; a += y.s.digest[k++]) memcpy(r.d[k], rec + a, y.s.digest[k]);
        if (!y.derive(r)) return 0;
        o.c = r;
        o.kappa[0] = r.kappa;
        o.kappa[1] = sq(r.kappa);
        if (prover) expand(h, i), o.w.compute(r);
        all.insert(all.end(), r.link[3].b, r.link[3].b + 32);
    }
    static const Blake g("short block proof: record");
    memcpy(pl->name, g.head(all.data(), all.size()).b, 32);
    pl->index = h.x.index;
    pl->cells = h.x.cells;
    memset(pl->version, 0, 64);
#ifndef VALUE
    memcpy(pl->version, &h.x.cells, 28);
    memcpy(pl->version + 28, h.x.sighash.data(), 32); // cells, height, fee, pv
#endif
    memcpy(pl->start, h.x.end(true).data(), 64);
    memcpy(pl->end, h.x.end(false).data(), 64);
    return 1;
}
int pk_drop;
const u8 *pk_keys;
// follows pk_derive of the same record
int pk_check(void *h_, const u8 *body, u64 *in) {
    Handle &h = *(Handle *)h_;
    static LeafBody b[3];
    State *s = (State *)in;
    int bad = 0;
    for (int i = 0; i < NTY; i++) {
        leaf_unwire(scratch[i], body, i ? (pk_keys ? pk_keys : b[0].ports() + 64 * PORT_RK) + 64 * (i - 1) : 0, b[i]);
        body += leaf_wire_size(Y->of(i).s, !i);
        bad |= leaf_check(scratch[i], b[i], s + at[i]->column, &h.leaf[i].w) << 8 * i;
    }
    s[cp_call] = {};
    s[cp_call].lane[16] = lane16(31);
#ifdef VALUE
    {
        State &x = s[nf_call + 2];
        x = {};
        x.lane[16] = lane16(V_GATES, GATES_WORD);
        memcpy(x.lane, b[0].ports() + 64 * PORT_GATE, 128);
        State o = x;
        kp(o.lane);
        if (memcmp(o.lane, h.x.fg.data(), 32)) bad |= 1 << 25;
    }
#endif
    for (int j = 0; j < 2; j++) {
        State &x = s[nf_call + j];
        x = {};
        x.lane[16] = lane16(NULLIFIER_TAG);
        memcpy(x.lane, b[0].ports() + 64 * (PORT_NF + j), 64);
        State o = x;
        kp(o.lane);
        if (memcmp(o.lane, h.x.nf[j].data(), 32)) bad |= 1 << 24;
    }
    return bad;
}
void pk_body(const u8 *abs, void *h_, u8 *body) {
    Handle &h = *(Handle *)h_;
    for (int i = 0; i < NTY; i++) {
        const RowShape &s = Y->of(i).s;
        const LeafCalls &a = *at[i];
        LeafBody b;
        b.size(s);
        LeafRecord &r = scratch[i];
        (LeafCoins &)r = h.leaf[i].c;
        memcpy(b.first, abs + 136 * a.chain, 32);
        for (int k = 0; k < 4; k++) b.nonce[k] = 0, memcpy(b.nonce + k, abs + 136 * (a.chain + k) + 128, 6);
        for (int u = 0; u < s.ports + 2 * s.t; u++) memcpy(&b.top[64 * u], abs + slot_at(i, u), 64);
        for (int m = 0; m < 3; m++) memcpy(b.message[m].data(), abs + 136 * a.message[m], s.message(m).bytes);
        for (int q = 0; q < s.t; q++) {
            memcpy(&b.columns[q * s.column().bytes], abs + 136 * a.at[q], s.column().bytes);
            for (int d = 0; d < s.depth(q); d++)
                memcpy(&b.siblings[64 * (s.steps(q) + d)],
                       abs + 136 * (a.at[q] + s.column().calls() + d) + 64 * !(r.pos[q] >> d & 1), 64);
        }
        Bytes w = leaf_wire(r, b, !i);
        memcpy(body, w.data(), w.size());
        body += w.size();
    }
}
void pk_coins(int k, const K *c) {
    const RowShape &s = Y->of(k).s;
    Coins &o = coin[k];
    for (int q = 0; q < s.t; q++) o.lambda[q] = map1(inverse_k, *c++), o.b[q] = map1(inverse_k, *c++);
    o.theta = map1(inverse_k, *c++);
    memcpy(o.n, c, 64);
    c += 4;
    for (int i = 0; i < s.steps(s.t) + s.t; i++) o.a[i] = c[i];
    if (pk_drop & 1) memset(o.lambda, 0, sizeof o.lambda);
    if (pk_drop & 2) o.theta = K0;
    if (pk_drop & 4) memset(o.a, 0, sizeof o.a);
}
void pk_omega(int k, void *h_, K *om) {
    auto &o = ((Handle *)h_)->leaf[k];
    K w[2];
    for (int i = 0; i < 2; i++) w[i] = map1(basis_k, mul(coin[k].theta, o.kappa[i]));
    for (auto &g : Y->of(k).gates) *om++ = w[g.pack];
}
void pk_products(int k, void *h_, const u8 *abs, K *om, K *a, K *b) {
    auto &o = ((Handle *)h_)->leaf[k];
    const RowSystem &y = Y->of(k);
    const u16 *z = (const u16 *)(abs + 136 * at[k]->message[2]);
    K c1[32], c2[32], t[128] = {};
    y.components(z, o.c.theta[0], c1);
    y.components(z + y.s.z_len(), o.c.theta[1], c2);
    int n = y.s.gates;
    for (int g = 0; g < n; g++) t[g] = mul(beta(y.gates[g].place), c1[y.gates[g].a]), t[32 + g] = c2[y.gates[g].b];
    KV x;
    aos2kv(t, &x);
    emit(&x, 64, t + 64);
    memcpy(a, t + 64, 16 * n);
    memcpy(b, t + 96, 16 * n);
    pk_omega(k, h_, om);
}
int pk_views(int k, const K *eg, Run *r) {
    const RowSystem &y = Y->of(k);
    const RowShape &s = y.s;
    const LeafCalls &a = *at[k];
    const Parts &p = parts[k];
    Run *o = r;
    static K unit[8][8], trace[16], coordinate[3][16][16], second[3][32];
    for (int g = 0; g < s.gates; g++) coin[k].gate[g] = mul(map1(inverse_k, eg[g]), beta(y.gates[g].place));
    memset(second[k], 0, 512);
    for (int b = 0; b < 16; b++) {
        if (b < 8) unit[b][b] = K1;
        trace[b] = k64(TRACE[1 << b]);
        for (int u = 0; u < 16; u++) coordinate[k][u][b] = k64(TRACE[b16(1 << b, y.dual[u])]);
        for (int g = 0; g < s.gates; g++)
            if (!is0(coordinate[k][y.gates[g].b & 15][b])) second[k][(y.gates[g].b & 16) + b] ^= eg[g];
    }
    for (int q = 0; q < s.t; q++) {
        int x = 136 * a.at[q] + 2 * SALT_SYMBOLS, e = q * p.stride;
        *o++ = {ABS, x, 2, s.rows, 2, e, 1, basis_k};
        *o++ = {ABS, x + 2 * s.rows, 0, 1, 8, e + s.rows, 1, basis_k};
        *o++ = {ABS, x + 2 * s.rows + 8, 0, 1, 2, e + s.rows + 1, 1, basis_k};
    }
    int z = 136 * a.message[2], len = 2 * s.z_len();
    for (int i = 0; i < 3; i++) *o++ = {ABS, z + len * i, 2, s.z_len(), 2, p.message, 1, basis_k + 64 + 16 * i, i > 0};
    *o++ = {ABS, 136 * a.message[0], 8, s.g_len(), 8, p.message, 1, basis_k, 1};
    assert(s.g_len() <= s.z_len());
    *o++ = {ABS, 136 * a.message[1], 16, s.m - 1, 16, p.p, 1, basis_k};
    *o++ = {ABS, 136 * a.message[1] + 16 * (s.m - 1), 16, s.m, 16, p.p + s.m, 1, basis_k};
    int e = p.port;
    for (auto &h : p.ports) {
        int x = slot_at(k, h.port) + h.from / 8;
        if (is0(h.v))
            *o++ = {ABS, x, 0, 1, 16, e++, 1, basis_k};
        else {
            for (int b = 0; b < 8; b++) *o++ = {ABS, x, 1, h.n / 8, 1, e + b, 8, unit[b]};
            e += h.n;
        }
    }
    *o++ = {ABS, z + 2 * len + 2 * (s.step - 1), 2 * s.step, p.n, 2, p.read, 1, trace};
    for (size_t i = 0; i < y.read.size(); i++)
        *o++ = {ABS, z + 2 * (y.read[i] >> 4), 2 * s.step, p.n, 2, p.gamma[i], 1, coordinate[k][y.read[i] & 15]};
    *o++ = {ABS, z + len, 2 * s.step, p.n, 2 * s.step, p.second, 1, second[k]};
    e = p.path;
    for (int q = 0; q < s.t; q++) {
        int c = a.at[q] + s.column().calls(), d = s.depth(q);
        *o++ = {OUT_, 200 * (c - 1), 200, d + 1, -64, e, 3, coin[k].n};
        for (int h = 0; h < 2; h++)
            *o++ = {ABS, 136 * c + 64 * h, 136, d, -64, e + 1 + h, 3, coin[k].n},
            *o++ = {ABS, slot_at(k, s.ports + 2 * q + h), 0, 1, -64, e + 3 * d + 1 + h, 1, coin[k].n};
        e += 3 * d + 3;
    }
    return o - r;
}
extern "C" {
K k_mul(K, K);
void k_powers(K x, int n, K *o), k_scale(const K *x, K c, int n, K *o);
} // in the front end's basis; n is a multiple of 32
void pk_weights(int k, void *h_, K s0_, K s1, K s2, int use_om, K *W) {
    auto &o = ((Handle *)h_)->leaf[k];
    const RowSystem &y = Y->of(k);
    const RowShape &s = y.s;
    const Parts &p = parts[k];
    const Coins &c = coin[k];
    const LeafCoins &r = o.c;
    K s0 = map1(inverse_k, s0_), sum = mul(s0, c.theta), one = mul(sum, o.pub), small[128] = {};
    s1 = map1(inverse_k, s1);
    s2 = map1(inverse_k, s2);
    KV x[12], t;
    int nv = (p.length + 63) / 64;
    for (int v = 0; v < nv; v++) k0(x + v);
    for (int q = 0; q < s.t; q++) {
        K l = small[q] = mul(s0, c.lambda[q]);
        SE e;
        sex(l, &e);
        for (int v = 0; v < o.w.per; v++)
            kse(o.w.w + o.w.per * q + v, &e, &t), emit(&t, std::min(64, s.rows - 64 * v), W + q * p.stride + 64 * v);
        const V(*xp)[2] = o.w.at->p[q];
        kb(l, &t);
        for (int v = 0; v < nv; v++) mul_symbols(&t, xp[v][0], xp[v][1], x + v);
        small[32 + q] = mul(s0, c.b[q]);
        one ^= kb16(small[32 + q], r.pos[q]);
    }
    emit(x, p.length, W + p.message);
    small[31] = one;
    aos2kv(small, &t);
    emit(&t, 64, small + 64);
    for (int q = 0; q < s.t; q++)
        W[q * p.stride + s.rows] = small[64 + q], W[q * p.stride + s.rows + 1] = small[96 + q];
    W[p.one] = small[95];
    // the runs of powers are made in the front end's basis, from their ratios and factors
    K gx = mul(sum, r.xi), om[2],
      f[128] = {r.xi, r.theta[0], r.theta[1], r.v[4], mul(sum, kpow(r.theta[1], s.m - 1)), sum, s2}, *g = f + 64,
      run[512];
    for (int i = 0; i < 2; i++) om[i] = use_om ? mul(s1, mul(c.theta, o.kappa[i])) : s1;
    for (size_t i = 0; i < p.ports.size(); i++) f[8 + i] = mul(sum, o.port[i]);
    for (size_t i = 0; i < y.read.size(); i++) {
        f[24 + i] = mul(gx, o.gamma[y.read[i]]);
        for (int j = 0; j < s.gates; j++)
            if (y.gates[j].a == y.read[i]) f[24 + i] ^= mul(c.gate[j], om[y.gates[j].pack]);
    }
    aos2kv(f, &t);
    emit(&t, 64, g);
    k_powers(g[0], 2 * s.m, run);
    k_scale(run, g[4], 2 * s.m, W + p.p);
    W[p.p + s.m - 1] = K0;
    k_powers(g[2], p.n, run);
    k_scale(run, g[5], p.n, W + p.read);
    k_scale(run, g[6], p.n, W + p.second);
    k_powers(g[1], p.n, run);
    for (size_t i = 0; i < y.read.size(); i++) k_scale(run, g[24 + i], p.n, W + p.gamma[i]);
    int e = p.port;
    if (is0(p.ports[0].v))
        memcpy(W + e, g + 8, 16 * p.ports.size());
    else {
        k_powers(g[3], 512, run);
        for (size_t i = 0; i < p.ports.size(); i++) k_scale(run, g[8 + i], 512, W + e + 512 * i);
    }
    e = p.path;
    for (int q = 0, n = 0; q < s.t; q++)
        for (int d = 0; d <= s.depth(q); d++, e += 3) {
            K a = k_mul(s0_, c.a[n++]);
            int side = r.pos[q] >> d & 1;
            W[e] = a;
            W[e + 1 + side] = a;
            W[e + 2 - side] = K0;
        }
}
// ---- the validator's fold. ee is eq(rho, .) on the entries of type k, whose first is a multiple of the stride; rho
// has the low bits first
struct Point {
    K scale, low[10], v[32], mask[32], position[32], one, port[4], path[320][2], constant;
    KV row[32], gamma[12], ports[16], single[24];
    K message[24];
} point[3];
void pk_point(int k, const K *rho, const K *ee) {
    const RowSystem &y = Y->of(k);
    const RowShape &s = y.s;
    const Parts &p = parts[k];
    Point &o = point[k];
    auto in = [&](int e) { return map1(inverse_k, ee[e]); };
    for (int i = 0; i < 10; i++) o.low[i] = map1(inverse_k, rho[i]);
    K unit = K1, g[2048] = {};
    for (int i = 0; i < 5; i++) unit = mul(unit, K1 ^ o.low[i]);
    unit = inv(unit);
    K first = inv(in(0));
    o.scale = K1;
    for (int i = 0; i < 6; i++) o.scale = mul(o.scale, K1 ^ o.low[i]);
    o.scale = inv(o.scale);
    for (int i = 0; i < s.rows; i++) g[i] = in(i);
    to_kv(g, 2048, o.row);
    for (int q = 0; q < s.t; q++)
        o.v[q] = mul(first, in(q * p.stride)), o.mask[q] = in(q * p.stride + s.rows),
        o.position[q] = in(q * p.stride + s.rows + 1);
    auto block = [&](int e, int b, int n) {
        return 32 * b < n ? mul(unit, in(e + 32 * b)) : K0;
    }; // the factor of block b of a run
    for (int b = 0; b < 24; b++) {
        memset(g, 0, 1024);
        g[0] = block(p.p, b, 2 * s.m);
        g[1] = block(p.read, b, p.n);
        g[2] = block(p.second, b, p.n);
        aos2kv(g, o.single + b);
        o.message[b] = block(p.message, b, p.length);
        if (b < 12) {
            for (size_t i = 0; i < y.read.size(); i++) g[i] = block(p.gamma[i], b, p.n);
            aos2kv(g, o.gamma + b);
        }
        if (b < 16 && !is0(p.ports[0].v)) {
            memset(g, 0, 1024);
            for (size_t i = 0; i < p.ports.size(); i++) g[i] = block(p.port + 512 * i, b, 512);
            aos2kv(g, o.ports + b);
        }
    }
    for (int i = 0; i < 4; i++) o.port[i] = in(p.port + i);
    o.one = in(p.one);
    o.constant = in(p.p + s.m - 1);
    for (int n = 0; n < s.steps(s.t) + s.t; n++)
        for (int h = 0; h < 2; h++) o.path[n][h] = k_mul(coin[k].a[n], ee[p.path + 3 * n] ^ ee[p.path + 3 * n + 1 + h]);
}
// the sum of x^j eq(low, j) over the j below 2^n, and x^(2^n)
static void low_sum(const K *low, int n, const KV *x, KV *sum, KV *top) {
    KV t, u, one;
    kb(K1, &one);
    *top = *x;
    *sum = one;
    for (int i = 0; i < n; i++) {
        t = *top;
        ka(&t, &one);
        kms(&t, low[i], &u);
        ka(&u, &one);
        t = *sum;
        km(&t, &u, sum);
        t = *top;
        km(&t, &t, top);
    }
}
// the same for n = 6, with the sum over the j below m as well
static void low_part(const K *low, int m, const KV *x, KV *sum, KV *top, KV *part) {
    KV t, u, w, one;
    kb(K1, &one);
    *top = *x;
    *sum = one;
    k0(part);
    for (int i = 0; i < 6; i++) {
        kms(top, low[i], &u);
        if (m >> i & 1)
            km(&u, part, &w), kms(sum, K1 ^ low[i], part), ka(part, &w);
        else
            t = *part, kms(&t, K1 ^ low[i], part);
        kb(K1 ^ low[i], &t);
        ka(&u, &t);
        t = *sum;
        km(&t, &u, sum);
        t = *top;
        km(&t, &t, top);
    }
}
static void horner(const KV *c, int n, const KV *x, KV *o) {
    *o = c[n - 1];
    for (int b = n - 1; b--;) {
        KV t;
        km(o, x, &t);
        ka(&t, c + b);
        *o = t;
    }
}
K pk_fold(int k, void *h_, K s0_, K s1, K s2, int use_om) {
    Handle &h = *(Handle *)h_;
    auto &o = h.leaf[k];
    const RowSystem &y = Y->of(k);
    const RowShape &s = y.s;
    const Parts &p = parts[k];
    const Coins &c = coin[k];
    const Point &z = point[k];
    LeafRecord &r = scratch[k];
    (LeafCoins &)r = o.c;
    if (!k) Y->read(h.head, scratch[0]);
    expand(h, k);
    static RowSystem::Powers at;
    static RowSystem::Planes m;
    y.opened_powers(r, at);
    K s0 = map1(inverse_k, s0_), linear = K0, one = mul(c.theta, o.pub), g[64] = {};
    s1 = map1(inverse_k, s1);
    s2 = map1(inverse_k, s2);
    KV x, sum, top, t, u, b[2] = {}, acc[3] = {};
    int per = (s.rows + 63) / 64, nj = s.r / 64 + 1;
    // the columns: z_1 .. z_3 row by row, and g through sum_j y_j (sum_i u_i alpha_j^i) (sum_q v_q lambda_q x_q^j)
    for (int q = 0; q < s.t; q++) {
        K l = mul(c.lambda[q], z.v[q]);
        y.multipliers(r, at, q, m);
        KV e[3] = {};
        for (int v = 0; v < per; v++)
            for (int a = 0; a < 3; a++) mul_symbols(z.row + v, VL(m[a][0] + 64 * v), VL(m[a][1] + 64 * v), e + a);
        SE f;
        sex(l, &f);
        for (int a = 0; a < 3; a++) kse(e + a, &f, &t), ka(acc + a, &t);
        kb(l, &t);
        for (int v = 0; v < nj; v++) mul_symbols(&t, at.p[q][v][0], at.p[q][v][1], b + v);
        linear ^= mul(c.lambda[q], z.mask[q]) ^ mul(c.b[q], z.position[q]);
        one ^= kb16(c.b[q], r.pos[q]);
        g[q] = kfromb(at.x[q]);
    }
    for (int a = 0; a < 3; a++) linear ^= mul(hs(acc + a), beta(64 + 16 * a));
    aos2kv(g, &x);
    low_sum(z.low, 5, &x, &sum, &top);
    kb(z.message[(p.length - 1) / 32], &t);
    for (int i = (p.length - 1) / 32; i--;) km(&t, &top, &u), kb(z.message[i], &t), ka(&t, &u);
    km(&t, &sum, &u);
    to_kv(c.lambda, s.t, &t);
    linear ^= kdot(&t, &u, 1);
    K row[2048];
    from_kv(z.row, 64 * per, row);
    for (int v = 0; v < nj; v++) {
        for (int j = 0; j < 64; j++) g[j] = k64(r.alpha[64 * v + j]);
        aos2kv(g, &x);
        low_part(z.low, s.rows & 63, &x, &sum, &top, &t);
        int n = s.rows >> 6;
        kms(&t, s.rows & 63 ? row[64 * n] : K0, &u);
        for (int i = n; i--;) km(&u, &top, &t), kms(&sum, row[64 * i], &u), ka(&u, &t);
        km(&u, b + v, &t);
        for (int j = 0; j < 64; j++) g[j] = k64(r.y[64 * v + j]);
        aos2kv(g, &x);
        linear ^= mul(z.scale, kdot(&t, &x, 1));
    }
    // runs of powers: P, rd(z_3), the B_g; then the ports and the components that the A_g read
    memset(g, 0, sizeof g);
    g[0] = r.xi;
    g[1] = g[2] = r.theta[1];
    g[3] = r.theta[0];
    g[4] = r.v[4];
    aos2kv(g, &x);
    low_sum(z.low, 5, &x, &sum, &top);
    horner(z.single, std::max(2 * s.m, p.n) / 32, &top, &t);
    km(&t, &sum, &u);
    K shift = kpow(r.theta[1], s.m - 1), v0 = mul(shift, kget(&u, 0)) ^ z.constant ^ kget(&u, 1),
      total = mul(s2, kget(&u, 2)), lows[2] = {kget(&sum, 3), kget(&sum, 4)}, tops[2] = {kget(&top, 3), kget(&top, 4)};
    if (is0(p.ports[0].v))
        for (int i = 0; i < 4; i++) v0 ^= mul(o.port[i], z.port[i]);
    else {
        kb(tops[1], &x);
        horner(z.ports, 16, &x, &t);
        to_kv(o.port, p.ports.size(), &u);
        v0 ^= mul(lows[1], kdot(&t, &u, 1));
    }
    K gx = mul(mul(s0, c.theta), r.xi), om[2];
    for (int i = 0; i < 2; i++) om[i] = use_om ? mul(s1, mul(c.theta, o.kappa[i])) : s1;
    memset(g, 0, sizeof g);
    for (size_t i = 0; i < y.read.size(); i++) {
        g[i] = mul(gx, o.gamma[y.read[i]]);
        for (int j = 0; j < s.gates; j++)
            if (y.gates[j].a == y.read[i]) g[i] ^= mul(c.gate[j], om[y.gates[j].pack]);
    }
    kb(tops[0], &x);
    horner(z.gamma, p.n / 32, &x, &t);
    aos2kv(g, &u);
    total ^= mul(lows[0], kdot(&t, &u, 1)) ^ mul(s0, linear ^ mul(c.theta, v0) ^ mul(one, z.one));
    K path = K0;
    for (int q = 0, n = 0; q < s.t; q++)
        for (int d = 0; d <= s.depth(q); d++) path ^= z.path[n++][r.pos[q] >> d & 1];
    return map1(basis_k, total) ^ k_mul(s0_, path);
}
