// The cores of finish-then-sign and sign-then-finish: addresses, tickets, finishes, readers and disclosures.
// Notes, addresses and diversifiers are small stand-ins for those of the ledger, with the same tests.
#pragma once
#include <map>
#include <optional>
#include "gauss_table.h"
#include "record.h"

typedef std::array<u8, 16> Half;
typedef std::array<u8, 32> Seed;                     // 32 symbols below 128
typedef std::array<u32, 32> Words;
constexpr u32 DELTA = 8 * STEP;
inline Half operator^(Half a, const Half &b) { for (int i = 0; i < 16; i++) a[i] ^= b[i]; return a; }

struct Note {
    Digest cm; u64 hdr;
    static Digest commitment(const Digest &key, u64 v, const Digest &pk, const Digest &ad) {
        return Oracle(DOMAIN("cm")).put(v).put(Oracle(DOMAIN("rcm")).put(key).digest()).put(pk).put(ad).digest();
    }
    static u64 mask(const Digest &key) { u64 m; memcpy(&m, Oracle(DOMAIN("hdr")).put(key).digest().data(), 8); return m; }
    static Note make(const Digest &key, u64 v, const Digest &pk, const Digest &ad) { return {commitment(key, v, pk, ad), v ^ mask(key)}; }
    bool open(const Digest &key, const Digest &pk, const Digest &ad) const {     // 13 zero bits, then the commitment
        u64 v = hdr ^ mask(key);
        return !(v >> 51) && commitment(key, v, pk, ad) == cm;
    }
};

struct Entry {
    Poly b, K[2];
    Digest hash() const { return Oracle(DOMAIN("entry")).put(b).put(K[0]).put(K[1]).digest(); }
};
struct Address {
    Digest pk; Half dv, sg; Digest hs; u8 version = 1; Digest fp;
    Digest fingerprint() const { return Oracle(DOMAIN("fp")).put(pk).put(dv).put(sg).put(hs).put(version).digest(); }
    bool payable() const { return version == 1 && fp == fingerprint(); }
};
inline bool pay(const Address &a, const Entry &e) {  // Rule D4
    return a.payable() && e.hash() == a.hs && canonical(e.b.data(), D) && canonical(e.K[0].data(), D) && canonical(e.K[1].data(), D);
}
// out_t += w_t s + g_t tau(s), for t < l.
inline void add_switch(const Shape &S, const Poly &s, const Poly &shat, Poly *out) {
    Poly t, turned; automorphism(turned.data(), s.data(), S.gamma);
    for (int j = 0; j < S.l; j++) {
        pmul(t.data(), shat.data(), S.what[j].data()); intt(t.data()); padd(out[j].data(), out[j].data(), t.data());
        pscale(t.data(), turned.data(), toM(S.split.g[j + 1])); padd(out[j].data(), out[j].data(), t.data());
    }
}
struct Wallet {                                      // eight address groups, named by the low bits of dv
    Digest seed; Poly s[8]; Entry entry[8]; Poly bm[8]; Digest hs[8];      // s and bm are multipliers
    explicit Wallet(const Digest &seed) : seed(seed) {
        const Shape &S = FLOW_SHAPE;
        for (int j = 0; j < 8; j++) {
            Stream g = Oracle(DOMAIN("group key")).put(seed).put(j).stream();
            Poly x, e; g.shorts(x.data(), D); g.shorts(e.data(), D);
            ring_mul(entry[j].b.data(), x.data(), S.ahat); padd(entry[j].b.data(), entry[j].b.data(), e.data());
            for (Poly &k : entry[j].K) g.shorts(k.data(), D);
            add_switch(S, x, hat(x.data()), entry[j].K);
            s[j] = multiplier(x.data()); bm[j] = multiplier(entry[j].b.data()); hs[j] = entry[j].hash();
        }
    }
    Address address(const Half &dv) const {
        Address a;
        a.dv = dv; a.pk = Oracle(DOMAIN("pk")).put(seed).put(dv).digest(); a.sg = Oracle(DOMAIN("sg")).put(seed).put(dv).bytes<16>();
        a.hs = hs[dv[0] & 7]; a.fp = a.fingerprint();
        return a;
    }
};

struct Ticket {
    Poly e[3];                                       // u and K'
    Digest hash() const { return Oracle(DOMAIN("ticket")).put(e[0]).put(e[1]).put(e[2]).digest(); }
    void forms(const Forms &f, const u32 *bar, u32 *out, int upto = 99) const { const u32 *p[3] = {e[0].data(), e[1].data(), e[2].data()}; f.apply(p, bar, out, upto); }
};
struct Shifted { Ticket T; Poly t, delta; };         // t = (b + a delta) r + e_2 transformed; delta a multiplier
inline Half dv_mask(const Seed &k, const Digest &ad) { return Oracle(DOMAIN("dv mask")).put(k).put(ad).bytes<16>(); }
// Tk, from the randomness query. bm is the multiplier of the entry's b.
inline void rebuild(const Entry &en, const Poly &bm, const Address &a, const Seed &k, const Digest &ad, Shifted &o) {
    const Shape &S = FLOW_SHAPE;
    Stream g = Oracle(DOMAIN("randomness")).put(a.hs).put(k).put(ad).put(a.dv).put(a.sg).stream();
    Poly r, d, e, u;
    g.shorts(r.data(), D); g.shorts(d.data(), D); g.shorts(e.data(), D); g.shorts(o.t.data(), D);
    for (int j = 0; j < 2; j++) { g.shorts(o.T.e[1 + j].data(), D); padd(o.T.e[1 + j].data(), o.T.e[1 + j].data(), en.K[j].data()); }
    ntt(r.data()); ntt(o.t.data());
    Poly dh = hat(d.data());
    add_switch(S, d, dh, o.T.e + 1);
    pscale(o.delta.data(), dh.data(), R2);
    pmul(u.data(), r.data(), S.ahat.data());         // a r, before e_1 is added
    pmuladd(o.t.data(), r.data(), bm.data()); pmuladd(o.t.data(), u.data(), o.delta.data());
    intt(u.data()); padd(o.T.e[0].data(), u.data(), e.data());
}
inline int gaussian(Stream &g) {                     // parameter 34, by inversion of the table
    u64 x = g.word64(), top = x >> 1;
    int lo = 0;
    for (int step = 128; step; step /= 2) if (lo + step <= GAUSS_ROWS && GAUSS[lo + step - 1][0] < top) lo += step;
    if (lo < GAUSS_ROWS && GAUSS[lo][0] == top) {
        u64 y = g.word64(), z = g.word64();
        while (lo < GAUSS_ROWS && GAUSS[lo][0] == top && (GAUSS[lo][1] < y || (GAUSS[lo][1] == y && GAUSS[lo][2] <= z))) lo++;
    }
    return x & 1 ? -lo : lo;
}
inline int wide_gaussian(Stream &g, int level = 3) { // three levels of combination
    const int z[3][2] = {{4, 3}, {22, 21}, {72, 65}};
    if (!level) return gaussian(g);
    int a = wide_gaussian(g, level - 1);
    return z[level - 1][0] * a + z[level - 1][1] * wide_gaussian(g, level - 1);
}
// What anyone derives from the salt and one record's U.
struct RecordView {
    const Salted &s; Poly U, zeta, dither; const u32 *top;
    RecordView(const Salted &s, const u32 *top, int record) : s(s), zeta(s.zeta(record)), dither(s.dither(record)), top(top) { rounded(top, U.data()); }
};
// omega = [c t] - pad(delta) + Delta k + G(salt, i) + noise. False on a stop word.
inline bool omega(const Shifted &x, const RecordView &v, int i, const Seed &k, Stream *noise, Words &out) {
    Poly w; rotate(w.data(), v.U.data(), -(i % 64)); psub(w.data(), w.data(), v.s.eta.p + (i % 64) * D); ntt(w.data());
    for (int j = 0; j < D; j += 16) st(&w[j], vsub(vmm(ld(&x.t[j]), ld(&v.s.chat[j])), vmm(ld(&w[j]), ld(&x.delta[j]))));
    bracket32(w.data(), out.data());
    bool ok = true;
    for (int c = 0; c < 32; c++) {
        out[c] = add(add(out[c], DELTA * k[c]), v.dither[32 * (i % 64) + c]);
        if (noise) out[c] = add(out[c], lift(wide_gaussian(*noise)));
        ok &= out[c] != Q - 1;
    }
    return ok;
}
inline Words high_less(const Words &w, const u32 *x) { Words y; for (int c = 0; c < 32; c++) y[c] = (w[c] / STEP - x[c]) & 1023; return y; }
inline bool below(const Words &y, u32 bound) { for (u32 x : y) if (x >= bound) return false; return true; }
inline bool in_range(const Seed &k) { for (u8 x : k) if (x >= 128) return false; return true; }

// The part of Dec that uses the secret keys: the products with the dithers and with U.
struct Decoder {
    const Wallet &w; const Salted &s; std::vector<Words> eta; Poly sU[8]; Digest HU;
    Decoder(const Wallet &w, const Salted &s) : w(w), s(s), eta(8 * 64) {
        for (int i = 0; i < 64; i++) { Poly h = hat(s.eta.p + i * D), t; for (int j = 0; j < 8; j++) { pmul(t.data(), h.data(), w.s[j].data()); bracket32(t.data(), eta[8 * i + j].data()); } }
    }
    void record(const RecordView &v) { HU = Oracle(DOMAIN("U")).put(v.top, 4 * D).digest(); Poly h = hat(v.U.data()); for (int j = 0; j < 8; j++) { pmul(sU[j].data(), h.data(), w.s[j].data()); intt(sU[j].data()); } }
    Seed decode(const RecordView &v, int i, const Words &y, int j) const {
        Seed k; i %= 64;
        for (int c = 0; c < 32; c++) {
            u32 x = sub(add((y[c] & 1023) * STEP, v.zeta[32 * i + c]), add(sub(sU[j][64 * c + i], eta[8 * i + j][c]), v.dither[32 * i + c]));
            k[c] = (x + DELTA / 2) / DELTA & 127;
        }
        return k;
    }
};
inline std::vector<Buf<u32>> gather(const std::vector<Ticket> &t) {
    std::vector<Buf<u32>> out(3);
    for (int e = 0; e < 3; e++) { out[e].resize(t.size() * D); for (size_t i = 0; i < t.size(); i++) memcpy(out[e].p + i * D, t[i].e[e].data(), 4 * D); }
    return out;
}
inline void step_counter(Bytes &fields) { u32 c; memcpy(&c, &fields[fields.size() - 4], 4); c++; memcpy(&fields[fields.size() - 4], &c, 4); }

// ---- Finish-then-sign ----
namespace fts {
struct Output { Digest ad; Half dx; Digest id; u32 i; Words y; Note note; };
struct Record {                                      // a batch that has passed the record test
    Params p; const Batch &b; Digest id; std::unique_ptr<Salted> s; std::map<std::pair<u32, u32>, u32> slot; const char *refused;
    Record(int n, const Batch &b) : p(FINISH_SIGN, n), b(b) {
        refused = verify_argument(p, b);
        for (int i = 0; i < n && !refused; i++) if (!slot.insert({{b.f[20 * i], b.f[20 * i + 1]}, (u32)i}).second) refused = "distinctness";
        if (refused) return;
        id = Oracle(DOMAIN("record id")).put(b.S0).put(b.fields).put(b.top).put(b.f).put(b.argument).digest();
        s = std::make_unique<Salted>(p, b.salt, false);
    }
    RecordView view(u32 i) const { return RecordView(*s, &b.top[i / 64 * D], i / 64); }
};
inline Batch aggregate(const std::vector<Ticket> &t, std::vector<u32> &bar, std::function<void(Argument &, Batch &)> tamper = nullptr) {
    Params p(FINISH_SIGN, t.size()); Batch b; Argument a(p, gather(t));
    a.tamper = tamper;
    a.commit_tickets(b);
    for (b.fields.assign(4, 0); !a.pack(b);) step_counter(b.fields);
    a.commit_digits(b); a.finish(b);
    bar = a.bar;
    return b;
}
inline Digest note_key(const Seed &k, const Output &o, const Address &a) {
    return Oracle(DOMAIN("note key, fts")).put(k).put(o.ad).put(Oracle(DOMAIN("slot and finish")).put(o.id).put(o.i).put(o.y).digest()).put(a.dv).put(a.pk).digest();
}
struct Sender {
    Address a; Seed k; Digest ad; u64 value; Shifted x; bool filler = false; Digest prf;
    bool start(const Entry &e) { if (!pay(a, e)) return false; rebuild(e, multiplier(e.b.data()), a, k, ad, x); return true; }
    void start_filler(Stream &g) { filler = true; for (Poly &e : x.T.e) g.uniform(e.data(), D); g.read(prf.data(), 32); }
    int find(const Record &r) const { u32 f[2]; x.T.forms(r.s->forms, nullptr, f, 2); auto at = r.slot.find({f[0], f[1]}); return at == r.slot.end() ? -1 : at->second; }
    std::optional<Output> finish(const Record &r, const Words &bar) const {
        if (r.refused) return {};
        int i = find(r); u32 f[20]; Words w;
        if (i < 0 || !below(bar, 1024)) return {};
        x.T.forms(r.s->forms, bar.data(), f);
        if (memcmp(f, &r.b.f[20 * i], 80)) return {};
        if (filler) { Oracle(prf).put(r.b.salt).stream().uniform(w.data(), 32); if (!below(w, Q - 1)) return {}; }
        else if (!omega(x, r.view(i), i, k, nullptr, w)) return {};
        Output o{ad, a.dv ^ dv_mask(k, ad), r.id, (u32)i, high_less(w, bar.data())};
        o.note = Note::make(note_key(k, o, a), value, a.pk, ad);
        return o;
    }
};
inline bool check(const Address &a, const Entry &e, const Poly &bm, const Seed &k, const Record &r, const RecordView &v, const Output &o) {
    if (r.refused || o.id != r.id || o.i >= (u32)r.p.n || !in_range(k) || !below(o.y, 1024)) return false;
    Shifted x; Words w; u32 f[20];
    rebuild(e, bm, a, k, o.ad, x);
    bool ok = omega(x, v, o.i, k, nullptr, w);
    x.T.forms(r.s->forms, high_less(w, o.y.data()).data(), f);
    return ok & ((o.dx ^ dv_mask(k, o.ad)) == a.dv) & !memcmp(f, &r.b.f[20 * o.i], 80) & o.note.open(note_key(k, o, a), a.pk, o.ad);
}
// Dec runs Check on every output, under the selected group or the first.
inline std::optional<Seed> dec(const Decoder &d, const Record &r, const RecordView &v, const Output &o) {
    int pick = 0; Seed k[8]; Address a[8];
    for (int j = 7; j >= 0; j--) {
        k[j] = d.decode(v, o.i, o.y, j);
        a[j] = d.w.address(o.dx ^ dv_mask(k[j], o.ad));
        bool mine = ((a[j].dv[0] & 7) == j) & o.note.open(note_key(k[j], o, a[j]), a[j].pk, o.ad);
        pick = mine ? j : pick;
    }
    if ((a[pick].dv[0] & 7) == pick & check(a[pick], d.w.entry[pick], d.w.bm[pick], k[pick], r, v, o)) return k[pick];
    return {};
}
// Rule D5. The caller has validated the block, and o is the cell's paying output with its signed id.
inline bool disclosure(const Digest &shown_fp, const Address &a, const Entry &e, const Seed &k, const Record &mined, const Output &o) {
    return pay(a, e) && a.fp == shown_fp && !mined.refused && o.i < (u32)mined.p.n && check(a, e, multiplier(e.b.data()), k, mined, mined.view(o.i), o);
}
}

// ---- Sign-then-finish ----
namespace stf {
struct Cell { Digest ad; Half dx; Note note; Digest dc; };
struct Finish { Digest salt; u32 i; Digest HU; Words y; Half tg; std::array<u32, 5> early; };
struct Step { Digest pivot, other; };
struct Reply { Digest S0; Bytes fields; std::vector<Step> path; u32 record; std::vector<Digest> keys; Buf<u32> u; };
inline Digest search_key(const Digest &ad, const Digest &HT) { return Oracle(DOMAIN("search key")).put(ad).put(HT).digest(); }
inline Digest leaf(u32 record, const Digest *keys, const u32 *u) { return Oracle(DOMAIN("search leaf")).put(record).put(keys, 64 * 32).put(u, 64 * D * 4).digest(); }
inline Digest node(const Digest &pivot, const Digest &l, const Digest &r) { return Oracle(DOMAIN("search node")).put(pivot).put(l).put(r).digest(); }
inline Digest hash_top(const u32 *top) { return Oracle(DOMAIN("U")).put(top, 4 * D).digest(); }    // as in Decoder
inline Digest note_key(const Seed &k, const Digest &ad, const Address &a) { return Oracle(DOMAIN("note key, stf")).put(k).put(ad).put(a.dv).put(a.pk).digest(); }
inline Half tag(const Digest &hs, const Seed &k, const Digest &ad, const Finish &f) { return Oracle(DOMAIN("tag")).put(hs).put(k).put(ad).put(f.salt).put(f.i).put(f.HU).put(f.y).bytes<16>(); }
inline Stream noise(const Address &a, const Seed &k, const Digest &ad, const Digest &salt, u32 i) { return Oracle(DOMAIN("noise")).put(a.hs).put(k).put(ad).put(a.dv).put(a.sg).put(salt).put(i).stream(); }
inline Digest listing(const Cell &c, const Finish &f) { return Oracle(DOMAIN("ld")).put(f.i).put(c.ad).put(c.note.cm).put(c.note.hdr).put(c.dx).put(f.y).put(f.tg).digest(); }
// The fields of the root after S_0: log n, height, aggregator, the search tree's digest and the counter.
inline Bytes root_fields(int logn, const Digest &St) { Bytes f(1 + 4 + 32, 0); f[0] = logn; f.insert(f.end(), St.begin(), St.end()); f.resize(f.size() + 4, 0); return f; }

struct Sender {
    Address a; Seed k; Digest ad; u64 value; Shifted x; Cell cell; bool filler = false; Digest prf;
    bool start(const Entry &e, const Digest &bulk_hash) {
        if (!pay(a, e)) return false;
        rebuild(e, multiplier(e.b.data()), a, k, ad, x);
        cell = {ad, a.dv ^ dv_mask(k, ad), Note::make(note_key(k, ad, a), value, a.pk, ad), Oracle(DOMAIN("dc")).put(bulk_hash).put(x.T.hash()).digest()};
        return true;
    }
    void start_filler(Stream &g) { filler = true; for (Poly &e : x.T.e) g.uniform(e.data(), D); g.read(prf.data(), 32); g.read(&cell, sizeof cell); cell.ad = ad; }
    Digest key() const { return search_key(ad, x.T.hash()); }
    std::optional<Finish> finish(const Reply &r) const {
        if (r.fields.size() != 73 || r.fields[0] < 8 || r.fields[0] > 15 || r.path.size() != r.fields[0] - 6u) return {};
        if (r.keys.size() != 64 || r.u.n != 64 * D || !canonical(r.u.p, r.u.n) || r.record >> r.path.size()) return {};
        Digest mine = key(), at = leaf(r.record, r.keys.data(), r.u.p);
        for (const Step &s : r.path) at = mine < s.pivot ? node(s.pivot, at, s.other) : node(s.pivot, s.other, at);
        if (memcmp(at.data(), &r.fields[37], 32)) return {};
        int j = std::find(r.keys.begin(), r.keys.end(), mine) - r.keys.begin();
        if (j == 64 || memcmp(r.u.p + j * D, x.T.e[0].data(), 4 * D)) return {};
        Params p(SIGN_FINISH, 1 << r.fields[0]); const Shape &S = p.S;
        Salted s(p, Argument::salt_of(r.S0, r.fields));
        Buf<u32> digits(3 * 64 * D); u32 *dg[3] = {digits.p, digits.p + 64 * D, digits.p + 128 * D};
        Poly B0, z, t; Words P = {}, bar, w;
        if (s.stop || !S.pack(r.u.p, s.chat, s.eta_hat.p, dg, B0.data())) return {};
        for (u32 &v : B0) { if (v == Q - 1) return {}; v >>= 13; }
        for (int e = 0; e < 2; e++) {
            z.fill(0);
            for (int m = 1; m < 64; m++) { rotate(t.data(), dg[1 + e] + m * D, -j * S.k[m - 1]); padd(z.data(), z.data(), t.data()); }
            S.regroup(z.data(), t.data()); S.bracket(x.T.e[1 + e].data(), t.data(), P.data(), nullptr);
        }
        RecordView v(s, B0.data(), r.record);
        Finish f{s.salt, 64 * r.record + j, hash_top(B0.data())};
        for (int c = 0; c < 32; c++) { bar[c] = add(P[c], v.zeta[32 * j + c]); if (bar[c] == Q - 1) return {}; bar[c] /= STEP; }
        if (filler) { Oracle(prf).put(s.salt).put(f.i).stream().uniform(w.data(), 32); if (!below(w, Q - 1)) return {}; }
        else { Stream g = noise(a, k, ad, s.salt, f.i); if (!omega(x, v, f.i, k, &g, w)) return {}; }
        f.y = high_less(w, bar.data());
        f.tg = filler ? Oracle(prf).put(ad).put(f.salt).put(f.i).put(f.HU).put(f.y).bytes<16>() : tag(a.hs, k, ad, f);
        x.T.forms(s.forms, bar.data(), f.early.data());
        return f;
    }
};
struct Aggregator {                                  // slots are in the order of the search keys
    Params p; Batch b; std::unique_ptr<Argument> a; std::vector<Digest> keys, tree;
    Aggregator(const std::vector<Ticket> &sorted, const std::vector<Digest> &keys, std::function<void(Argument &, Batch &)> tamper = nullptr)
        : p(SIGN_FINISH, sorted.size()), keys(keys), tree(2 * p.records) {
        a = std::make_unique<Argument>(p, gather(sorted));
        a->tamper = tamper;
        for (int r = 0; r < p.records; r++) tree[p.records + r] = leaf(r, &keys[64 * r], a->ticket[0].p + (size_t)r * 64 * D);
        for (int v = p.records - 1; v; v--) tree[v] = node(pivot(v), tree[2 * v], tree[2 * v + 1]);
        a->commit_tickets(b);
        for (b.fields = root_fields(p.logn, tree[1]); !a->pack(b);) step_counter(b.fields);
    }
    Digest pivot(int v) const { v = 2 * v + 1; while (v < p.records) v *= 2; return keys[64 * (v - p.records)]; }
    Reply reply(int record) const {
        Reply r{b.S0, b.fields, {}, (u32)record, {keys.begin() + 64 * record, keys.begin() + 64 * record + 64}, Buf<u32>(64 * D)};
        memcpy(r.u.p, a->ticket[0].p + (size_t)record * 64 * D, 4 * r.u.n);
        for (int v = p.records + record; v > 1; v /= 2) r.path.push_back({pivot(v / 2), tree[v ^ 1]});
        return r;
    }
    void prove(const std::vector<Cell> &cells, const std::vector<Finish> &finishes) {
        b.listed.assign(p.n, 0); b.ld.assign(p.n, Digest{}); b.early.assign(5 * p.n, 0);
        for (size_t j = 0; j < cells.size(); j++) { u32 i = finishes[j].i; b.listed[i] = 1; b.ld[i] = listing(cells[j], finishes[j]); memcpy(&b.early[5 * i], finishes[j].early.data(), 20); }
        b.early_hash = Oracle(DOMAIN("early values")).put(b.early).digest();
        a->commit_digits(b); a->finish(b);
    }
};
struct Mined {                                       // a batch as readers, or validators, verify it
    Params p; const Batch &b; Forms late; std::unique_ptr<Salted> s; const char *refused; std::vector<int> pointed; bool validator;
    // thin lists the finishes of the block's thin cells. A listed slot that none of them points at is cut.
    Mined(int n, const Batch &b, const std::vector<Finish> &thin, bool validator) : p(SIGN_FINISH, n), b(b), pointed(n), validator(validator) {
        for (const Finish &f : thin) if (f.i < (u32)n) pointed[f.i]++;
        refused = b.fields.size() != 73 || b.fields[0] != p.logn ? "root" : verify_argument(p, b, validator, &late);
        if (!refused) s = std::make_unique<Salted>(p, b.salt, false);
    }
    RecordView view(u32 i) const { return RecordView(*s, &b.top[i / 64 * D], i / 64); }
    bool tests(const Cell &c, const Finish &f) const { return !refused && f.i < (u32)p.n && b.listed[f.i] && pointed[f.i] == 1 && b.ld[f.i] == listing(c, f); }
    // What validators add for a thin cell, beside the finish signature on f.
    bool valid(const Cell &c, const Finish &f) const {
        return validator && tests(c, f) && below(f.y, 1024) && f.salt == b.salt && f.HU == hash_top(&b.top[f.i / 64 * D]) && !memcmp(f.early.data(), &b.early[5 * f.i], 20);
    }
};
inline bool chk(const Address &a, const Entry &e, const Poly &bm, const Seed &k, const Mined &m, const RecordView &v, const Cell &c, const Finish &f) {
    if (!in_range(k) || !below(f.y, 1024)) return false;
    Shifted x; Words w; u32 values[5];
    rebuild(e, bm, a, k, c.ad, x);
    Stream g = noise(a, k, c.ad, m.b.salt, f.i);
    bool ok = omega(x, v, f.i, k, &g, w);
    x.T.forms(m.late, high_less(w, f.y.data()).data(), values);
    return ok & (tag(a.hs, k, c.ad, f) == f.tg) & c.note.open(note_key(k, c.ad, a), a.pk, c.ad) & !memcmp(values, &m.b.f[5 * f.i], 20);
}
// The reader takes the salt and H(U) from the batch. Chk runs on every cell, under the picked group or the first.
inline std::optional<Seed> dec(const Decoder &d, const Mined &m, const RecordView &v, const Cell &c, Finish f) {
    if (!m.tests(c, f)) return {};
    f.salt = m.b.salt; f.HU = d.HU;
    int pick = 0; Seed k[8];
    for (int j = 7; j >= 0; j--) { k[j] = d.decode(v, f.i, f.y, j); pick = tag(d.w.hs[j], k[j], c.ad, f) == f.tg ? j : pick; }
    Address a = d.w.address(c.dx ^ dv_mask(k[pick], c.ad));
    int g = a.dv[0] & 7;
    if (g == pick & chk(a, d.w.entry[g], d.w.bm[g], k[pick], m, v, c, f)) return k[pick];
    return {};
}
// Rule D6 for a thin version. The caller has validated the block, and checked that this version was mined.
inline bool disclosure(const Digest &shown_fp, const Address &a, const Entry &e, const Seed &k, const Mined &m, const Cell &c, const Finish &f) {
    return pay(a, e) && a.fp == shown_fp && m.tests(c, f) && (c.dx ^ dv_mask(k, c.ad)) == a.dv && f.salt == m.b.salt
        && f.HU == hash_top(&m.b.top[f.i / 64 * D]) && chk(a, e, multiplier(e.b.data()), k, m, m.view(f.i), c, f);
}
}
