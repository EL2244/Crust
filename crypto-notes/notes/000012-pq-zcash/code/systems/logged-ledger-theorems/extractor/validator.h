// validator.h: program, validator, selection, Read (lines with two equal votes; erasure interpolation only; a line with
// none is dropped)
#include "adversary.h"
// AA is alpha_0 of Lemma 1, the global scale of slot weights
double AA;
// Slot weight w_c = 1 + alpha_0 * pi_c from its declared size pi (Lemma 1)
inline double wt(int pi) { return 1 + AA * pi; }
// S° of Lemma 1: largest s whose grown size up(s) still fits in pi
int S0(int pi) {
    int s = 0;
    while (up(s + 1) <= pi) s++;
    return s;
}
// One query: log key K at index n into slot S; if untouched, count it, draw grinding bits, run C, set resume label
#define ASK(lab, bits, S, K, T, n2, C)                       \
    S = n;                                                   \
    key[n++] = K;                                            \
    if (!(T)) {                                              \
        Q++;                                                 \
        if (bits)                                            \
            while (rnd() & 1) Q++;                           \
        bud += 1 + (bits);                                   \
        C;                                                   \
        pc_ = lab;                                           \
        if (SNAP == 2 || (SNAP && n2)) SN->push_back(*this); \
    }                                                        \
    case lab:;
// Round q query of node i: per non-void slot count it, add weighted charge to bw, count types; then cN
#define NK(i, q, lab)                                                                                  \
    ASK(                                                                                               \
        lab, q == 1, N[i].s[q], qN(N[i], q), 0, q == 1, for (int c = 0; c < CB; c++) if (N[i].ty[c]) { \
            nf[2][q]++;                                                                                \
            bw += wt(N[i].pi[c]) * (1. / R + (q == 2) / 12.);                                          \
            if (q == 1) nfs[N[i].ty[c] == 3]++;                                                        \
        })                                                                                             \
    cN(i, q);
// Main line as a resumable coroutine: pc_ jumps back to the last ASK label when a snapshot is rerun
void Run::go() {
    runs++;
    switch (pc_) {
    case 0:
        // Four families f: up to two tries at a leaf proof (rounds l1-l4), then at an approval proof (a1-a3)
        for (f = 0; f < 4; f++) {
            for (tr = 0; tr < 2; tr++) {
                l1();
                ASK(1, 1, L[f].s[0], qL(L[f], 0), L[f].tch, 0, nf[0][0] += L[f].C) L[f].lk[0] = rf();
                L[f].lam[0] = L[f].tch ? G[3].b[0][13] : rnd() % R;
                l2();
                ASK(2, 1, L[f].s[1], qL(L[f], 1), L[f].tch, 0, nf[0][1] += L[f].C) L[f].lk[1] = rf();
                L[f].lam[1] = rnd() % R;
                L[f].big = rf();
                l3();
                ASK(3, 1, L[f].s[2], qL(L[f], 2), L[f].tch, 0, nf[0][2] += L[f].C) L[f].lk[2] = rf();
                pos(L[f].pos, 4);
                if (l4()) break;
            }
            for (tr = 0; tr < 2; tr++) {
                a1();
                ASK(4, 0, A[f].s[0], qA(A[f], 0), A[f].tch, 0, nf[1][0]++) A[f].lk[0] = rf();
                A[f].lam[0] = rnd() % R;
                if (!A[f].tch) A[f].big = rf();
                a2();
                ASK(5, 0, A[f].s[1], qA(A[f], 1), A[f].tch, 0, nf[1][1]++) A[f].lk[1] = rf();
                A[f].lam[1] = rnd() % R;
                A[f].pos[0] = rnd() & 1;
                A[f].pos[1] = 2 + (rnd() & 1);
                if (a3()) break;
            }
        }
        // Random shape choices for the node tree: alone drops a slot of node 1, mode3 picks node 3's layout
        alone = !A[1].ok && pr(CTL == 4 ? 1 : .1);
        mode3 = rnd() & 1;
        // Nodes 0 and 1 run rounds 0-2 in lockstep; node 2 starts as a copy of node 0 and redoes rounds 1-2
        set(0, {2, 0, 1, 1, 0, 0});
        set(1, {2 - alone, 2, 2, 3, pr(.5) ? 3 : 1, -1});
        n1(0);
        n1(1);
        root(0, 0, 1);
        NK(0, 0, 10) NK(1, 0, 11) N[2] = N[0];
        n2(0);
        n2(1);
        root(1, 0, 1);
        NK(0, 1, 12) NK(1, 1, 13) n3(0);
        n3(1);
        root(2, 0, 1);
        NK(0, 2, 14) NK(1, 2, 15) n4(0);
        n4(1);
        n2(2);
        root(1, 2, -1);
        NK(2, 1, 16) n3(2);
        root(2, 2, -1);
        NK(2, 2, 17) n4(2);
        // Top node 3 over nodes 0-2, retried once if its proof fails
        for (tr = 0; tr < 2; tr++) {
            set(3, {3, 0, 3, 1, 2 + mode3, mode3 ? 2 : 4});
            n1(3);
            root(0, 3, -1);
            NK(3, 0, 18) n2(3);
            root(1, 3, -1);
            NK(3, 1, 19) n3(3);
            root(2, 3, -1);
            NK(3, 2, 20) n4(3);
            if (N[3].ok) break;
        }
    }
    views();
}
// Check node i against view v with used-slot mask m; tallies group uses in cnt; lv>0 forbids deeper nesting
bool Run::vN(int i, int m, const View &v, int *cnt, int lv) {
    auto &r = N[i];
    int S = 0;
    // Each of the node's three logged queries must match its recomputed key
    for (int q = 0; q < 3; q++)
        if (key[r.s[q]] != qN(r, q)) return 0;
    for (int c = 0; c < CB; c++) {
        int ty = r.ty[c], ix = r.ix[c], p = r.pi[c];
        S += p;
        // Leaf slots must declare size 8, void slots 0; an unused node slot must declare at least 9
        if (ty < 3 && p != (ty ? 8 : 0)) return 0;
        if (!(m >> c & 1)) {
            if (ty == 3 && p < 9) return 0;
            continue;
        }
        // A used slot needs a type, the right name and the right native value
        if (!ty || ix < 0 || r.nm[c] != name(nkey(ty, ix)) || r.nv[c] != nat(r, c)) return 0;
        // Leaf slot: group type must match (unless CTL 4) and the view's head must open; count uses per group
        if (ty < 3) {
            if ((CTL != 4 && ty != 2 - G[ix].g) || !openH(ix, G[ix].hd[v.hd >> ix & 1])) return 0;
            cnt[ix] += 1 + 8 * (ty == 2);
        } else {
            // Node slot: declared size must equal up() of the child's used sizes, and the child must verify
            int s = 0;
            for (int e = 0; e < CB; e++)
                if (CTL != 2 || v.mc[c] >> e & 1) s += N[ix].pi[e];
            if (lv || p != up(s) || !vN(ix, v.mc[c], v, cnt, 1)) return 0;
        }
    }
    // Node is valid if some slot is used and total declared size lies in [8,256]
    return m && S >= 8 && S <= 256;
}
// Accept a view: verify top node and optional full item, then each used group's leaf and approval queries
bool Run::accept(const View &v) {
    int cnt[5] = {};
    if (v.top >= 0 && (!chkN(v.top, N[v.top].b[v.bw]) || !vN(v.top, v.m3, v, cnt, 0))) return 0;
    if (v.full) {
        if (!chkL(4, G[4].b[v.bw]) || !chkA(3, A[3].b[v.bw]) || G[4].b[v.bw][12] != A[3].b[v.bw][5]) return 0;
        cnt[4] += 9;
    }
    for (int g = 0; g < 5; g++)
        if (cnt[g]) {
            if (cnt[g] % 8 > 1) return 0;
            auto &r = L[G[g].f];
            auto &a = A[G[g].f];
            for (int q = 0; q < 3; q++)
                if (key[r.s[q]] != qL(r, q)) return 0;
            if (cnt[g] > 8)
                for (int q = 0; q < 2; q++)
                    if (key[a.s[q]] != qA(a, q)) return 0;
        }
    // Groups 0 and 1 must be used together or not at all
    return !cnt[0] == !cnt[1];
}
// True if slot c of node i leads, through the view's masks, to an untouched leaf proof
bool Run::below(int i, int c, const View &v) {
    int ix = N[i].ix[c];
    if (N[i].ty[c] < 3) return !L[G[ix].f].tch;
    for (int e = 0; e < CB; e++)
        if (v.mc[c] >> e & 1 && below(ix, e, v)) return 1;
    return 0;
}
// Record an untouched leaf occurrence: leaf item, approval item for type 2, and an entry in oc
void Run::leafocc(int ty, int gi, int par, const View &v) {
    int f = G[gi].f;
    if (L[f].tch) return;
    auto put = [&](int k, int id) {
        for (int i = 0; i < ni; i++)
            if (it[i].k == k && it[i].id == id) return;
        it[ni++] = {k, id, 0, par, 0, v.bw};
    };
    put(0, gi);
    if (ty == 2 && !A[f].tch) put(1, f);
    oc[no++] = {gi, ty == 2, par, v.bw, par < 0 ? -1 : v.hd >> gi & 1};
}
// Walk an accepted view from node i, adding slot items that lead to untouched leaves and recursing down
void Run::show(int i, int m, int par, const View &v) {
    for (int c = 0; c < CB; c++)
        if (m >> c & 1 && below(i, c, v)) {
            int x = 0;
            while (x < ni && !(it[x].k == 2 && it[x].id == N[i].src && it[x].c == c)) x++;
            if (x == ni) it[ni++] = {2, N[i].src, c, par, i, v.bw};
            if (N[i].ty[c] == 3)
                show(N[i].ix[c], v.mc[c], x, v);
            else
                leafocc(N[i].ty[c], N[i].ix[c], x, v);
        }
}
// Emit up to two views per run; skipped unless the attacker lied or with probability qo
void Run::views() {
    ni = no = nv_ = 0;
    if (!lied && !pr(qo)) return;
    // p2 set: only the second view gets a random shape; otherwise a coin picks which one does
    int sw = p2 ? 0 : rnd() & 1;
    for (int z = 0; z < 2; z++) {
        int t = (z ^ sw) ? rnd() % 6 : 0;
        View v{3, 0, {0, 0, 0}, int(rnd() & 1), 0, int(rnd() & 31)};
        auto lv = [&](int i, int c) { return !N[i].cr[c]; };
        // pcut is the chance a live slot is cut (left out of the view's mask)
        int m1 = (lv(1, 0) && !pr(pcut)) | (lv(1, 1) && !pr(pcut)) << 1;
        if (CTL == 2 && m1 == 3) m1 = 1 + z;
        // Shapes t<2: node 3 on top with chosen masks for nodes 0 and 2, optionally with the full item
        if (t < 2) {
            int p = pr(pcut) ? 9
                    : mode3  ? rnd() % 4
                             : 0,
                a = p == 0   ? 3
                    : p == 2 ? 1
                    : p == 3 ? 2
                             : 0,
                b = p < 4 && mode3 ? 3 - a : 0;
            bool ok = (!a || lv(3, 0)) && (!b || lv(3, 2));
            for (int c = 0; c < 2; c++) ok &= !((a >> c & 1 && !lv(0, c)) || (b >> c & 1 && !lv(2, c)));
            if (!ok || (CTL == 2 && (a == 3 || b == 3))) a = b = 0;
            v.mc[0] = a;
            v.mc[1] = lv(3, 1) ? m1 : 0;
            v.mc[2] = b;
            v.m3 = !!a | !!v.mc[1] << 1 | (mode3 ? !!b : lv(3, 2) && !pr(pcut)) << 2;
            v.full = !(v.m3 >> 2 & 1 && !mode3) && pr(.3) && G[4].ok && A[3].ok;
            // t=2: node 1 on top; t=3: node 0 or 2 on top with both slots; t=4: full item only; else no view
        } else if (t == 2)
            v.top = 1, v.m3 = m1;
        else if (t == 3)
            v.top = rnd() & 2, v.m3 = 3;
        else if (t == 4)
            v.top = -1, v.full = 1;
        else
            continue;
        // Store accepted views and register the spots they select
        if (accept(v)) {
            V[nv_++] = v;
            if (v.top >= 0) show(v.top, v.m3, -1, v);
            if (v.full) leafocc(2, 4, -1, v);
        }
    }
}
// Extractor context: the main run plus snapshots taken at its sampled queries
struct Ctx {
    Run r;
    vector<Run> sn;
    // Snapshot taken just after logged query s
    const Run &snap(int s) {
        for (auto &x : sn)
            if (x.n - 1 == s) return x;
        abort();
    }
};
// TMP is the scratch run reused for each rerun; IV holds inverses of small integers
Run TMP;
u IV[128];
// Thrown when one line needs too many draws
struct Cap {};
// Newton interpolation: k points (x,y) to k polynomial coefficients c over the field
void interp(int k, const int *x, const u *y, u *c) {
    u d[BW];
    memcpy(d, y, 8 * k);
    for (int j = 1; j < k; j++)
        for (int i = k - 1; i >= j; i--) d[i] = mul(sub(d[i], d[i - 1]), IV[x[i] - x[i - j]]);
    memset(c, 0, 8 * k);
    for (int i = k - 1; i >= 0; i--) {
        for (int j = k - 1; j > 0; j--) c[j] = sub(c[j - 1], mul(x[i], c[j]));
        c[0] = sub(d[i], mul(x[i], c[0]));
    }
}
// Lines to try in a stage: 1 for a single unknown, 2k for stages 0-1, (3k+1)/2 for stage 2
int lns(int k, int st) { return k == 1 ? 1 : st < 2 ? 2 * k : (3 * k + 1) / 2; }
// Read a slot item's word block (nr rows from r0, nc cols from c0) by reruns from its round-2 snapshot
bool Read(Ctx &X, int i, int r0, int nr, int c0, int nc, int nu, u *out) {
    auto &I = X.r.it[i];
    auto &n = X.r.N[I.rec];
    int s = n.s[1], co = K1 + I.c * K2 + c0;
    const Run &S = X.snap(s);
    u o[2][K2], pt[K1 + CB * K2], d[2][K2];
    // Stages: 0 reads the row part, 1 the column part, 2 the product block, each on lines indexed by x
    for (int st = 0; st < 3; st++) {
        int k = st == 0 ? nr : st == 1 ? nc : nr * nc, l = lns(k, st), got = 0, xs[BW];
        u ys[BW];
        for (int x = 1; x <= l && got < k; x++) {
            // Give up early once the remaining lines cannot supply k values
            if (got + l - x + 1 < k) return 0;
            u p = 1, e1 = x;
            for (int q = 0; q < nc; q++) d[1][q] = st ? p : 0, p = mul(p, x);
            if (st == 2) e1 = p;
            p = 1;
            for (int q = 0; q < nr; q++) d[0][q] = st != 1 ? p : 0, p = mul(p, e1);
            // In stage 2, kn is the part of the line's value already known from stages 0 and 1
            u kn = 0;
            if (st == 2) {
                for (int q = 0; q < nr; q++) kn = add(kn, mul(d[0][q], o[0][q]));
                for (int q = 0; q < nc; q++) kn = add(kn, mul(d[1][q], o[1][q]));
            }
            u nm[256], dn[256];
            long z = 0;
            // Draw along this line until two draws give equal ratios, up to nu draws
            for (int g = 0; g < nu;) {
                if (++z > 200000) throw Cap();
                // pt is the run's point (a, a') moved by a random e along this line's direction, fed to the rerun via
                // FA
                u e = 1 + rf() % (P - 1);
                memcpy(pt, n.a, 8 * K1);
                memcpy(pt + K1, n.b_, 8 * CB * K2);
                for (int q = 0; q < nr; q++) pt[r0 + q] = add(pt[r0 + q], mul(e, d[0][q]));
                for (int q = 0; q < nc; q++) pt[co + q] = add(pt[co + q], mul(e, d[1][q]));
                TMP = S;
                FA = pt;
                SNAP = 0;
                TMP.go();
                // Skip draws where the rerun does not need the same slot
                int y = TMP.occ(s, 2, I.c, 1);
                if (y < 0) continue;
                // Vote: change in omega less the known part, over e (or e^2 in stage 2)
                nm[g] = sub(sub(TMP.N[TMP.it[y].rec].om, n.om), mul(e, kn));
                dn[g] = st == 2 ? mul(e, e) : e;
                int h = 0;
                while (h < g && mul(nm[g], dn[h]) != mul(nm[h], dn[g])) h++;
                if (h < g) {
                    xs[got] = x;
                    ys[got++] = mul(nm[g], inv(dn[g]));
                    break;
                }
                g++;
            }
        }
        // Fail if too few lines voted; otherwise interpolate into o[st] or the final output
        if (got < k) return 0;
        interp(k, xs, ys, st < 2 ? o[st] : out);
    }
    return 1;
}
