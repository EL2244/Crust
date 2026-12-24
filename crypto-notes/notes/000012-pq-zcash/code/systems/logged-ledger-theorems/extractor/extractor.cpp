// extractor.cpp: the extractor and finders of Theorem M on the toy world; counters F1-F7 count failed proof steps.
// usage: extractor seed N ctl DL nuL nuN R pd pt pt2 pc pl pf ph pk pv ps pz phd pcut qo plt p2 pcl; ctl > 0 deletes
// one rule
#include "validator.h"
// Reruns per Read (nuL, nuN): NU[0] when the slot's child is not type 3, NU[1] when it is (node child)
int NU[2];
// Rounds per item kind: 0 = group leaf, 1 = approval proof, 2 = node slot
const int RR[3] = {3, 2, 3};
// Counters summed over all trials, printed at the end
map<string, double> Z;
// Pr: one probe; op is -1 until opened, 0 on failure; val[q] = value at round q, col = two columns read
struct Pr {
    bool occ = 0;
    int op = -1, pos[2], y;
    u val[3], col[2][2], ga[3], g, b[36];
    vector<Call> lg;
    long cost = 0;
    unique_ptr<Ctx> X;
};
// Body the reader returned for an item: group (k=0), approval (k=1) or node record (k=2)
const u *body(Run &r, Item &I) {
    return I.k == 0 ? r.G[I.id].b[I.bw] : I.k == 1 ? r.A[I.id].b[I.bw] : r.N[I.rec].b[I.bw];
}
// Copy the item's two column positions into the probe and mark it occupied
void posn(Run &r, Item &I, Pr &p) {
    memcpy(p.pos, I.k == 0 ? r.L[r.G[I.id].f].pos : I.k == 1 ? r.A[I.id].pos : r.N[I.rec].pos, 8);
    p.occ = 1;
}
// Check a body while logging hash calls; on success store it, its per-round values, ga fields and columns
void look(Run &r, Item &I, const u *b, Pr &p) {
    p.op = 0;
    if (!b) return;
    LOG = &p.lg;
    p.op = I.k == 0 ? r.chkL(I.id, b) : I.k == 1 ? r.chkA(I.id, b) : r.chkN(I.rec, b);
    LOG = 0;
    if (!p.op) return;
    memcpy(p.b, b, I.k == 0 ? 288 : I.k == 1 ? 144 : 168);
    // Per kind: field offsets of each round's value, positions of ga fields (-1 = none), start of columns
    static const int o[3][4] = {{9, 18, 22, 26}, {4, 9, 11, 11}, {0, 5, 8, 10}},
                     ga[3][3] = {{13, 21, -1}, {6, 10, -1}, {1, 6, 9}}, c0[3] = {28, 12, 14};
    u v = I.k == 1 ? b[0] : 0;
    for (int q = 0; q < 3; q++)
        p.val[q] = v = raw(v, b + o[I.k][q], o[I.k][q + 1] - o[I.k][q]),
        p.ga[q] = ga[I.k][q] < 0 ? ~0ULL : b[ga[I.k][q]];
    for (int q = 0; q < 2; q++) {
        const u *c = b + c0[I.k] + (I.k == 1 ? 3 : 4) * q;
        p.col[q][0] = c[0];
        p.col[q][1] = I.k == 1 ? 0 : c[1];
    }
    p.g = b[7];
}
// Read the word of node slot par, using NU by the type of the slot's child
bool rd(Ctx &X, int par, u *w) {
    auto &I = X.r.it[par];
    return Read(X, par, 0, K1, 0, K2, NU[X.r.N[I.rec].ty[I.c] == 3], w);
}
// Tape: independent probes at one site (snapshot s, kind k, sub-item c, round q)
struct Tape {
    Ctx *Hc;
    int s, k, c, q;
    deque<Pr> t;
    // Extend the tape to j by reruns from snapshot s; probes under a parent keep a snapshot for a later Read
    Pr &at(int j) {
        if (j > 30000) throw Cap();
        while ((int)t.size() <= j) {
            t.emplace_back();
            auto &p = t.back();
            auto X = make_unique<Ctx>();
            X->r = Hc->snap(s);
            SNAP = 1;
            SN = &X->sn;
            X->r.go();
            SNAP = 0;
            // Find the item that occupies this site in the rerun; -1 means it is absent and the probe fails
            p.y = X->r.occ(s, k, c, q);
            if (p.y < 0) {
                p.op = 0;
                continue;
            }
            auto &I = X->r.it[p.y];
            posn(X->r, I, p);
            // Top item: open with the reader's body; else keep the parent's round-2 snapshot for Read
            if (I.par < 0) {
                look(X->r, I, body(X->r, I), p);
            } else {
                int ps = X->r.N[X->r.it[I.par].rec].s[1];
                Run a = X->snap(ps);
                X->sn.clear();
                X->sn.shrink_to_fit();
                X->sn.push_back(a);
                p.X = move(X);
            }
        }
        return t[j];
    }
    // Open probe j lazily by Read at its parent, recording the reruns it cost
    Pr &op(int j) {
        auto &p = at(j);
        if (p.op < 0) {
            u w[BW];
            long c0 = runs;
            auto &I = p.X->r.it[p.y];
            bool ok = rd(*p.X, I.par, w);
            p.cost = runs - c0;
            look(p.X->r, I, ok ? w + 36 * (I.k == 1) : 0, p);
            p.X.reset();
        }
        return p;
    }
    // True if probe j opens with a body that passes Check
    bool has(int j) { return op(j).op; }
    // Index of the first opened probe (the listed one); -1 if none below cap, Cap thrown if cap > 150
    int first(int cap) {
        for (int j = 0; j < cap; j++)
            if (has(j)) return j;
        if (cap > 150) throw Cap();
        return -1;
    }
    // Find a probe with the listed round-1 value that read column x; z tells which of its two columns
    Pr *tab(int j0, int x, int &z, bool must = 0) {
        for (int j = j0, n = 0; must || (n < 80 && j < j0 + 3000); j++) {
            auto &p = at(j);
            if (p.occ && (p.pos[0] == x || p.pos[1] == x) && ++n && has(j) && p.val[0] == t[j0].val[0]) {
                z = p.pos[1] == x;
                return &p;
            }
        }
        return 0;
    }
};
// One trial: run the main line once, then run the extractor on every needed item and tally counters
void trial(map<string, double> &z) {
    Ctx Hc;
    Run &H = Hc.r;
    memset((void *)&H, 0, sizeof H);
    // Main run with snapshots taken at sites (SNAP = 2)
    SNAP = 2;
    SN = &Hc.sn;
    H.go();
    SNAP = 0;
    int m = H.ni;
    // Statistics of the main run: queries, budget, items, views, forks and cost estimates
    z["Q"] += H.Q;
    z["bud"] += H.bud;
    z["items"] += m;
    z["views"] += H.nv_;
    z["bwN"] += H.bw;
    z["recut"] += H.nv_ == 2 && H.V[0].top == 3 && H.V[1].top == 3;
    for (int e = 0; e < H.nv_; e++) {
        auto &v = H.V[e];
        z["cont"] += v.top == 3 && H.mode3 && (v.m3 & 5) == 5;
        z["full"] += v.full;
        z["sim"] += H.L[2].tch && ((v.top == 3 && v.mc[1] >> 1 & 1) || (v.top == 1 && v.m3 >> 1 & 1));
        z["cut"] += v.top == 3 && (v.m3 != 7 || v.mc[1] != 3);
    }
    for (int e = 0; e < H.no; e++) z["mark"] += H.oc[e].pair && H.A[H.G[H.oc[e].gi].f].tch;
    z["bwL"] += (H.nf[0][0] + H.nf[0][1] + H.nf[1][0] + H.nf[1][1]) / (double)R + H.nf[0][2] / 24.;
    for (int k = 0; k < 3; k++)
        for (int q = 0; q < 3; q++) z["forks"] += H.nf[k][q];
    z["colB"] += 8 * H.nf[0][0] + 4 * H.nf[1][0] + 6 * H.nf[2][0];
    z["filB"] += 3 * H.nf[0][2];
    z["rdB"] += 111. * (NU[0] * H.nfs[0] + NU[1] * H.nfs[1]);
    z["extB"] += 444. * NU[0] * H.nfs[0] + 3 * H.nf[0][2];
    // Per item: word read, Read ok, true, missed, reruns, main probe, child weight sum, true word; wit per group
    vector<array<u, BW>> W(m);
    vector<int> rk(m), tru(m), ms(m), wit(5, 0);
    vector<long> rc(m);
    vector<Pr> h(m);
    vector<double> sw(m);
    double lhs = 0;
    bool any = 0, good = 1, ext = 1;
    u wt0[5][2];
    int fi[2][5];
    // Read the word of every node slot on the main run, counting reruns
    for (int i = 0; i < m; i++)
        if (H.it[i].k == 2) {
            long c0 = runs;
            rk[i] = rd(Hc, i, W[i].data());
            z["rd"] += rc[i] = runs - c0;
            if (H.N[H.it[i].rec].ty[H.it[i].c] < 3) z["ext"] += rc[i];
        }
    // Main loop over items: open, build tapes, and test Val (D), Col (C) and Bad (B)
    for (int i = 0; i < m; i++) {
        auto &I = H.it[i];
        int k = I.k, r = RR[k];
        auto &a = h[i];
        posn(H, I, a);
        // Open with the reader's body, or the slice of the parent's word if that Read succeeded
        look(H, I, I.par < 0 ? body(H, I) : rk[I.par] ? W[I.par].data() + 36 * (k == 1) : 0, a);
        if (k < 2) fi[k][I.id] = i;
        double oc = I.par < 0 ? 0 : rc[I.par], w = k == 2 ? wt(H.N[I.rec].pi[I.c]) : 1;
        if (I.par >= 0) sw[I.par] += w - 1;
        z["devOB"] += r * oc;
        z["colOB"] += 3 * oc;
        if (!k) z["filOB"] += 3 * oc;
        // One tape per round; take the first opened probe on each (longer search when the item itself opened)
        Tape T[3];
        int j[3] = {-1, -1, -1}, hv[3];
        bool D = 0;
        for (int q = 0; q < r; q++) {
            T[q].Hc = &Hc;
            T[q].s = H.site(I, q);
            T[q].k = k;
            T[q].c = H.sub_(I);
            T[q].q = q;
            hv[q] = a.op;
            if (a.op || (k == 2 && q < 2)) j[q] = T[q].first(hv[q] ? 30001 : 150);
        }
        // con(q): listed probe at round q agrees with the listed prefix of earlier rounds
        auto con = [&](int q) {
            return j[q] >= 0 && j[0] >= 0 && T[q].t[j[q]].val[0] == T[0].t[j[0]].val[0] &&
                   (q < 2 || j[1] >= 0 && T[2].t[j[2]].val[1] == T[1].t[j[1]].val[1]);
        };
        bool C = 0, B = 0;
        int fit = 0;
        // Node slot: match table columns to a word of the source node (fit at >= 3 positions), decide true and missed
        if (k == 2) {
            auto &n = H.N[I.rec];
            auto &o = H.N[n.src];
            int nd = n.ty[I.c] == 3, wd = -1;
            if (con(1)) {
                u hd = 0;
                for (int x = 0, y; x < 6 && __builtin_popcount(fit) < 3; x++)
                    if (Pr *p = T[0].tab(j[0], x, y,
                                         a.op && a.val[0] == T[0].t[j[0]].val[0] && (x == a.pos[0] || x == a.pos[1])))
                        if (W0::fit(n.psi, p->col[y], T[1].t[j[1]].g)) fit |= 1 << x, hd = p->col[y][0];
                if (__builtin_popcount(fit) > 2)
                    for (int e = 0; e < 3; e++)
                        if (o.hw[e] == hd && o.val[e][I.c]) wd = e;
            }
            tru[i] = wd >= 0 && n.om == H.eval(n, o.W[wd]);
            ms[i] = tru[i] && !(rk[i] && !memcmp(W[i].data(), o.W[wd] + I.c * BW, 8 * BW));
            z[nd ? "misN" : "misL"] += ms[i];
            z[nd ? "falN" : "falL"] += !tru[i];
            any |= ms[i];
            // Weight accounting: false spots add w-1-Psi, misses subtract Psi; lhs > 0 later counts as F7
            {
                double ps = nd ? AA * S0(n.pi[I.c]) : 0;
                lhs += !tru[i] * (w - 1 - ps) - ms[i] * ps;
                z["fw"] += !tru[i] * (w - 1 - ps);
                z["mw"] += ms[i] * (1 + ps);
            }
            if (tru[i] && rk[i] && ms[i]) z["wrongread"]++;
        }
        // Unopened item: F2 if its parent was true and not missed
        if (!a.op) {
            if (I.par < 0 || (tru[I.par] && !ms[I.par])) z["F2"]++;
            if (k < 2) ext = 0;
            continue;
        }
        // Bad: the listed guess ga equals the challenge lam; Val: own value differs from the listed one
        const int *lam = k == 0 ? H.L[H.G[I.id].f].lam : k == 1 ? H.A[I.id].lam : H.N[I.rec].lam;
        for (int q = 0; q < r; q++) {
            if (con(q) && T[q].t[j[q]].ga[q] == (u)lam[q]) B = 1;
            if (!hv[q]) continue;
            auto &p = T[q].t[j[q]];
            z["devD"] += j[q] + 1;
            for (int x = 0; x <= j[q]; x++) z["devO"] += T[q].t[x].cost;
            if (p.val[q] != a.val[q]) {
                D = 1;
                int e = pairs(a.lg, p.lg);
                z["F4"] += !e || (k == 2 && !(e & 1));
                z["pW"] += e & 1;
                z["pC"] += e >> 1;
            }
        }
        if (hv[0]) {
            z["colD"] += j[0] + 1;
            for (int x = 0; x <= j[0]; x++) z["colO"] += T[0].t[x].cost;
        }
        // Col: compare this item's two columns with probes on the tape that read the same positions
        if (hv[0] && a.val[0] == T[0].t[j[0]].val[0]) {
            int want = 3;
            for (int x = j[0]; want; x++) {
                auto &p = T[0].at(x);
                int mk = 0;
                for (int e = 0; e < 2; e++)
                    if (p.occ && (p.pos[0] == a.pos[e] || p.pos[1] == a.pos[e])) mk |= 1 << e;
                z["colD"] += x > j[0];
                if (!(mk &= want)) continue;
                bool hs = T[0].has(x);
                if (x > j[0]) z["colO"] += p.cost;
                if (hs && p.val[0] == a.val[0]) {
                    want &= ~mk;
                    for (int e = 0; e < 2; e++)
                        if (mk >> e & 1 && memcmp(a.col[e], p.col[p.pos[1] == a.pos[e]], 16))
                            C = 1, z["F4"] += !(pairs(a.lg, p.lg) & 1), z["pW"]++;
                }
            }
        }
        // Node is Bad if fewer than 3 columns fit but both of its own positions do
        if (k == 2 && con(2) && __builtin_popcount(fit) < 3 && fit >> a.pos[0] & 1 && fit >> a.pos[1] & 1) B = 1;
        bool ff = 0;
        if (!k && !hv[2]) ext = 0;
        // Fill for group leaves: gather 3 distinct columns on the last tape and count those unlike the table
        if (!k && hv[2]) {
            int S = 0, n = 0, xs[3];
            u c[2][3];
            bool nw = 1;
            for (int x = 0; nw && n < 3; x++) {
                bool hs = T[2].has(x);
                auto &p = T[2].t[x];
                z["filD"]++;
                z["filO"] += p.cost;
                z["ext"] += p.cost + 1;
                if (hs && p.val[2] == T[2].t[j[2]].val[2])
                    for (int e = 0; e < 2; e++)
                        if (!(S >> p.pos[e] & 1)) {
                            S |= 1 << p.pos[e];
                            xs[n] = p.pos[e];
                            c[0][n] = p.col[e][0];
                            c[1][n++] = p.col[e][1];
                            break;
                        }
                if (x >= j[2] && n < 3 && (a.val[2] != T[2].t[j[2]].val[2] || (S >> a.pos[0] & 1 && S >> a.pos[1] & 1)))
                    nw = 0;
            }
            if (!nw && a.val[2] == T[2].t[j[2]].val[2] && con(2)) B = 1;
            int un = 0;
            if (j[0] >= 0 && T[2].t[j[2]].val[0] == T[0].t[j[0]].val[0])
                for (int e = 0, y; e < n; e++) {
                    Pr *p = T[0].tab(j[0], xs[e], y);
                    un += !p || p->col[y][0] != c[0][e] || p->col[y][1] != c[1][e];
                }
            z["unc"] += un;
            z["colL"] += 3 * C;
            // With 3 columns, interpolate each row at 0 from points xs+1 and test the witness relation
            if (n == 3) {
                for (int e = 0; e < 2; e++) {
                    u s = 0;
                    for (int x = 0; x < 3; x++) {
                        u nu = c[e][x], de = 1;
                        for (int y = 0; y < 3; y++)
                            if (y != x) nu = mul(nu, xs[y] + 1), de = mul(de, sub(xs[y] + 1, xs[x] + 1));
                        s = add(s, mul(nu, inv(de)));
                    }
                    wt0[I.id][e] = s;
                }
                wit[I.id] = rel(H.L[H.G[I.id].f].x, H.G[I.id].g, a.b[10], a.b[12], wt0[I.id][0], wt0[I.id][1]);
            }
            if (!wit[I.id]) ext = 0, ff = un > 0;
            z["wit"] += wit[I.id];
        }
        if (k == 1 && !haswit(a.b[5])) good = 0;
        z[k == 2 ? "badN" : "badL"] += B * w;
        z["D"] += D;
        z["C"] += C;
        // ctl deletes one rule: 5 drops Val, 6 drops Col and Fill failure, 7 drops Bad
        if (CTL == 5) D = 0;
        if (CTL == 6) C = ff = 0;
        if (CTL == 7) B = 0;
        // Caught if Val, Col or Bad; F1 counts node slots neither caught nor true
        bool ca = D || C || B;
        any |= ca || ff;
        z["cw"] += ca * (w - 1);
        lhs -= ca * (w - 1);
        z["cn"] += ca && k == 2;
        z["ff"] += ff && !ca;
        if (k == 2 && !ca && !tru[i]) z["F1"]++;
    }
    // F5: a slot's children weigh more than its Psi
    for (int i = 0; i < m; i++)
        if (H.it[i].k == 2 && sw[i] > AA * S0(H.N[H.it[i].rec].pi[H.it[i].c]) + 1e-9) z["F5"]++;
    z["F7"] += lhs > 1e-9;
    bool pp = 0, theft = 0;
    // Ports: validate each occurrence's body and compare its ports with main body, head, held or second slice
    for (int x = 0; x < H.no; x++) {
        auto &o = H.oc[x];
        int f = H.G[o.gi].f;
        u w[BW];
        if (o.par < 0)
            memcpy(w, H.G[o.gi].b[o.bw], 288), memcpy(w + 36, H.A[f].b[o.bw], 144);
        else
            memcpy(w, W[o.par].data(), 8 * BW);
        vector<Call> lg, l2;
        LOG = &lg;
        bool ok = (o.par < 0 || rk[o.par]) && H.valid(1 + o.pair, o.gi, w);
        LOG = 0;
        auto &a = h[fi[0][o.gi]];
        if (!ok || !a.op) {
            ext = 0;
            continue;
        }
        // Record a port mismatch; F4 if the two hash logs give no collision pair
        auto dif = [&](bool d, vector<Call> &p, vector<Call> &q, int ctl, const char *nm) {
            if (!d) return;
            good = 0;
            z[nm]++;
            z["F4"] += !pairs(p, q);
            if (CTL != ctl) pp = 1;
        };
        dif(w[10] != a.b[10] || w[12] != a.b[12], lg, a.lg, 9, "p2nd");
        if (o.hd >= 0) {
            u *e = H.G[o.gi].hd[o.hd];
            LOG = &l2;
            H.openH(o.gi, e);
            LOG = 0;
            dif(e[1] != a.b[10], l2, a.lg, 1, "phead");
        }
        if (o.pair) {
            if (H.A[f].tch) {
                l2.clear();
                LOG = &l2;
                H.hashA(f, H.A[f].held, 0);
                LOG = 0;
                dif(w[41] != H.A[f].held[5], lg, l2, 8, "pheld");
            } else if (h[fi[1][f]].op)
                dif(w[41] != h[fi[1][f]].b[5], lg, h[fi[1][f]].lg, 9, "p2nd");
        }
        // Theft: group with g == 0 whose port has no witness and is not a held port
        if (!H.G[o.gi].g && !haswit(a.b[12]) && !(o.pair && H.A[f].tch && H.A[f].held[5] == a.b[12])) theft = 1;
    }
    // Totals: F3 = not explained and nothing caught, F6 = theft with nothing caught
    if (pp) ext = 0, any = 1;
    good &= ext;
    z["N"]++;
    if (m) {
        z["used"]++;
        z["expl"] += good;
        z["any"] += any;
        z["F3"] += !good && !any;
        z["theft"] += theft;
        z["F6"] += theft && !any;
    }
}
// Parse seed, trials, ctl, DL, nuL, nuN, R and 17 world parameters pd..pcl
int main(int, char **v) {
    S_ = atoll(v[1]) * 0x100000001b3ULL;
    int N = atoi(v[2]);
    CTL = atoi(v[3]);
    DL = atoi(v[4]);
    NU[0] = atoi(v[5]);
    NU[1] = atoi(v[6]);
    R = atoi(v[7]);
    double *p[] = {&pd, &pt, &pt2, &pc, &pl, &pf, &ph, &pk, &pv, &ps, &pz, &phd, &pcut, &qo, &plt, &p2, &pcl};
    for (int i = 0; i < 17; i++) *p[i] = atof(v[8 + i]);
    HI = inv(HA);
    for (int i = 1; i < 128; i++) IV[i] = inv(i);
    // alpha for each NU from a max over t in (0,1), scaled by a constant sum
    double al[2];
    for (int e = 0; e < 2; e++) {
        double f = 0;
        for (int i = 1; i <= 9999; i++) {
            double t = i * 1e-4;
            f = max(f, t * pow(1 - t, NU[e] - 2) * (1 + (NU[e] - 1) * t));
        }
        al[e] = f * (12 / 7. + 1.8 + 81 / 28.);
    }
    // alpha0 = alpha_L/8; require alpha_N below the least slot margin over sizes 16..44
    AA = al[0] / 8;
    double mn = 9;
    for (int s = 16; s <= 44; s++) mn = min(mn, AA * (up(s) - s) / (1 + AA * s));
    if (al[1] > mn) return printf("nuN too small %.3f > %.3f\n", al[1], mn);
    // Run N trials, counting those stopped by Cap, then print all counters
    for (int t = 0; t < N; t++) {
        map<string, double> z;
        try {
            trial(z);
            for (auto &e : z) Z[e.first] += e.second;
        } catch (Cap) {
            LOG = 0;
            Z["cap"]++;
        }
    }
    Z["alL"] = al[0];
    Z["alN"] = al[1];
    Z["runs"] = runs;
    for (auto &e : Z) printf("%s=%.6g ", e.first.c_str(), e.second);
    puts("");
}
