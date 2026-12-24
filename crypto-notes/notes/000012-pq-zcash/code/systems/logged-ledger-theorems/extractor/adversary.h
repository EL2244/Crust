// adversary.h: the adversary as a coroutine over G's fork points, and the simulator; declares the validator
#include "world.h"
// More chances: node 3 retries after a failed check (pt2) or lies (plt), group 4 opens twice (p2), a climb is reopened
// (pcl)
double pt2, plt, p2, pcl;
struct Run;
vector<Run> *SN;
int SNAP;
// FA: if set, the next node point (a,a') is copied from it instead of drawn at random
const u *FA;
// One attacker run over leaf records L, groups G, approvals A, nodes N, views V and items it
struct Run : W0 {
    int pc_, f, tr, k, lied, nv_, ni, no, alone, mode3;
    View V[2];
    Item it[24];
    Occ oc[12];
    u old[5][5];
    // tops: for each of n leaves, hash the pair of column hashes (width w) into a top t[s]
    void tops(int tc, int tn, u *col, int w, int n, u *t) {
        for (int s = 0; s < n; s++) t[s] = H(tn, {H(tc, col + 2 * s * w, w), H(tc, col + (2 * s + 1) * w, w)});
    }
    // seedG: set a group's seed (fake one ignores record x); resample until port bit b[12] equals vic
    void seedG(GR &g, u *b, bool fake) {
        u f6[6];
        b[20] = fake ? rf() : add(L[g.f].x, g.g);
        do {
            b[19] = rf();
            tuple_(b[19], b[20], f6);
            b[12] = raw(PC_, {f6[0], f6[3]});
        } while ((int)(b[12] & 1) != g.vic);
        b[10] = raw(Y_, {f6[0]});
    }
    // dig(i): round-i digests of the record's groups, cross-linked, and the record's cut digest d[i]
    void dig(int i) {
        auto &r = L[f];
        int a = f ? f + 1 : 0;
        u no = rf(), c[2] = {0, 0};
        for (int g = 0; g < r.C; g++) {
            u *b = G[a + g].b[0];
            c[g] = b[3 * i + 2] = i ? H(CH + i, {b[3 * i - 1], H(MS + i, b + 14 + 4 * i, 4)})
                                    : H(C1, {b[9], r.x, b[10], H(RT, b + 11, 7)});
        }
        for (int g = 0; g < r.C; g++) G[a + g].b[0][3 * i] = no, G[a + g].b[0][3 * i + 1] = c[!g];
        r.d[i] = top(i, 0, no, c[1], c[0]) & CUT;
    }
    // reclimb: second opening of the round-i climb so it still reaches the record digest d[i]
    void reclimb(GR &g, u *b, int i) {
        u c = b[3 * i + 2], s = b[3 * i + 1];
        b[3 * i] = first(TP + 1 + i, {0, g.g & 1 ? s : c, g.g & 1 ? c : s}, other(L[g.f].d[i]));
    }
    // head: copy a group's five head fields (b9, b10, root hash, b0, b1) into h
    void head(GR &g, const u *b, u *h) {
        h[0] = b[9];
        h[1] = b[10];
        h[2] = H(RT, b + 11, 7);
        h[3] = b[0];
        h[4] = b[1];
    }
    // l1: leaf round 1; draw record x, touched flag (pz), groups, victim bit (pv), seeds, columns, digest
    void l1() {
        auto &r = L[f];
        r.C = f ? 1 : 2;
        if (!tr) r.x = rf(), r.tch = f == 2 && pr(pz);
        for (int g = 0; g < r.C; g++) {
            auto &q = G[(f ? f + 1 : 0) + g];
            q.f = f;
            q.g = g;
            q.vic = !g && pr(pv);
            u *b = q.b[0], t[6];
            for (int i = 0; i < 36; i++) b[i] = rf();
            seedG(q, b, pr(pk) || r.tch);
            b[13] = rnd() % R;
            tuple_(b[19], b[20], t);
            // hf (prob ph): most columns are random instead of evaluations of the seed tuple
            bool hf = pr(ph);
            for (int p = 0; p < 8; p++) {
                q.col[p][0] = rf();
                bool j = hf && p != 1 && p != 4 && (p != 7 || tr);
                q.col[p][1] = j ? rf() : ev3(t, p + 1);
                q.col[p][2] = j ? rf() : ev3(t + 3, p + 1);
            }
            tops(CL, ND, q.col[0], 3, 4, b + 14);
        }
        dig(0);
    }
    // l2: leaf round 2; save old heads, and with prob pd reopen the group in one of three ways with lam[0]
    void l2() {
        auto &r = L[f];
        for (int g = 0; g < r.C; g++) {
            int gi = (f ? f + 1 : 0) + g;
            auto &q = G[gi];
            u *b = q.b[0];
            head(q, b, old[gi]);
            if (!r.tch && pr(pd)) {
                int v = rnd() % 3;
                u rt = old[gi][2];
                if (v == 2)
                    seedG(q, b, 0);
                else
                    b[13] = r.lam[0];
                if (v == 1) {
                    b[12] = rf() & ~1ULL;
                    b[11] = first(RT, b + 11, 7, rt);
                } else {
                    if (!v && pr(.5)) b[10] = rf();
                    b[2] = H(C1, {b[9], r.x, b[10], H(RT, b + 11, 7)});
                    reclimb(q, b, 0);
                }
            }
            // A fresh guess of the bad challenge of round 2, then the digest of that round
            b[21] = rnd() % R;
        }
        dig(1);
    }
    // l3: leaf round 3; maybe (pd) reopen message hash or climb, then set combined evaluations b[23..25]
    void l3() {
        auto &r = L[f];
        for (int g = 0; g < r.C; g++) {
            auto &q = G[(f ? f + 1 : 0) + g];
            u *b = q.b[0], t[6];
            if (!r.tch && pr(pd)) {
                u ms = H(MS + 1, b + 18, 4);
                b[21] = r.lam[1];
                if (pr(.5))
                    b[18] = first(MS + 1, b + 18, 4, ms);
                else
                    b[5] = H(CH + 1, {b[2], H(MS + 1, b + 18, 4)}), reclimb(q, b, 1);
            }
            tuple_(b[19], b[20], t);
            for (int i = 0; i < 3; i++) b[23 + i] = add(t[i], mul(r.big, t[3 + i]));
        }
        dig(2);
    }
    // recol: replace opened column q by one matching b[23..] under r.big, as a second opening of its hash
    void recol(LR &r, u *b, int q) {
        u *c = b + 27 + 4 * q, l = H(CL, c, 3);
        c[2] = rf();
        c[1] = sub(ev3(b + 23, r.pos[q] + 1), mul(r.big, c[2]));
        c[0] = first(CL, c, 3, l);
    }
    // l4: leaf round 4; open columns at pos, tamper (pc), check, build second body e and heads hd
    bool l4() {
        auto &r = L[f];
        bool all = 1;
        for (int g = 0; g < r.C; g++) {
            int gi = (f ? f + 1 : 0) + g;
            auto &q = G[gi];
            u *b = q.b[0], *e = q.b[1];
            for (int z = 0; z < 2; z++) {
                int p = r.pos[z];
                u *c = b + 27 + 4 * z;
                memcpy(c, q.col[p], 24);
                c[3] = H(CL, q.col[p ^ 1], 3);
                if (pr(add(c[1], mul(r.big, c[2])) == ev3(b + 23, p + 1) ? pc / 3 : pc)) recol(r, b, z);
            }
            all &= q.ok = chkL(gi, b);
            // e: second body of the group, tampered with probs pc, pd, p2; reverted if it fails chkL
            memcpy(e, b, 288);
            if (pr(pc)) recol(r, e, rnd() & 1);
            if (pr(pd)) reclimb(q, e, rnd() % 3);
            if (pr(pd)) {
                u rt = H(RT, e + 11, 7);
                e[12] ^= 2;
                e[11] = first(RT, e + 11, 7, rt);
            }
            if (gi == 4 && pr(p2)) {
                u rt = H(RT, e + 11, 7);
                e[12] ^= 2;
                e[13] = r.lam[0];
                e[11] = first(RT, e + 11, 7, rt);
            }
            if (!chkL(gi, e)) memcpy(e, b, 288);
            // Heads hd[0] and hd[1] start equal; pcl reopens the main body, phd replaces hd[1]
            head(q, b, q.hd[0]);
            memcpy(q.hd[1], q.hd[0], 40);
            if (!r.tch && pr(pcl)) reclimb(q, b, 0), recol(r, b, 0), recol(r, b, 1), memcpy(e, b, 288);
            // With prob phd, hd[1] becomes the old head or a second opening of C1 with a new b[10]
            if (pr(phd)) {
                u *h = q.hd[1];
                if (pr(.5))
                    memcpy(h, old[gi], 40);
                else
                    h[1] = rf(), h[0] = first(C1, {0, r.x, h[1], h[2]}, b[2]);
            }
        }
        return all;
    }
    // a1: approval round 1; touched if leaf touched or (ps) no witness; columns hold CERT, big or random
    void a1() {
        auto &r = A[f];
        auto &g = G[f ? f + 1 : 0];
        u *b = r.b[0], p = g.b[0][12];
        if (!tr) r.m = rf();
        r.tch = L[f].tch || (!haswit(p) && pr(ps));
        for (int i = 0; i < 18; i++) b[i] = rf();
        r.big = rf();
        b[5] = r.tch && pr(phd) ? rf() | 1 : p;
        b[6] = rnd() % R;
        bool hf = !r.tch && pr(ph);
        for (int i = 0; i < 4; i++)
            r.col[i][0] = rf(), r.col[i][1] = r.tch ? r.big : haswit(p) && !(hf && i & 1) ? raw(CERT, {p, r.m}) : rf();
        tops(AC, AN, r.col[0], 2, 2, b + 7);
        b[1] = H(AR_, b + 4, 5);
        b[3] = H(A1, {b[0], r.m, b[1]});
        r.d[0] = b[3] & CUT;
        memcpy(r.held, b, 72);
    }
    // reA: reopen approval digests: v=0 root fields, else b[0] (v=2 aims at other(d[0]))
    void reA(AP &r, u *b, int v) {
        if (v == 0)
            b[4] = first(AR_, b + 4, 5, b[1]);
        else {
            b[1] = H(AR_, b + 4, 5);
            if (v == 2) b[3] = other(r.d[0]);
            b[0] = first(A1, {0, r.m, b[1]}, b[3]);
        }
    }
    // a2: approval round 2; maybe (pd) reopen with lam[0]; compute digest d[1]
    void a2() {
        auto &r = A[f];
        u *b = r.b[0];
        if (!r.tch && pr(pd)) b[6] = r.lam[0], reA(r, b, rnd() % 3);
        b[10] = rnd() % R;
        b[2] = H(AM, b + 9, 2);
        r.d[1] = H(A2, {b[2], b[3]}) & CUT;
    }
    // a3: open approval columns, patch them (pc), restore port, maybe reopen round 2 if check fails
    bool a3() {
        auto &r = A[f];
        u *b = r.b[0], *e = r.b[1], p = G[f ? f + 1 : 0].b[0][12];
        for (int z = 0; z < 2; z++) {
            u *c = b + 11 + 3 * z;
            memcpy(c, r.col[r.pos[z]], 16);
            c[2] = H(AC, r.col[r.pos[z] ^ 1], 2);
            if (c[1] != r.big && pr(pc)) {
                u l = H(AC, c, 2);
                c[1] = r.big;
                c[0] = first(AC, c, 2, l);
            }
        }
        if (b[5] != p && r.tch) b[5] = p, reA(r, b, rnd() & 1);
        if (!chkA(f, b) && pr(pd)) {
            b[10] = r.lam[1];
            if (pr(.5)) b[2] = first(A2, {0, b[3]}, other(r.d[1]));
            b[9] = first(AM, b + 9, 2, b[2]);
        }
        // Second approval body follows the port of the group's second body
        memcpy(e, b, 144);
        u p1 = G[f ? f + 1 : 0].b[1][12];
        if (p1 != p) e[5] = p1, e[6] = r.lam[0], reA(r, e, 0);
        return r.ok = chkA(f, b);
    }
    // n1(i): node round 1; slot names, sizes pi, three words W, their hashes hw, validity, columns
    void n1(int i) {
        auto &r = N[i];
        r.src = i;
        u *b = r.b[0];
        for (int c = 0; c < CB; c++) {
            int ty = r.ty[c], ix = r.ix[c];
            r.nm[c] = !ty ? 0 : ix < 0 ? rf() : name(nkey(ty, ix));
            // pi: slot size; 0 void, 8 for leaf types, random if dangling, else grown from the child's sizes
            r.pi[c] = !ty        ? 0
                      : ty < 3   ? 8
                      : ix < 0   ? 9 + rnd() % 20
                      : CTL == 2 ? up(8)
                                 : up(N[ix].pi[0] + N[ix].pi[1] + N[ix].pi[2]) - pr(.03);
            for (int w = 0; w < 3; w++) {
                u *x = r.W[w] + c * BW;
                int v = w == 1;
                if (w)
                    memcpy(x, r.W[0] + c * BW, 8 * BW);
                else
                    for (int j = 0; j < BW; j++) x[j] = ty ? rf() : 0;
                if (ty && ix >= 0 && w < 2) {
                    if (ty == 3)
                        memcpy(x, N[ix].b[v], 168);
                    else {
                        memcpy(x, G[ix].b[v], 288);
                        if (ty == 2) memcpy(x + 36, A[G[ix].f].b[v], 144);
                    }
                }
            }
        }
        // Word 1 and word 2 each differ from word 0 in one random entry
        r.W[1][rnd() % CB * BW + 53] = rf();
        r.W[2][rnd() % 2 * BW + 1] = rf();
        for (int w = 0; w < 3; w++) {
            r.hw[w] = raw(HW, r.W[w], CB * BW);
            for (int c = 0; c < CB; c++)
                r.val[w][c] = r.ty[c] && r.ix[c] >= 0 && (CTL == 10 || valid(r.ty[c], r.ix[c], r.W[w] + c * BW));
        }
        // m, o: which word each column commits; pk and ph make columns commit other words
        int m = pr(pk) ? 2 : 0, o = pr(ph) ? 1 : m;
        u ad[3] = {rf(), rf(), rf()};
        for (int p = 0; p < 6; p++) {
            int w = p == 0 || p == 3 ? m : o;
            r.col[p][0] = rf();
            r.col[p][1] = r.hw[w];
            r.col[p][2] = ad[w];
        }
        b[0] = rf();
        b[1] = rnd() % R;
        tops(NC, NN, r.col[0], 3, 3, b + 2);
    }
    // devN: reopen node message i with the guess ga, sometimes through a second opening of the shared root
    void devN(NR &r, u *b, int i, u ga) {
        static const int o[] = {0, 5, 8, 10};
        int n = o[i + 1] - o[i];
        u *m = b + o[i], h = H(NM + i, m, n);
        m[1] = ga;
        if (CTL == 11) return;
        if (r.dep[i] && pr(.5)) {
            if (r.j[i]) {
                m[0] = rf();
                b[10 + i] = first(SH + i, {0, H(NM + i, m, n)}, r.rt[i]);
                return;
            }
            b[10 + i] = rf();
            h = first(SH + i, {0, b[10 + i]}, r.rt[i]);
        }
        m[0] = first(NM + i, m, n, h);
    }
    // root: set shared root of message i for node a, paired with node z when z>=0
    void root(int i, int a, int z) {
        static const int o[] = {0, 5, 8, 10};
        u h = H(NM + i, N[a].b[0] + o[i], o[i + 1] - o[i]);
        N[a].dep[i] = z >= 0;
        N[a].j[i] = 0;
        N[a].rt[i] = h;
        N[a].b[0][10 + i] = 0;
        if (z < 0) return;
        u g = H(NM + i, N[z].b[0] + o[i], o[i + 1] - o[i]);
        N[z].dep[i] = N[z].j[i] = 1;
        N[a].rt[i] = N[z].rt[i] = H(SH + i, {h, g});
        N[a].b[0][10 + i] = g;
        N[z].b[0][10 + i] = h;
    }
    // n2: node round 2; maybe deviate (pt on node 3, else pd); take word tw from a column; fit value b[7]
    void n2(int i) {
        auto &r = N[i];
        u *b = r.b[0];
        if (pr(i == 3 ? pt : pd)) devN(r, b, 0, r.lam[0]);
        u *c = r.col[rnd() % 6];
        r.tw = 0;
        while (r.hw[r.tw] != c[1]) r.tw++;
        if (pr(pc)) r.tw = rnd() % 3;
        b[5] = rf();
        b[6] = rnd() % R;
        b[7] = add(raw(FIT, {c[1]}), mul(r.psi, c[2]));
    }
    // n3: evaluation om of the chosen word; with prob pl (plt on node 3) lie and set lied
    void n3(int i) {
        auto &r = N[i];
        u *b = r.b[0];
        if (pr(i == 3 ? pt : pd)) devN(r, b, 1, r.lam[1]);
        r.om = eval(r, r.W[r.tw]);
        if (pr(i == 3 && plt ? plt : pl)) lied = 1, r.om = pr(.5) ? rf() : eval(r, r.W[(r.tw + 1) % 3]);
        b[8] = rf();
        b[9] = rnd() % R;
    }
    // n4: open node columns, patch to chosen word, set cuts and native values, check, build second body
    void n4(int i) {
        auto &r = N[i];
        u *b = r.b[0];
        for (int z = 0; z < 2; z++) {
            u *c = b + 13 + 4 * z;
            int p = r.pos[z];
            memcpy(c, r.col[p], 24);
            c[3] = H(NC, r.col[p ^ 1], 3);
            if (pc > 0 && (c[1] != r.hw[r.tw] || !fit(r.psi, c + 1, b[7]))) {
                u l = H(NC, c, 3);
                c[1] = r.hw[r.tw];
                c[2] = mul(sub(b[7], raw(FIT, {c[1]})), inv(r.psi));
                c[0] = first(NC, c, 3, l);
            }
        }
        for (int c = 0; c < CB; c++) {
            // cr: slot cut if dangling or, with prob pf, its word is invalid; cut slots get random native values
            r.cr[c] = r.ty[c] && (r.ix[c] < 0 || (!r.val[r.tw][c] && pr(pf)));
            r.nv[c] = r.cr[c] ? rf() : nat(r, c);
        }
        // On failed check, retry with a reopened message 2 (prob pt2 on node 3, else pd)
        if (!(r.ok = chkN(i, b)) && pr(i == 3 ? pt2 : pd)) devN(r, b, 2, r.lam[2]), r.ok = chkN(i, b);
        memcpy(r.b[1], b, 168);
        if (pr(pd)) devN(r, r.b[1], 2, rnd() % R);
        if (!chkN(i, r.b[1])) memcpy(r.b[1], b, 168);
    }
    // pos: pick two distinct column pairs among s, with a random side of each
    void pos(int *p, int s) {
        int a = rnd() % s, b = rnd() % (s - 1);
        if (b >= a)
            b++;
        else
            swap(a, b);
        p[0] = 2 * a + (rnd() & 1);
        p[1] = 2 * b + (rnd() & 1);
    }
    // cN: challenges of node i at round q: link, bad challenge lam, psi, point (a,b_) or column positions
    void cN(int i, int q) {
        auto &r = N[i];
        r.lk[q] = rf();
        r.lam[q] = rnd() % R;
        if (!q) r.psi = 1 + rf() % (P - 1);
        if (q == 2) pos(r.pos, 3);
        if (q == 1) {
            if (FA)
                memcpy(r.a, FA, 8 * K1), memcpy(r.b_, FA + K1, 8 * CB * K2), FA = 0;
            else {
                for (u &x : r.a) x = rf();
                for (u &x : r.b_) x = rf();
            }
        }
    }
    // set: assign (type, index) pairs to node i's slots in order
    void set(int i, initializer_list<int> t) {
        int c = 0;
        for (auto x = t.begin(); x != t.end(); x += 2, c++) N[i].ty[c] = x[0], N[i].ix[c] = x[1];
    }
    // Defined in validator.h
    void go();
    void views();
    bool vN(int i, int m, const View &v, int *cnt, int lv);
    bool accept(const View &v);
    bool below(int i, int c, const View &v);
    void show(int i, int m, int par, const View &v);
    void leafocc(int ty, int gi, int par, const View &v);
    // nf: forks by kind and round (times groups or slots); nfs: slots at round 2 over leaves, nodes
    int nf[3][3], nfs[2], bud;
    double bw;
    // site: site index at round q of an item by kind (0 leaf group, 1 approval, else node)
    int site(const Item &I, int q) { return I.k == 0 ? L[G[I.id].f].s[q] : I.k == 1 ? A[I.id].s[q] : N[I.rec].s[q]; }
    // sub_: group number for leaf items, slot c otherwise
    int sub_(const Item &I) { return I.k == 0 ? G[I.id].g : I.c; }
    // occ: index of the item of kind k and sub c at site s of round q, or -1
    int occ(int s, int k, int c, int q) {
        for (int i = 0; i < ni; i++)
            if (it[i].k == k && sub_(it[i]) == c && site(it[i], q) == s) return i;
        return -1;
    }
};
