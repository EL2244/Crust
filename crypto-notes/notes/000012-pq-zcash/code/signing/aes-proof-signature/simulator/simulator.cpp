// The key-free simulator and the extractor, on the reference code of suite C. run.sh adds two hooks to a build copy of
// signer.h.
#include "relation.h"

static void rnd(void *p, int n) {
    for (int i = 0; i < n; i++) ((u8 *)p)[i] = rand() >> 7;
}

// Game 2 of Theorem 3: random leaf digests, random messages, and the hash programmed at the opened leaves.
static Bytes simulate(const Rel &S, const Par &P, const D &gid, const K *pk, const u8 *m) {
    int nc = P.rows + 2, w1 = P.d + 1;
    D sid;
    auto m0 = stmt(S, gid, pk, m, sid);
    vector<vector<D>> tree(P.ht + 1);
    tree[0].resize(P.N);
    rnd(&tree[0][0], 32 * P.N);
    for (int s = 1; s <= P.ht; s++)
        for (int p = 0; p < P.N >> s; p++) tree[s].push_back(h(adr(T_NODE, s, 0, p), sid, tree[s - 1][2 * p].w));
    Bytes sig;
    Tr T;
    Out O;
    T.out = &sig;
    T.st = ch(T_ROOT, 0, 0, sid, tree[P.ht][0].w, 4 * (P.N >> P.ht));
    T.io(&T.st, 32);
    SIM = 1;
    core(S, P, T, m0, 0, 0, 0, O, pk, 0);
    SIM = 0;
    for (int p : O.J) {
        vector<K> col(24, 0);
        rnd(&col[0], 8 * P.rows); // the row values are uniform
        T.io(&col[0], 8 * P.rows);
        auto x = basis(P, p); // the checks of step 7 fix the rest of the column
        L v = L0;
        for (int i = 0; i <= P.d; i++) v += O.V[i] * x[i];
        for (int r = 0; r < P.rows; r++) v += O.at[r] * col[r];
        col[P.rows] = v.a;
        col[P.rows + 1] = v.b;
        for (int e = 0; e < P.eta; e++) col[nc + e] = dotK(&O.R[e * w1], &x[0], w1) ^ dotK(&O.G[e], &col[0], nc);
        D st = sid;
        for (int i = 0; i < 3; i++) { // the leaf's three points, ending in the digest drawn above
            D o;
            rnd(&o, 32);
            if (i == 2) o = tree[0][p];
            PROG[pkey(adr(T_LEAF, 0, i, p), st, &col[8 * i])] = o;
            st = o;
        }
    }
    vector<std::pair<int, int>> siblings;
    sibs(P, O.J, &siblings);
    for (auto s : siblings) T.io(&tree[s.first][s.second], 32);
    sig.resize(P.len, 0);
    return sig;
}

// The extractor of Section 3, on an honest commitment with 90% of the columns erased and half of the rest altered.
static bool extracts(const Rel &S, const Par &P, const D &gid, const u8 *m) {
    int nc = P.rows + 2, w1 = P.d + 1;
    alignas(8) u8 z[32], pub[32];
    rnd(z, 32);
    Bytes wires(S.nw), sig;
    S.wit(z, pub, &wires[0], 1);
    K pk[4];
    D sid;
    Out O;
    for (int j = 0; j < 4; j++) pk[j] = pack(pub + 8 * j);
    auto m0 = stmt(S, gid, pk, m, sid);
    vector<K> c(P.nr * w1);
    rnd(&c[0], 8 * c.size());
    prove(S, P, m0, sid, pub, &wires[0], c, sig, &O, pk, 0);
    vector<vector<K>> M; // d + 1 passing columns, each beside the basis at its point
    for (int p = 0; p < P.N && (int)M.size() < w1; p++) {
        if (rand() % 10) continue;
        vector<K> col(P.nr);
        column(P, &c[0], p, P.nr, &col[0]);
        if (rand() & 1) col[rand() % P.nr] ^= 1ull << rand() % 64;
        auto x = basis(P, p);
        bool pass = 1;
        for (int e = 0; e < P.eta; e++)
            pass &= col[nc + e] == (dotK(&O.R[e * w1], &x[0], w1) ^ dotK(&O.G[e], &col[0], nc));
        if (pass) {
            x.insert(x.end(), col.begin(), col.begin() + P.rows);
            M.push_back(x);
        }
    }
    for (int a = 0; a < w1; a++) { // interpolate by elimination
        int p = a;
        while (!M[p][a]) p++;
        M[p].swap(M[a]);
        K inv = kinv(M[a][a]);
        for (auto &y : M[a]) y = km(y, inv);
        for (int b = 0; b < w1; b++)
            if (b != a) {
                K f = M[b][a];
                for (size_t j = 0; j < M[a].size(); j++) M[b][j] ^= km(f, M[a][j]);
            }
    }
    Bytes a(S.nw);
    for (int s = 0; s < S.nw / 8; s++) unpack(M[P.l + s % P.k][w1 + (P.w0 + s) / P.k], &a[8 * s]);
    a.insert(a.end(), pub, pub + 32);
    a.push_back(1);
    u8 key[32]; // c_0 = 0, so the first S-box inputs are the lower half of the key
    for (int i = 0; i < 16; i++) key[i] = ev(S.x[i], &a[0]), key[16 + i] = a[480 + i];
    return !memcmp(key, z, 32);
}

int main() {
    fields();
    Rel S = relS();
    for (Par P : {Par{1, 3328, 7, 8, 15, 5, 10, 6, 107, 5}, Par{2, 1024, 6, 8, 20, 5, 0, 9, 98, 5}}) {
        P.init(S);
        D net{}, gid = P.gid(S, net);
        int accepted = 0, rejected = 0, extracted = 0;
        for (int run = 0; run < 20; run++) {
            K pk[4];
            alignas(8) u8 m[32];
            rnd(pk, 32);
            rnd(m, 32);
            Bytes sig = simulate(S, P, gid, pk, m);
            accepted += verify(S, P, gid, pk, m, sig);
            PROG.clear();
            rejected += !verify(S, P, gid, pk, m, sig);
            extracted += extracts(S, P, gid, m);
        }
        printf("N %d: simulated accepted %d/20, rejected without programming %d/20, key extracted %d/20\n", P.N,
               accepted, rejected, extracted);
    }
}
