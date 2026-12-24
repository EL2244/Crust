// The front end without cuts (Section B.2); included by front.c.
static int whole_run(Tr *t) {
    int P = !t->ver, R = fr_real;
    static F *a[NTY], *b[NTY], *T[3], *E[2], *ee[NTY];
    F ck[NTY], c[8], co[512], r[40], eg[32];
    if (!T[0]) {
        for (int i = 0; i < 3; i++) T[i] = big(512L * n);
        for (int i = 0; i < NTY; i++) a[i] = big(16L * n), b[i] = big(16L * n), ee[i] = big(16L << LE);
        E[0] = big(16L * n);
        E[1] = big(16L * n);
    }
    header(t);
    kb_commit(t, fr_in);
    lap(2);
    for (int i = 0; i < R; i++) tr_pub(t, PL[i].name, 32);
    for (int k = 0; k < NTY; k++) {
        tr_xof(t, 5, co, LN + pk->ncoin[k]);
        pk_coins(k, co + LN);
        if (!k) kb_keel(t, fr_in), lap(3);
        int lgg = lg(pk->ng[k]), G = 1 << lgg, ne = pk->ne[k], le = lg(ne), m = (ne + 15) & ~15;
        eqh(co, LN, E[0]);
        F v = F0;
        // cubic rounds on w A B, over the slots and then the gates; index g n + i reversed so that the high bits are
        // the slot's
        for (int i = 0; i < n; i++) {
            F *w = T[0] + i * G;
            memset(w, 0, 16 * G);
            if (P) {
                if (!(i & 7)) fr_words(i / 8, AB, OB);
                memset(T[1] + i * G, 0, 16 * G);
                memset(T[2] + i * G, 0, 16 * G);
                pk_products(k, H[i], AB + (long)(i & 7) * AS, w, T[1] + i * G, T[2] + i * G);
            } else
                pk_omega(k, H[i], w);
            for (int g = 0; g < G; g++) {
                w[g] = fm(w[g], E[0][i]);
                if (P) v = fx(v, fm(w[g], fm(T[1][i * G + g], T[2][i * G + g])));
            }
        }
        if (P && !k && fr_shift == 2) v = fx(v, err);
        snd(t, &v, 1, k);
        F x = v;
        for (int j = 0; j < LN + lgg; j++) {
            int h = n * G >> (j + 1);
            c[0] = c[1] = c[2] = F0;
            if (P)
                for (int i = 0; i < h; i++) cub3(c, DL(T[0]), DL(T[1]), DL(T[2]));
            snd(t, c, 3, 10 + k + 3 * (j > 0));
            r[j] = tr_ch(t, 2);
            x = cub(x, c, r[j]);
            for (int u = 0; u < (P ? 3 : 1); u++) sfold(T[u], h, r[j]);
        }
        c[0] = T[1][0];
        c[1] = T[2][0];
        snd(t, c, 2, 20 + k);
        if (!P && !(fr_drop & 32) && !fe(x, fm(T[0][0], fm(c[0], c[1])))) return -6;
        F mu = tr_ch(t, 1), m2 = fs(mu);
        v = fx(v, fx(fm(mu, c[0]), fm(m2, c[1])));
        eqh(r, LN, E[1]);
        eqh(r + LN, lgg, eg);
        views(k, eg);
        lap(4);
        for (int j = 0; j < le; j++) {
            int y = m;
            c[0] = c[1] = F0;
            if (P)
                for (int i = 0; i < n; i++) {
                    F s[2];
                    if (!j) {
                        if (!(i & 7)) fr_words(i / 8, AB, OB);
                        first(k, i, 0, E[0][i], fm(mu, E[1][i]), fm(m2, E[1][i]), 0);
                        _mm_sfence();
                        if (fr_shift == 1 && !k) err = fx(i ? err : v, fdot(W + (long)i * NEP, D_ + (long)i * NEP, m));
                    }
                    y = qround(i, j, m, r + j, s);
                    c[0] = fx(c[0], s[0]);
                    c[1] = fx(c[1], s[1]);
                }
            m = y;
            snd(t, c, 2, 30 + k);
            r[j] = tr_ch(t, 1);
            v = qnext(v, c, r[j]);
            if (!j) lap(5);
        }
        lap(6);
        ck[k] = v;
        eql(r, le, ee[k]);
        if (!P) pk_point(k, r, ee[k]);
        for (int i = 0; i < n; i++)
            if (P) {
                F *w = W + (long)i * NEP, *d = D_ + (long)i * NEP, *y = r + le;
                a[k][i] = qend(w, le, y);
                b[k][i] = qend(d, le, y);
            } else
                a[k][i] = pk_fold(k, H[i], E[0][i], fm(mu, E[1][i]), fm(m2, E[1][i]), 0);
        lap(1 + 9 * P);
    }
    // links and slots
    F z[40], *wi = T[0], *wo = T[0] + n, *li = T[1], *lo = T[1] + n, v = F0;
    tr_xof(t, 5, z, LN + NTY + 6);
    if (fr_drop & 4) memset(z + LN + NTY + 2, 0, 64);
    F *ga = z + LN, eta_ = ga[NTY], et1 = ga[NTY + 1], *ml = ga + NTY + 2;
    eqh(z, LN, E[0]);
    for (int k = 0; k < NTY; k++) {
        v = fx(v, fm(ga[k], ck[k]));
        for (int i = 0; i < n; i++) a[k][i] = fm(a[k][i], ga[k]);
    }
    for (int i = 0; i < n; i++) {
        int f = !PL[i].index, l = PL[i].index + 1 == PL[i].cells;
        wi[i] = i >= R ? F0 : f ? fm(et1, E[0][i]) : fm(eta_, E[0][i - 1]);
        wo[i] = i >= R ? F0 : fm(eta_, E[0][i]);
        if (i < R && f) v = fx(v, fm(wi[i], dot4(ml, PL[i].start)));
        if (i < R && l) v = fx(v, fm(wo[i], dot4(ml, PL[i].end)));
        if (P) li[i] = link(i, pk->lk_in, ml), lo[i] = link(i, pk->lk_out, ml);
    }
    F *L[NTY + 2], *M[NTY + 2];
    for (int k = 0; k < NTY; k++) L[k] = a[k], M[k] = b[k];
    L[NTY] = wi;
    L[NTY + 1] = wo;
    M[NTY] = li;
    M[NTY + 1] = lo;
    for (int j = 0; j < LN; j++) {
        int h = n >> (j + 1);
        c[0] = c[1] = F0;
        if (P)
            for (int u = 0; u < NTY + 2; u++)
                for (int i = 0; i < h; i++)
                    c[0] = fx(c[0], fm(L[u][i], M[u][i])),
                    c[1] = fx(c[1], fm(fx(L[u][i], L[u][h + i]), fx(M[u][i], M[u][h + i])));
        snd(t, c, 2, 40 + j);
        rcl[j] = tr_ch(t, 1);
        v = qnext(v, c, rcl[j]);
        for (int u = 0; u < NTY + 2; u++) {
            sfold(L[u], h, rcl[j]);
            if (P) sfold(M[u], h, rcl[j]);
        }
    }
    if (P)
        for (int u = 0; u < NTY + 2; u++) c[u] = fx(M[u][0], fr_lie == 60 + u ? F1 : F0);
    if (P && fr_mend >= 0)
        c[fr_mend] = fx(c[fr_mend], fm(fx(v, ({
                                              F s = F0;
                                              for (int u = 0; u < NTY + 2; u++) s = fx(s, fm(L[u][0], c[u]));
                                              s;
                                          })),
                                       finv(L[fr_mend][0])));
    tr_send(t, c, NTY + 2);
    for (int u = 0; u < NTY + 2; u++) v = fx(v, fm(L[u][0], c[u]));
    if (!P && !(fr_drop & 8) && !fz(v)) return -7;
    F g[8];
    tr_xof(t, lg(pk->nfix + 2), g, NTY + 3);
    if (fr_drop & 16) g[fr_mend] = F0;
    uzero();
    v = F0;
    for (int u = 0; u < NTY + 2; u++) v = fx(v, fm(g[u], c[u]));
    for (int k = 0; k < NTY; k++) v = fx(v, addv(k, ee[k], g[k]));
    add4(ABS, pk->lk_in, g[NTY], ml);
    add4(ABS, pk->lk_out, g[NTY + 1], ml);
    return finish(t, v, g[NTY + 2]) ? 1 : -10 - kb_why;
}
