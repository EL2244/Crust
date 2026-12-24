// The front end with cuts (Section A.2); included by front.c.
// Names: eta[n+i] for slot i, in heap order, zero on pads. Weights: AT[n/8+j] for the leaf of slots 8j..8j+7, in heap
// order.
static const u8 *cut_p, *cut_e;
static void gname(int i) {
    u8 m[72], o[48];
    memcpy(m, salt, 32);
    memcpy(m + 32, PL[i].name, 32);
    memcpy(m + 64, &i, 4);
    m[68] = 0xC1;
    b3t(o, 48, m, 69);
    memcpy(eta[n + i], o, 32);
    RM[i] = ld(o + 32, 16);
}
static void nname(int x) {
    u8 m[65];
    memcpy(m, eta[2 * x], 64);
    m[64] = 0xC2;
    if ((x << (LN - 31 + __builtin_clz(x))) - n >= fr_real)
        memset(eta[x], 0, 32);
    else
        b3t(eta[x], 32, m, 65);
}
static void nweight(int x) {
    if (x >= n / 8)
        ob_hash((u64 *)(AV + 8 * (x - n / 8)), 16, D_WGT, AT[x], -1);
    else
        ob_hash(AT[2 * x], 16, x > 1 ? D_ND : D_WGT + 1, AT[x], -1);
}
// visits node x. md 0: writes the cut; 1: reads the names; 2: reads the weights. A dead subtree of at least 8 slots
// shows a node of each tree, another dead slot its name and weight
static int walk(int x, const u8 *live, int md, u8 **o) {
    int k = LN - 31 + __builtin_clz(x), a = (x << k) - n, any = 0;
    if (a >= fr_real) {
        if (md == 1) memset(eta[x], 0, 32);
        if (md == 2) {
            memset(AV + a, 0, 16 << k);
            if (k >= 3)
                for (int d = k - 3; d >= 0; d--) nweight(x << d), memcpy(AT[(x << d) + (d > 0)], AT[x << d], 64);
        }
        return 1;
    }
    for (int i = a; i < a + (1 << k) && i < fr_real; i++) any |= live[i];
    if (!any && (k >= 3 || !k)) {
        int w = k ? 96 : 48;
        if (!md) {
            memcpy(*o, eta[x], 32);
            memcpy(*o + 32, k ? (void *)AT[x] : AV + a, w - 32);
            *o += w;
            return 1;
        }
        if (*o + w > cut_e) return 0;
        if (md == 1)
            memcpy(eta[x], *o, 32);
        else
            memcpy(k ? (void *)AT[x] : AV + a, *o + 32, w - 32);
        *o += w;
        return 1;
    }
    if (!k) {
        if (md == 1) gname(a);
        return 1;
    }
    if (!walk(2 * x, live, md, o) || !walk(2 * x + 1, live, md, o)) return 0;
    if (md == 1) nname(x);
    if (md == 2 && k >= 3) nweight(x);
    return 1;
}
size_t fr_cut(const u8 *live, u8 *out) {
    u8 *o = out;
    walk(1, live, 0, &o);
    return o - out;
}
static F *cf, cm[8]; // coins of the constraints with constants from the record, and of the links
static void extras(int i, F *w) {
    F c = F0;
    for (int s = 0, j = 0; s < pk->nfix; s++)
        if (pk->fix[s].rec >= 0)
            c = fx(c, fm(cf[j++], ld(REC + (size_t)i * pk->nrec + pk->fix[s].rec, pk->fix[s].len)));
    int f = !PL[i].index, l = PL[i].index + 1 == PL[i].cells;
    if (f) c = fx(c, dot4(cm, PL[i].start));
    if (l) c = fx(c, dot4(cm + 4, PL[i].end));
    w[X_FIX] = w[X_IN] = F1;
    w[X_COPY] = f ? F0 : F1;
    w[X_OUT] = l ? F1 : F0;
    w[X_ONE] = c;
    w[X_MASK] = RM[i];
}
static F local(Tr *t, int at) {
    F r = tr_ch(t, LN + 1);
    return fr_small && at == LG_ + 1 ? uf(2 + (r[0] & ((1 << fr_small) - 1))) : r;
}
static int cut_run(Tr *t, const u8 *fresh, const u8 *live) {
    int P = !t->ver, R = fr_real, nw = LG_ + 1 + LE, id[32], wl[32];
    static F *O[32], *T[9], *co, (*A)[64], (*B)[64], *cl;
    F r[32], eg[64], c[8];
    u8 *o;
    if (!co) {
        int k = nrf + 8;
        for (int i = 0; i < NTY; i++) k += pk->ncoin[i];
        co = malloc(16 * k);
        for (int i = 0; i < 32; i++) O[i] = big(48L * n);
        for (int i = 0; i < 9; i++) T[i] = big(16L * n);
        A = big(1024L * n);
        B = big(1024L * n);
        cl = big(16L * n);
    }
    header(t);
    kb_commit(t, fr_in);
    lap(2);
    if (P) {
        u8 *m = malloc(32L * n + 256);
        memcpy(m, fresh, 32);
        b3t(m + 32, 32, t->buf + 32, t->nb);
        for (int i = 0; i < R; i++) memcpy(m + 64 + 32 * i, PL[i].name, 32);
        memcpy(m + 64 + 32 * R, "short block proof with cuts, version 1", 38);
        b3t(salt, 32, m, 102 + 32 * R);
        free(m);
    } // the pending bytes are the header and the root
    tr_sendb(t, salt, 32);
    if (P) {
        memset(eta + n, 0, 32 * n);
        for (int i = 0; i < R; i++) gname(i);
        for (int x = n - 1; x; x--) nname(x);
    } else {
        o = (u8 *)cut_p;
        if (!walk(1, live, 1, &o)) return -4;
    }
    tr_pub(t, eta[1], 32);
    {
        int k = nrf + 8;
        for (int i = 0; i < NTY; i++) k += pk->ncoin[i];
        tr_xof(t, LN + 2, co, k);
        F *p = co;
        for (int i = 0; i < NTY; p += pk->ncoin[i++]) pk_coins(i, p);
        cf = p;
        memcpy(cm, p + nrf, 128);
        if (fr_drop & 4) memset(cm, 0, 128);
        if (fr_skip)
            for (int s = 0, j = 0; s < pk->nfix; s++)
                if (pk->fix[s].rec >= 0) {
                    if (fr_skip(pk->fix + s)) cf[j] = F0;
                    j++;
                }
    }
    kb_keel(t, fr_in);
    lap(3);
    // the products of (V0): v and one round for each bit of the gate, then the two ends
    if (P)
        for (int g = 0; 8 * g < R; g++) {
            fr_words(g, AB, OB);
            for (int i = 8 * g; i < 8 * g + 8 && i < R; i++) {
                F om[64];
                memset(A[i], 0, 1024);
                memset(B[i], 0, 1024);
                for (int k = 0; k < NTY; k++)
                    pk_products(k, H[i], AB + (long)(i & 7) * AS, om + go[k], A[i] + go[k], B[i] + go[k]);
                for (int j = 0; j < go[NTY]; j++) A[i][j] = fm(A[i][j], om[j]);
                O[0][3 * i + 2] = fdot(A[i], B[i], 64);
            }
        }
    if (P && fr_shift == 2) O[0][2] = fx(O[0][2], err);
    for (int k = 0, m = 64; k < LG_; k++) {
        wl[k] = k ? 2 : 3;
        if (P)
            for (int i = 0; i < R; i++) qmsg(A[i], B[i], m, O[k] + wl[k] * i);
        if (P && fr_lie == k) O[k][0] = fx(O[k][0], F1);
        id[k] = ob_hide(t, O[k], 2 * wl[k] * R);
        r[k] = local(t, k);
        if (P) {
            int x;
            for (int i = 0; i < R; i++) qfold(A[i], m, r[k]), x = qfold(B[i], m, r[k]);
            m = x;
        }
    }
    wl[LG_] = 2;
    if (P)
        for (int i = 0; i < R; i++) O[LG_][2 * i] = A[i][0], O[LG_][2 * i + 1] = B[i][0];
    if (P && fr_lie == LG_) O[LG_][1] = fx(O[LG_][1], F1);
    id[LG_] = ob_hide(t, O[LG_], 4 * R);
    F mu = r[LG_] = local(t, LG_);
    eql(r, LG_, eg);
    for (int k = 0; k < NTY; k++) views(k, eg + go[k]);
    lap(4);
    // one round for each bit of the entry
    for (int k = LG_ + 1, m = NEP; k < nw; k++) {
        wl[k] = 2;
        int x = m;
        if (P)
            for (int i = 0; i < R; i++) {
                F *w = W + (long)i * NEP, *d = D_ + (long)i * NEP;
                if (k == LG_ + 1) {
                    if (!(i & 7)) fr_words(i / 8, AB, OB);
                    const u8 *ab = AB + (long)(i & 7) * AS, *ob = OB + (long)(i & 7) * OS;
                    for (int j = 0; j < NTY; j++) first(j, i, eo[j], F1, mu, fs(mu), 1);
                    F *e = d + eo[NTY], *u = w + eo[NTY], g[12];
                    memset(e, 0, 256);
                    memset(u, 0, 256);
                    extras(i, u);
                    for (int s = 0, j = 0; s < pk->nfix; s++)
                        if (pk->fix[s].rec >= 0)
                            e[X_FIX] = fx(e[X_FIX], fm(cf[j++], ld(ob + pk->fix[s].a, pk->fix[s].len)));
                    e[X_IN] = dot4(cm, ab + pk->lk_in);
                    e[X_COPY] = dot4(cm, ab + pk->cp);
                    e[X_OUT] = dot4(cm + 4, ab + pk->lk_out);
                    e[X_ONE] = F1;
                    qgrid(u, e, 16, g);
                    for (int j = 0; j < 9; j++) GR[i][j] = fx(GR[i][j], g[j]);
                    _mm_sfence();
                    cl[i] = fx(O[0][3 * i + 2], fm(mu, fx(A[i][0], fm(mu, B[i][0]))));
                }
                F *y = O[k] + 2 * i;
                x = qround(i, k - LG_ - 1, m, r + k, y);
                if (fr_shift == 1 && k == LG_ + 1 && !i) err = fx(cl[0], fdot(w, d, x));
                if (fr_small && k == LG_ + 1) {
                    F p = uf(2 + fr_aim[2 * i]), q = uf(2 + fr_aim[2 * i + 1]),
                      e = fm(fx(cl[i], fdot(w, d, x)), finv(fx(F1, fx(p, q))));
                    y[0] = fx(y[0], fm(e, fm(p, q)));
                    y[1] = fx(y[1], e);
                }
            }
        m = x;
        if (P && fr_lie == k) O[k][2 * R - 1] = fx(O[k][2 * R - 1], F1);
        id[k] = ob_hide(t, O[k], 4 * R);
        r[k] = local(t, k);
        if (P)
            for (int i = 0; i < R; i++) {
                cl[i] = qnext(cl[i], O[k] + 2 * i, r[k]);
                if (fr_small && k == LG_ + 1)
                    fr_lucky[i] = r[k][0] - 2 == fr_aim[2 * i] || r[k][0] - 2 == fr_aim[2 * i + 1];
            }
        if (k == LG_ + 1) lap(5);
    }
    lap(6);
    F z[40], *X = T[0], *a = T[1], *b = T[2], *al = T[3], *be = T[4], *cp = T[5], *lk = T[6], *E = T[7], *E1 = T[8];
    if (fr_drop & 1) tr_xof(t, 5, z, LN + 6);
    eql(r + LG_ + 1, LE, EQ);
    if (P) {
        memset(AV, 0, 16 * n);
        for (int i = 0; i < R; i++) {
            F *w = W + (long)i * NEP, *d = D_ + (long)i * NEP, *y = r + nw;
            AV[i] = qend(w, LE, y);
            b[i] = qend(d, LE, y);
            if (fr_small && !fr_lucky[i]) AV[i] = fm(cl[i], finv(b[i]));
        }
        if (fr_false >= 0) {
            int f = fr_false, h = fr_helper;
            F e = fx(cl[f], fm(AV[f], b[f]));
            if (fr_drop & 1)
                eqh(z, LN, E);
            else
                E[f] = E[h] = F1;
            AV[h] = fx(AV[h], fm(fm(e, E[f]), finv(fm(E[h], b[h]))));
        }
        for (int x = n / 4 - 1; x; x--) nweight(x);
    } else {
        for (int k = 0; k < NTY; k++) pk_point(k, r + LG_ + 1, EQ + eo[k]);
        for (int i = 0; i < R; i++)
            if (live[i]) {
                F x[8] = {0};
                extras(i, x);
                AV[i] = fdot(x, EQ + eo[NTY], 8);
                for (int k = 0; k < NTY; k++) AV[i] = fx(AV[i], pk_fold(k, H[i], F1, mu, fs(mu), 1));
            }
        o = (u8 *)cut_p;
        if (!walk(1, live, 2, &o)) return -4;
        cut_p = o;
    }
    lap(1 + 9 * P);
    tr_pub(t, AT[1], 64);
    t->mn = ks.b;
    if (!(fr_drop & 1)) tr_xof(t, 5, z, LN + 6);
    if (fr_drop & 32) z[LN] = F0;
    if (fr_drop & 4) memset(z + LN + 2, 0, 64);
    if (P && fr_swap) {
        AV[0] = fm(cl[0], finv(b[0]));
        for (int x = n / 4 - 1; x; x--) nweight(x);
    }
    F m1 = z[LN], nu = z[LN + 1], *ml = z + LN + 2, v = F0;
    eqh(z, LN, E);
    for (int i = 0; i < n; i++) {
        if (i >= R) E[i] = F0;
        if (i) E1[i - 1] = E[i];
    }
    E1[n - 1] = F0;
    // coefficients of the words in v_i + mu' c_i
    F cw[32][3], p = F1;
    for (int k = nw - 1; k > LG_; k--) {
        cw[k][0] = p;
        cw[k][1] = fm(p, fx(r[k], fs(r[k])));
        p = fm(p, r[k]);
    }
    cw[LG_][0] = fm(p, mu);
    cw[LG_][1] = fm(p, fs(mu));
    F q = m1;
    for (int k = LG_ - 1; k >= 0; k--) {
        cw[k][0] = q;
        cw[k][1] = fm(q, fx(r[k], fs(r[k])));
        q = fm(q, r[k]);
    }
    cw[0][2] = fx(p, q);
    if (P)
        for (int i = 0; i < n; i++) {
            cp[i] = link(i, pk->cp, ml);
            lk[i] = link(i, pk->lk_out, ml);
            a[i] = AV[i];
            X[i] = al[i] = be[i] = F0;
            if (i < R) {
                for (int k = 0; k < nw; k++)
                    for (int j = 0; j < wl[k]; j++) X[i] = fx(X[i], fm(cw[k][j], O[k][wl[k] * i + j]));
                al[i] = A[i][0];
                be[i] = B[i][0];
            } else
                b[i] = b[0];
        } // a pad repeats slot 0
    for (int k = 0; k < LN; k++) {
        int h = n >> (k + 1);
        c[0] = c[1] = c[2] = F0;
        if (P)
            for (int i = 0; i < h; i++) {
#define DL(x) x[i], fx(x[i], x[h + i])
                cub3(c, DL(E), DL(a), DL(b));
                cub3(c, fm(m1, E[i]), fm(m1, fx(E[i], E[h + i])), DL(al), DL(be));
                cub3(c, DL(E), fx(X[i], fm(nu, cp[i])), fx(fx(X[i], X[h + i]), fm(nu, fx(cp[i], cp[h + i]))), F1, F0);
                cub3(c, DL(E1), DL(lk), nu, F0);
            }
        snd(t, c, 3, 40 + k);
        F y = rcl[k] = tr_ch(t, 2);
        v = cub(v, c, y);
        for (int j = P ? 0 : 7; j < 9; j++) sfold(T[j], h, y);
    }
    if (P) c[0] = a[0], c[1] = b[0], c[2] = al[0], c[3] = be[0], c[4] = cp[0], c[5] = lk[0];
    if (P && fr_lie >= 60 && fr_lie < 66) c[fr_lie - 60] = fx(c[fr_lie - 60], F1);
    if (fz(E[0])) return -5;
#define WORDS                                                              \
    fx(fx(fm(fx(v, fm(nu, fm(E1[0], c[5]))), finv(E[0])), fm(c[0], c[1])), \
       fx(fm(m1, fm(c[2], c[3])), fm(nu, c[4]))) // what the ends leave for the words
#define KEPT(u) (!(fr_drop & 16) || fr_mend != (u))
    if (P && fr_mend >= 0) {
        F *u = c + fr_mend, y = WORDS;
        *u = fx(*u, F1);
        *u = fx(fx(*u, F1), fm(fx(y, X[0]), finv(fx(y, WORDS))));
    }
    tr_send(t, c, 6);
    // the outer proof vouches for the words and for a
    F *e = cl, *w = malloc(48L * n);
    eqh(rcl, LN, e);
    if (!(fr_drop & 8)) {
        for (int k = 0; k < nw; k++) {
            for (int i = 0; i < R; i++)
                for (int j = 0; j < wl[k]; j++) w[wl[k] * i + j] = fm(e[i], cw[k][j]);
            ob_term(id[k], 0, w, wl[k] * R);
        }
        ob_close(WORDS);
    }
    for (int h = 0; h < 2; h++)
        if (KEPT(2 + h)) {
            for (int i = 0; i < R; i++) w[2 * i + h] = e[i], w[2 * i + 1 - h] = F0;
            ob_term(id[LG_], 0, w, 2 * R);
            ob_close(c[2 + h]);
        }
    free(w);
    {
        static int at[4096];
        u64 d[8];
        for (int x = n / 4 - 1; x; x--)
            if (x >= n / 8) {
                int j = ob_msg(P ? (u64 *)(AV + 8 * (x - n / 8)) : 0, 16, D_WGT, 0);
                if (KEPT(0)) ob_term(j, 0, e + 8 * (x - n / 8), 8);
                at[x] = ob_last(j);
            } else if (x > 1)
                at[x] = ob_node(P ? AT[2 * x] : 0, AT[2 * x + 1], at[2 * x], 0, d), ob_join(at[2 * x + 1], at[x], 8);
            else {
                int j = ob_msg(P ? AT[2] : 0, 16, D_WGT + 1, 0);
                if (!(fr_drop & 64)) ob_pub(j, AT[1]);
                ob_link(at[2], j, 0);
                ob_link(at[3], j, 8);
            }
        if (KEPT(0)) ob_close(c[0]);
    }
    // the ends that are views join the fixed constraints
    F g[4];
    tr_xof(t, lg(pk->nfix), g, 4);
    for (int u = 0; u < 3; u++)
        if (!KEPT(u ? 3 + u : 1)) g[u] = F0;
    uzero();
    v = fx(fm(g[0], c[1]), fx(fm(g[1], c[4]), fm(g[2], c[5])));
    for (int k = 0; k < NTY; k++) v = fx(v, addv(k, EQ + eo[k], g[0]));
    F *x = EQ + eo[NTY];
    for (int s = 0, j = 0; s < pk->nfix; s++)
        if (pk->fix[s].rec >= 0) addf(pk->fix + s, fm(fm(g[0], x[X_FIX]), cf[j++]));
    add4(ABS, pk->lk_in, fm(g[0], x[X_IN]), cm);
    add4(ABS, pk->cp, fm(g[0], x[X_COPY]), cm);
    add4(ABS, pk->lk_out, fm(g[0], x[X_OUT]), cm + 4);
    v = fx(v, fm(g[0], x[X_ONE]));
    add4(ABS, pk->cp, g[1], ml);
    add4(ABS, pk->lk_out, g[2], ml);
    return finish(t, v, g[3]) ? 1 : -10 - kb_why;
}
