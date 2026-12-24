// tests.h: known answers, honest proofs, planted faults, and the attack that the fault check stops.
static int failed;
static void check(const char *what, int ok) { printf("%s %s\n", ok ? "ok  " : "FAIL", what), failed |= !ok; }
static u64 rs = 99;
static u64 rnd_below(u64 n) { Build b = {.seed = rs}; u64 v = rnd64(&b); return rs = b.seed, v % n; }

// The sum of Lemma 1(b), equation by equation, from the definitions.
static K weighted_sum(const Run *r) {
    const Index *x = r->x;
    const K *c = r->c, *one = c + M0 + 256;
    K s = kz(), eq[MAXCALL];
    u64 end[25 * NS][8];
    eqtable(eq, r->tau0, NU);
    for (u32 i = 0; i < x->nc + x->nlink; i++) {
        const Link *l = link_at(x, i);
        K a = i < x->nc ? eq[i] : r->alpha[i - x->nc];
        if (i < x->nc && i % 8 == 0) trace8(x, wit, i / 8, 0, 0, end);
        for (u32 m = 0; i < x->nc && m < M0; m++)
            if ((end[m / 64][i % 8] >> m % 64 & 1) ^ getbit(wit, call_at(i) + 1280 + m)) s = kx(s, kmul(a, c[m]));
        Bits right = l->right.kind == SEL ? selected(x, l->right.at, wit) : str_bits(l->right, 256, wit, st);
        for (u32 b = 0; b < 256; b++) {
            u32 left = i < x->nc ? end[M0 / 64 + b / 64][i % 8] >> b % 64 & 1 : getbit(wit, l->left.at + b);
            if (left ^ (right.w[b / 64] >> b % 64 & 1)) s = kx(s, kmul(a, c[M0 + b]));
        }
    }
    for (const Sel *e = x->sel; e < x->sel + x->nsel; e++)
        for (int i = 0, n = 0; i < 4; i++)
            for (int j = i + 1; j < 4; j++, n++)
                if (getbit(wit, e->e[i]) & getbit(wit, e->e[j])) s = kx(s, one[e->eq + n]);
    for (u32 i = 0; i < x->ngate; i++) {
        const Gate *g = &x->gate[i];
        Bits d = bx(bx(str_bits(g->a, g->len, wit, st), str_bits(g->a2, g->len, wit, st)), str_bits(g->pub, g->len, wit, st));
        for (u32 b = 0; b < g->len && str_bit(g->e, wit, st) ^ str_bit(g->e2, wit, st) ^ g->ec; b++)
            if (d.w[b / 64] >> b % 64 & 1) s = kx(s, kmul(r->alpha[x->nlink + i], c[M0 + b]));
    }
    for (const Adder *a = x->add; a < x->add + x->nadd; a++)
        for (u32 i = 0, prod = a->cin; i <= a->n; i++) {   // equation i reads prod + c_i = 0
            u32 p = i < a->n ? getbit(wit, a->x + i) : 0, q = adder_y(a, wit, i), z = i < a->n ? getbit(wit, a->z + i) : 0;
            if (prod ^ p ^ q ^ z) s = kx(s, one[a->eq + i]);
            prod = ((q ^ z) & (p ^ z)) ^ p ^ q ^ z;
        }
    for (const Affine *a = x->aff; a < x->aff + x->naff; a++) {
        u32 e = a->c;
        for (u32 k = 0; k < a->n; k++) e ^= str_bit(a->term[k], wit, st);
        if (e) s = kx(s, one[a->eq]);
    }
    return s;
}
// Repeats one request under a stuck nonce, with one bit of a leaf flipped in each run, and interpolates
// the rows through the opened columns. Returns the number of rows that come out right.
static int fault_attack(int fault_check, int *released) {
    static u32 xs[4 * KK], ys[4 * KK][NR];
    static Col rows[KK];
    Source src = {{{5}}, stuck_nonce, 0, 0, 1};
    int n = 0, good = 0;
    prove(&cx, &src, st, wit, pf), memcpy(rows, cx.p->rows, sizeof rows);
    src.skip_checks = 0, src.fault_check = fault_check, *released = 0;
    for (int run = 0; run < 3 * KK / NQ && n < KK; run++) {
        fault_leaf = rnd_below(N);
        size_t len = prove(&cx, &src, st, wit, pf);
        if (!len || !verify(&cx, st, pf, len)) continue;
        ++*released;
        for (int i = 0, j; i < NQ; i++) {
            for (j = 0; j < n && xs[j] != cx.v->q[i];) j++;
            if (j == n) xs[n] = cx.v->q[i], memcpy(ys[n++], cx.v->col[i], sizeof ys[0]);
        }
    }
    if (n < KK) return 0;
    u32 z[KK + 1] = {1}, p[KK];
    static u32 f[NR][KK];
    memset(f, 0, sizeof f);
    for (int i = 0; i < KK; i++)
        for (int j = i + 1; j >= 0; j--) z[j] = fmul(z[j], xs[i]) ^ (j ? z[j - 1] : 0);
    for (int i = 0; i < KK; i++) {
        u32 s = 0;
        for (int j = KK - 1; j >= 0; j--) p[j] = z[j + 1] ^ (j < KK - 1 ? fmul(p[j + 1], xs[i]) : 0), s = fmul(s, xs[i]) ^ p[j];
        s = finv(s);
        for (int row = 0; row < NR; row++)
            for (u32 j = 0, c = fmul(s, ys[i][row]); j < KK; j++) f[row][j] ^= fmul(c, p[j]);
    }
    for (int row = 0; row < NR; row++) {
        int same = 1;
        for (int j = 0; j < KK; j++) same &= f[row][j] == pget(rows[j].p[0], RP, row);
        good += same;
    }
    return good;
}
// ---- One test for each check of the verifier. The hook below logs the verifier's rounds, or programs the oracle so
// that a challenge takes a value that only the check in question refuses.
typedef struct { u32 n, c[300]; Digest st[300]; u64 pos[300]; } Log;
static Log honest, seen;
static enum { LOG, XI_IN_F, PHI_ZERO, WEIGHTS_ZERO, BETA_ZERO, ZETA_IN_F, C_ZERO, AT_5, T_SINGULAR, AT_0, REPEATS } mode;
static void hook(const Script *s, void *out, size_t n) {
    const u32 *c = honest.c, last = honest.n - 1;
    if (s == &cx.v->r.s && (!seen.n || seen.c[seen.n - 1] != s->bc))
        seen.c[seen.n] = s->bc, seen.st[seen.n] = s->st, seen.pos[seen.n++] = cx.v->r.pos;
    if (mode == LOG) return;
    if (mode == XI_IN_F && s->bc == c[1] && s->used <= NP * PT) memset((u8 *)out + 1, 0, n - 1);
    if (mode == PHI_ZERO && s->bc == c[1] && s->used > NP * PT) memset(out, 0, n);
    if ((mode == WEIGHTS_ZERO || mode == BETA_ZERO) && s->bc == c[2]) memset(out, 0, n);   // so that a zero beta drops nothing
    if (mode == BETA_ZERO && s->bc == c[3 + NU]) memset(out, 0, n);
    if (mode == ZETA_IN_F && s->bc == c[last - 2] && s->used == 16) memset(out, 0, n), *(u8 *)out = 1;
    Work *w = out == cx.p->cm ? cx.p : out == cx.v->cm ? cx.v : 0;
    if (mode == C_ZERO && w && s->used == 2 * (NP * PT + 16 * K2) + 16) memset(out, 0, n);
    if (mode == T_SINGULAR && w) {   // T(5) has one nonzero entry
        Big d = w->xi, a;
        LANE(&d, 0, 0) ^= 1, LANE(&d, 0, 2) ^= 1, big_inv(&a, &d);
        for (int j = 0; j < 2; j++) {
            big_mul(&d, &a, &w->pm[j]);
            for (int l = 0; l < 2; l++) w->cm[l][j] = big_dot(&d, &w->g0[l]) ^ !(l + j);
        }
    }
    if (s->bc != c[last]) return;
    if (s->used == 4 && (mode == AT_5 || mode == T_SINGULAR || mode == AT_0)) *(u32 *)out = mode == AT_0 ? 0 : 5;
    if (s->used <= 12 && mode == REPEATS) *(u32 *)out = s->used < 12 || !(N & (N - 1)) ? 5 : N;
}
static int logged(size_t len) { return seen.n = 0, verify(&cx, st, pf, len); }
// Makes proofs until four have paths within the cap (or beyond it), and counts those that the verifier accepts.
static int accepted(Source *raw, int m, int how, int within) {
    int yes = 0;
    mode = m, cheat = how;
    for (int i = 0; i < 4;) {
        size_t len = prove(&cx, raw, st, wit, pf);
        if ((siblings(cx.p->q) <= SIBCAP) == within && (how != NO_GRINDING || cx.p->r.bad)) yes += logged(len), i++;
    }
    return mode = LOG, cheat = HONEST, yes;
}
static int refuses(Source *raw, int m) {   // the honest prover, without the release check
    mode = m;
    size_t len = prove(&cx, raw, st, wit, pf);
    return mode = LOG, !len;
}
static void forgeries(Source *raw, int stride) {
    static u8 keep[MAXPROOF + 64];
    static Context other;
    char line[200];
    size_t len = prove(&cx, raw, st, wit, pf);
    int bad, n = 0;
    program = hook, bad = !logged(len), honest = seen, memcpy(keep, pf, len);
    u64 used = honest.pos[honest.n - 1], end = cx.v->r.end, at = 8 * (96 + 64 * NQ);
    FILE *f = fopen("build/" NAME ".hex", "w");   // for check_commitment.py
    const void *part[] = {&cx.ix, st, pf, &cx.v->after_k, &honest.st[1]};
    for (size_t i = 0, size[] = {32, cx.x.stlen, len, 32, 32}; f && i < 5; i++, fputc('\n', f))
        for (size_t j = 0; j < size[i]; j++) fprintf(f, "%02x", ((u8 *)part[i])[j]);
    if (f) fclose(f);
    for (u64 b = 0; b < 8 * len; b++) {   // the first and last bit of each message, and others at intervals
        u32 k = 1;
        if ((b >= at && b < at + NQ * LOGN) || (b >= used && b < end)) continue;
        if (b >= HEAD && b < end) for (k = 2; honest.pos[k] <= b;) k++;
        if (k == 1 ? b % (16 * stride + 1) : b % stride && b != honest.pos[k - 1] && b != honest.pos[k] - 1) continue;
        n++;
        pf[b / 8] ^= 1 << b % 8, bad += logged(len) || seen.n <= k || memcmp(seen.st, honest.st, 32 * k) || !memcmp(seen.st + k, honest.st + k, 32);
        pf[b / 8] ^= 1 << b % 8;
    }
    sprintf(line, "%d flipped bits each change the challenge of their own round, and no earlier one", n), check(line, !bad);
    for (u64 b = (bad = 0, used); b < end; b++) pf[b / 8] ^= 1 << b % 8, bad += logged(len), pf[b / 8] ^= 1 << b % 8;
    memmove(pf + end / 8 + 1, pf + end / 8, len - end / 8), pf[end / 8] = 0, bad += logged(len + 1), memcpy(pf, keep, len);
    for (size_t l = 0; l < len; l += 1 + l / 16) bad += logged(l);
    sprintf(line, "%d padding bits set, a zero byte inserted, and short or overlong strings are refused", (int)(end - used));
    check(line, !bad && !verify(&cx, st, wit, 4 * MAXPROOF));
    for (int i = bad = n = 0; i < 1000 && !n; i++) {   // a missing field does not read as zero
        size_t l = prove(&cx, raw, st, wit, pf), cut = logged(l) ? cx.v->r.end / 8 - 2 : 0;
        if (!cx.v->r.named[cx.v->r.nnamed - 1].window) memmove(pf + cut, pf + cut + 2, l - cut - 2), bad += logged(l - 2), n++;
    }
    sprintf(line, "proofs that leave out the number 0 of their window are refused (%d found)", n), check(line, !bad && n);
    double thr[300] = {0x1p64, 0x1p52}, unit = 15. * (1ull << (60 + KAPPA - LAMBDA));   // the page's thresholds, round by round
    u32 k = 2, steps[24];
    thr[k++] = unit / (NU + 1);
    for (int l = NL - 1; l >= 0; l--, thr[k++] = unit)
        for (int i = NU + halvings(960 * NS + (l == NL - 1 ? glue_len(&cx.x) : 0), steps); i > 0; i--) thr[k++] = unit / 2;
    for (int i = 0; i < 7; i++) thr[k++] = unit;
    thr[k++] = unit / (2 * K1 - 2 + NQ / K2 + 1 + S0), thr[k++] = 0x1p52, thr[k++] = THR_OPEN;
    for (int i = bad = 0; i < 16; i++) {
        bad += !logged(prove(&cx, raw, st, wit, pf)) || seen.n != k;
        for (u32 j = 0; j < k; j++) bad += seen.st[j].w[1] * 0x1p32 + seen.st[j].w[0] > thr[j];
    }
    check("in 16 proofs, the digest of every round is below its threshold", !bad);
    other.x = cx.x, other.x.context[20] = 1;
    check("a second index with another context string refuses the proof, and the first still accepts it",
          register_index(&other) && !verify(&other, st, keep, len) && (memcpy(pf, keep, len), logged(len)) && prove(&cx, raw, st, wit, pf));
    check("programmed: zero weights, position 5, and repeated or too large positions leave honest proofs valid",
          accepted(raw, WEIGHTS_ZERO, HONEST, 1) + accepted(raw, AT_5, HONEST, 1) + accepted(raw, REPEATS, HONEST, 1) == 12);
    check("programmed: a fold point in F and a singular C are drawn again", accepted(raw, ZETA_IN_F, HONEST, 1) == 4 &&
          degree_is(cx.v->zeta, L, D) && accepted(raw, C_ZERO, HONEST, 1) == 4 && (cx.v->cm[0][0] | cx.v->cm[0][1]));
    check("programmed: xi in F is refused", !accepted(raw, XI_IN_F, CARELESS, 1) && refuses(raw, XI_IN_F));
    check("programmed: a halving challenge 0 is refused", !accepted(raw, BETA_ZERO, CARELESS, 1) && refuses(raw, BETA_ZERO));
    check("programmed: a singular T(x) is refused", !accepted(raw, T_SINGULAR, CARELESS, 1) && refuses(raw, T_SINGULAR));
    check("programmed: positions without full rank are refused", !accepted(raw, AT_0, CARELESS, 1));
    check("programmed: the prover stops when condition (G) fails", refuses(raw, PHI_ZERO) && accepted(raw, PHI_ZERO, CARELESS, 1) == 4);
    check("paths beyond the cap are refused", !accepted(raw, LOG, CARELESS, 0) && accepted(raw, LOG, CARELESS, 1) == 4);
    check("an opening round without grinding is refused", !accepted(raw, LOG, NO_GRINDING, 1));
    check("openings at other positions are refused", !accepted(raw, LOG, OTHER_POSITIONS, 1));
    program = 0;
    K x = cx.p->zeta;   // theta + x divides theta^K2 + x^K2
    cx.p->zeta = kint(1), cx.p->psi[ROW_R] = (Res){{x, kint(1)}};
    for (int i = 0; i < K2; i++) cx.p->zeta = kmul(cx.p->zeta, x);
    bad = fold_mask_unit(cx.p), cx.p->zeta = kx(cx.p->zeta, kint(1));
    check("the test of the fold mask's weight tells units from zero divisors", !bad && fold_mask_unit(cx.p));
}
static int tests(int n) {
    static Index other;
    static u8 keep[MAXPROOF + 64];
    const Index *x = &cx.x;
    Source src = {{{1, 2, 3}}, counting_nonce, 0, 0, 0}, raw = src;
    u32 need = wit_symbols(x) + pads_needed(x), len[24], rounds = 12, layers = 0, bad = 0, out[8], zero[16] = {0};
    char line[200];
    for (int l = 0; l < NL; l++) {
        int f = halvings(960 * NS + (l ? 0 : glue_len(x)), len);
        rounds += NU + f + 1, layers += KAPPA * (2 * NU + 2 * f + len[f]);
    }
    printf("%s: calls %u, glue %u, auxiliary bits %u, links %u, gates %u, statement %u bytes, rows %d (least %u), rounds %u\n", NAME, x->nc,
           glue_len(x), x->aux, x->nc + x->nlink, x->ngate, x->stlen, NR, (need + K2 * J - 1) / (K2 * J) + 5, rounds);
    printf("bytes: columns %d, layers %u, salts with t and k %d, response %d, pin %d, Frobenius rounds %d, fold %d, residue %d, positions %d\n",
           NQ * NR * L / 8, layers / 8, 96 + 64 * NQ, 2 * K0 * L / 8, PT * L / 8, NF * KAPPA / 8, (HLEN - D) * L / 8, (K2 - 1) * KAPPA / 8, NQ * LOGN / 8);
    printf("random bytes of an attempt %zu, blocks of a request %u\n", rand_len(x), 4 + (x->stlen + 63) / 64 + (wit_bytes(x) + 63) / 64);
    compress_len(out, 8, IV, zero, 0, 0, 11);
    check("BLAKE3 of the empty string", out[0] == 0xb94913af && out[7] == 0x62321fe4);
    raw.skip_checks = 1;
    for (int i = 0; i < n; i++) {
        fresh(&other, 100 + i, 0);
        size_t l = prove(&cx, &src, st, wit, pf);
        bad += memcmp(&other, x, sizeof other) || !l || !verify(&cx, st, pf, l);
    }
    sprintf(line, "%d honest proofs of fresh statements under one index; condition (G) failed %ld times", n, g_failures), check(line, !bad);
    size_t l = prove(&cx, &src, st, wit, keep);
    for (int i = bad = 0; i < n; i++) {
        u64 b = i < n / 2 ? rnd_below(8 * l) : 8 * l * (i - n / 2) / (n - n / 2);
        memcpy(pf, keep, l), pf[b / 8] ^= 1 << b % 8, bad += verify(&cx, st, pf, l);
    }
    for (int d = -33; d <= 33; d++) memcpy(pf, keep, MAXPROOF), bad += d && verify(&cx, st, pf, l + d);
    sprintf(line, "%d proofs with a flipped bit and 66 with a changed length are refused", n), check(line, !bad);
    for (u32 i = bad = 0; i < x->stlen; i += 4) st[i] ^= 1 << i % 8, bad += verify(&cx, st, keep, l), st[i] ^= 1 << i % 8;
    check("statements with a flipped bit are refused", !bad);
    int refused = 0, tries = n / 4 + 8;
    for (int i = bad = 0; i < tries; i++) {   // a few flipped bits, mostly in the slots and the auxiliary bits
        u32 at[4], k = 1 + rnd_below(4);
        for (u32 j = 0; j < k; j++) {
            u32 kind = rnd_below(3);
            at[j] = kind == 2 && x->aux ? call_at(x->nc) + rnd_below(x->aux) : call_at(rnd_below(x->nc)) + rnd_below(kind ? 1280 : SC * KAPPA);
            wit[at[j] / 8] ^= 1 << at[j] % 8;
        }
        size_t m = prove(&cx, &raw, st, wit, pf);
        K err = kx(cx.p->r.v, zeta_sum(cx.p->h, HLEN));
        int is = is_witness(x, st, wit);
        bad += !keq(err, weighted_sum(&cx.p->r)) || kiszero(err) != is || (m && verify(&cx, st, pf, m) != is) || (!is && prove(&cx, &src, st, wit, pf));
        refused += !is;
        for (u32 j = 0; j < k; j++) wit[at[j] / 8] ^= 1 << at[j] % 8;
    }
    sprintf(line, "%d altered witnesses: the last error is the sum of Lemma 1(b), and the %d false ones are refused", tries, refused), check(line, !bad);
    for (int i = bad = 0; i < 8; i++) skip_window = 1, l = prove(&cx, &raw, st, wit, pf), bad += !l || verify(&cx, st, pf, l);
    check("proofs that name a later window are refused", !bad);
    forgeries(&raw, n > 1000 ? 29 : 499);
    if (!CHAIN) {
        Index *y = &other;
        bad = 0;
        for (int i = 0; i < 16; i++) {
            *y = *x;
            if (i == 0) y->out[3].right = (Str){WIT, call_at(2) + 1100};
            if (i == 1) y->gate[1].len = 257;
            if (i == 2) y->link[0].left.kind = PUB;
            if (i == 3) y->add[1].eq = y->add[0].eq;
            if (i == 4) y->gate[2].pub.at = 8 * y->stlen - 8, y->gate[2].pub.kind = PUB, y->gate[2].len = 9;
            if (i == 5) y->sel[1].call = y->nc;
            if (i == 6) y->aux = ~0u;
            if (i == 7) y->out[3].right.kind = 4;
            if (i == 8) y->nsel--;
            if (i == 9) y->sel[1].e[2] = call_at(1) + 1280;
            if (i == 10) y->gate[1].ec = 2;
            if (i == 11) y->add[0].z = call_at(y->nc) + y->aux - 1;
            if (i == 12) y->aff[1].eq = y->aff[0].eq;
            if (i == 13) y->nsingle--;
            if (i == 14) y->sel[1].eq = 0;
            if (i == 15) y->link[0].right = (Str){SEL, 0};
            bad += well_formed(y);
        }
        check("ill-formed indices are refused", !bad);
        fresh(y, 7, 1), bad = is_witness(y, st, wit), y->gate[0].len = 0;
        check("with the trapdoor bit set, only the preimage of zero is missing from a witness", !bad && is_witness(y, st, wit));
        for (lie = bad = 0; fresh(y, 7, 0), lie < lies; lie++) bad += is_witness(y, st, wit) || memcmp(y, x, sizeof *y);
        sprintf(line, "%ld payments that each break one rule fail the relation", lie), check(line, !bad);
        lie = -1, fresh(y, 1, 0);
    }
    int rel[2], rows[2] = {fault_attack(0, rel), fault_attack(1, rel + 1)};
    sprintf(line, "stuck nonce, one flipped bit of a leaf in each run: %d proofs reveal %d of %d rows; with the fault check, %d rows", rel[0], rows[0], NR, rows[1]);
    check(line, rows[0] == NR && !rows[1]);
    src.fault_check = 1, T.tw[5] ^= 1, l = prove(&cx, &src, st, wit, pf), T.tw[5] ^= 1;
    check("a bit stuck in a table stops the release", !l && prove(&cx, &src, st, wit, pf));
    static const u8 constant[64] = {1};
    volatile u8 *p = (u8 *)constant;
    void *page = (void *)((uintptr_t)constant & -4096);
    mprotect(page, 8192, PROT_READ | PROT_WRITE), *p ^= 2, l = prove(&cx, &src, st, wit, pf), *p ^= 2, mprotect(page, 8192, PROT_READ);
    check("so does a bit stuck among the program's constants", !l && prove(&cx, &src, st, wit, pf));
    printf("call 0: lane16 %016lx lane20 %016lx input ", x->lane16[0], x->lane20[0]);
    u64 end[25 * NS][8];
    trace8(x, wit, 0, 0, 0, end);
    for (int i = 0; i < 160; i++) printf("%02x", wit[i]);
    printf(" output ");
    for (int i = 0; i < 32; i++) printf("%02x", (u8)(end[M0 / 64 + i / 8][0] >> i % 8 * 8));
    puts("");
    return failed;
}
