// stand-in transcript, for timing: duplex over Keccak-p[12], 160 B blocks, nonce lane 20, g ground bits
// (Section E of the page specifies an oracle other than Keccak, which also hashes the statement)
typedef struct {
    u64 s[25];
    int pos;
    F *pf;
    int n, ver, bad;
    long calls;
} Tr;
static void tr_abs(Tr *t, F a) {
    u64 w[2];
    memcpy(w, &a, 16);
    if (t->pos == 20) {
        kp(t->s, 12);
        t->calls++;
        t->pos = 0;
    }
    t->s[t->pos++] ^= w[0];
    t->s[t->pos++] ^= w[1];
}
static void tr_send(Tr *t, F *a, int n) {
    for (int i = 0; i < n; i++) {
        if (t->ver)
            a[i] = t->pf[t->n];
        else
            t->pf[t->n] = a[i];
        t->n++;
        tr_abs(t, a[i]);
    }
}
// COIN records the challenges; with FORCE they are read from it
static F COIN[8192];
static int NC, FORCE;
static F tr_ch(Tr *t, int g) {
    if (FORCE) {
        t->n++;
        return COIN[NC++];
    }
    u64 mk = (1ULL << g) - 1, nn;
    t->s[24] ^= 0x100 + t->pos;
    if (t->ver) {
        u128 q = fu(t->pf[t->n++]);
        if (q >> 32) t->bad = 1;
        nn = (u64)q;
    } else {
        for (nn = 0;; nn += 8) {
            V A[25];
            for (int i = 0; i < 25; i++) A[i] = _mm512_set1_epi64(t->s[i]);
            A[20] = vx(A[20], _mm512_add_epi64(_mm512_set1_epi64(nn), _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0)));
            kp8(A, 12);
            __mmask8 k = _mm512_testn_epi64_mask(A[2], _mm512_set1_epi64(mk));
            if (k) {
                nn += __builtin_ctz(k);
                break;
            }
        }
        t->pf[t->n++] = uf(nn);
    }
    t->s[20] ^= nn;
    kp(t->s, 12);
    t->calls++;
    t->pos = 0;
    if (t->s[2] & mk) t->bad = 1;
    return COIN[NC++ & 8191] = _mm_set_epi64x(t->s[1], t->s[0]);
}
