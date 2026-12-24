// The wallets of a batch, as the block prover and the validator see them.
#include <math.h>
#include "../../../shared/gate-statement/sample.h"
#define RB 2048 // a record: statement, table digest, stub, last chaining value, positions, flag
#define BB 45056
static char *REC, *BODY, *DER;
static int nstub, nbody;
alignas(64) static Pub xr;
static int stub(char *b, int w) {
    int n = 0;
    auto put = [&](void *p, int l) {
        w ? memcpy(b + n, p, l) : memcpy(p, b + n, l);
        n += l;
    };
    put(&xr, 256);
    put(DG, 64);
    put(ms, 16 * 67);
    put(up + 1312, 16);
    return n + col_stub(b + n, w);
}
extern "C" {
void bw_init(int wide) {
    init();
    setenv("AR", wide ? "222222" : "444", 1);
    setenv("GB", "4", 1);
    kk = 64;
    RR = 26;
    col_init(52, kk, 512, RR);
}
// B wallets with distinct witnesses and one table; cheat = i makes wallet i again, with an output worth one more
// or, if other is 1 or 2, honestly but with a bit changed in the table's digest or in its copy in the statement
int other;
void bw_make(int B, int cheat) {
    static Wit *w;
    static Pub *x;
    static int n;
    static u64 sd[4];
    if (!n) {
        n = B;
        w = (Wit *)aligned_alloc(64, (B * sizeof *w + 63) & ~63);
        x = (Pub *)aligned_alloc(64, B * sizeof *x);
        REC = (char *)aligned_alloc(64, (long)B * RB);
        BODY = (char *)aligned_alloc(64, (long)B * BB);
        DER = (char *)aligned_alloc(64, B * 8192L);
        memset(REC, 0, (long)B * RB);
        memset(DER, 0, B * 8192L);
        for (int p = 0; p < 96; p++)
            for (int c = 0; c < 160; c++) put(Tb(p, c / 8), c % 8, rk()), tx(p, c) = p < 94 ? rn() >> 24 : 0;
        for (int i = 0; i < sizeof TL / 8; i++) ((u64 *)TL)[i] = rn();
        sd[0] = rn();
        sd[1] = rn();
        for (int i = 0; i < B; i++) {
            memset(x + i, 0, sizeof *x);
            x[i].par = K{52 << 24 | kk << 16 | RR, 512};
            mkw(w[i], x[i], i % 4 != 1 && i % 4 != 3, i % 4 < 2);
            for (int l = 0; l < 2; l++)
                if (w[i].tau[l]) w[i].row[l] = (2 * i + l) % 64, w[i].col[l] = (2 * i + l) / 64;
        }
        for (int i = 0; i < B; i++) gen(w[i], x[i]), rows(w[i]);
        publish();
        for (int i = 0; i < B; i++) memcpy(x[i].tab, DG, 32);
    }
    for (int i = 0; i < B; i++)
        if (cheat < 0 || i == cheat) {
            fast = 0;
            sd[2]++;
            Wit v = w[i];
            xr = x[i];
            tabdg(DG);
            if (cheat >= 0) {
                if (!other)
                    v.v[2] += !lazy;
                else if (other == 1)
                    DG[40] ^= 1;
                else
                    ((char *)xr.tab)[3] ^= 1;
            }
            int e = step1(xr) | run<1>(&v, xr, sd);
            if (cheat < 0 && e) abort();
            nstub = stub(REC + (long)i * RB, 1);
            char *b = BODY + (long)i * BB;
            memcpy(b, sv, 2048);
            nbody = 2048 + col_body(b + 2048, 1);
        }
}
// derive the challenges of record i through G; with its body, also check it and list the inputs of its calls
int bw_front(int i, int body) {
    char *r = REC + (long)i * RB, *b = BODY + (long)i * BB;
    stub(r, 0);
    fast = 1;
    if (body)
        memcpy(sv, b, 2048), col_body(b + 2048, 0);
    else
        memset(sv, 0, 2048);
    int e = run<0>(0, xr, 0);
    if (e) return e;
    col_last(r + nstub);
    r[RB - 1] = 1;
    if (body) e = col_load(sv);
    col_der(DER + 8192L * i, 1);
    return e;
}
void bw_shape(int i) {
    stub(REC + (long)i * RB, 0);
    col_der(DER + 8192L * i, 0);
    col_shape();
}
// the validator's own table: its digest under h, and its bytes for the tag under G
const void *bw_table(void *dg, int *nz) {
    memcpy(TT, CACHE, sizeof TT);
    memcpy(TL, CACHE + sizeof TT, sizeof TL);
    tabdg(dg);
    *nz = sizeof CACHE / 64;
    return CACHE;
}
char *bw_rec(int *q) {
    q[0] = nstub;
    q[1] = nbody;
    return REC;
}
char *bw_cache() { return CACHE; }
}
