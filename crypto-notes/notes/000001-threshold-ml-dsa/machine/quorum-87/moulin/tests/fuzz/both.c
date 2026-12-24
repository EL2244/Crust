/* both r|c TRACE ROUNDS SEED SECONDS: recorded calls of coord (stage.py) or batchcoord (trace.c), changed, on the printed C under sanitizers and on the binaries; replies and stores are compared. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
typedef uint8_t u8; typedef uint64_t u64;
typedef struct { void *ctx; int (*commit)(); void (*reveal)(); void (*reply)(); void (*reveal32)(); } io_t;
typedef void ent(const io_t *, void *, u8 *, u64, u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64);
#define D(x) ent prog_##x, phase_##x, batch_##x;
D(r_open) D(r_take) D(r_next) D(r_call) D(r_claim) D(h_open) D(h_take) D(h_next) D(h_call) D(l_open) D(l_note) D(l_sheet) D(l_form) D(l_load) D(l_list) D(l_tell) D(l_step) D(l_same)
static ent *F[2][18] = {{prog_r_open, prog_r_take, prog_r_next, prog_r_call, prog_r_claim, prog_h_open, prog_h_take, prog_h_next, prog_h_call, prog_l_open, prog_l_note, prog_l_sheet, prog_l_form, prog_l_load, prog_l_list, prog_l_tell, prog_l_step, prog_l_same},
 {phase_r_open, phase_r_take, phase_r_next, phase_r_call, phase_r_claim, phase_h_open, phase_h_take, phase_h_next, phase_h_call, batch_l_open, batch_l_note, batch_l_sheet, batch_l_form, batch_l_load, batch_l_list, batch_l_tell, batch_l_step, batch_l_same}};
static u64 WC[18] = {8, 65, 63115, 12289, 12289, 8, 8, 8, 4097, 9665, 29608, 27437, 1218, 29544, 4840, 97200, 115288, 130};
static u64 WI[18] = {WORK};      /* workspaces of the binaries, from image.spec */
static u64 s = 88172645463325252ULL; static u64 rnd(u64 n) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return n ? s % n : 0; } /* xorshift64 (Marsaglia) */
/* a block that ends at a guard page, with a guard page before the rounded start */
static u8 *guard(u64 n) { u64 r = (n + 4095) & ~4095ULL; u8 *z = mmap(0, r + 8192, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (z == MAP_FAILED) abort(); if (r) mprotect(z + 4096, r, 3); return z + 4096 + r - n; }
static void unguard(u8 *p, u64 n) { if (!p) return; u64 r = (n + 4095) & ~4095ULL; munmap(p + n - r - 4096, r + 8192); }
typedef struct { u8 *p; u64 n; int rep, com, late; const u8 *at; u8 *pub, *sec; u64 pn, sn; int badc; } got;
static int kept(void *x, u8 *p, u64 n, const u8 *q, u64 m) { got *g = x; g->com++; g->late |= g->rep; g->badc |= p != g->pub || n != g->pn || q != g->sec || m != g->sn; return 1; }
static void shown() {}
static void told(void *x, const u8 *o, u64 n, const u8 *q, u64 m) { got *g = x; g->rep++; free(g->p); g->p = malloc(n + 1); memcpy(g->p, o, g->n = n); g->at = o; g->badc |= m != 0; }
typedef struct { u64 id, pn, sn; u8 *pub[2], *sec[2]; } store;
static store S[300]; static int ns;
static u64 calls[18], diff[18], said[18], odd[18], inpub[18], inwork[18], bent;
static u8 *W[2][18];
static void drop(store *z) { for (int k = 0; k < 2; k++) unguard(z->pub[k], z->pn), unguard(z->sec[k], z->sn), z->pub[k] = z->sec[k] = 0; }
static void fresh(store *z, u64 pn, u64 sn) { drop(z); z->pn = pn; z->sn = sn; for (int k = 0; k < 2; k++) z->pub[k] = guard(pn), z->sec[k] = guard(sn); }
static int secdiff(store *z) { return z->pub[0] && (memcmp(z->pub[0], z->pub[1], z->pn) || (z->sn && memcmp(z->sec[0], z->sec[1], z->pn == 1 << 20 && z->pub[0][4] < 16 && rnd(8) ? 1 << 22 : z->sn))); }
static int last_e; static u64 last_n[4];
static void run(int e, store *z, u64 sn, u8 **a, u64 *n, u8 **ledger) { got g[2]; memset(g, 0, sizeof g); last_e = e; memcpy(last_n, n, 32);
  for (int k = 0; k < 2; k++) { u8 *x[4]; for (int i = 0; i < 4; i++) { static u8 *ar[4]; if (!ar[i]) ar[i] = guard(1 << 26) + (1 << 26); x[i] = ledger && i == 2 ? ledger[k] : k ? ar[i] - n[i] : malloc(n[i]); if (!(ledger && i == 2)) memcpy(x[i], a[i], n[i]); }
    u64 wn = k ? WI[e] : (WC[e] + 7) & ~7ULL; if (!W[k][e]) W[k][e] = k ? guard(wn) : malloc(wn); memset(W[k][e], rnd(256), !rnd(50) || wn < 8192 ? wn : 8192);
    static u8 one[1]; g[k].pub = z->pub[k]; g[k].pn = z->pn; g[k].sec = sn ? z->sec[k] : z->sec[k] + z->sn; g[k].sn = sn; io_t io = {g + k, kept, shown, told, shown};
    F[k][e](&io, W[k][e], g[k].pub, g[k].pn, g[k].sec, sn, x[0], n[0], x[1], n[1], x[2], n[2], x[3], n[3]);
    if (!k) inpub[e] += g[k].n && g[k].at >= z->pub[k] && g[k].at < z->pub[k] + z->pn;
    for (int i = 0; i < 4; i++) if (!(ledger && i == 2)) { if (memcmp(x[i], a[i], n[i])) odd[e] += 1000; if (!k) free(x[i]); }
    odd[e] += g[k].rep != 1 || g[k].com != 1 || g[k].late || g[k].badc; }
  calls[e]++; said[e] += g[0].n > 3 || (g[0].n == 1 && g[0].p[0]); u64 pc = e < 5 ? (e == 2 ? 1 << 17 : 4096) : e < 9 ? 40000 : z->pn < (1 << 20) ? z->pn : 1 << 20;
  if (g[0].n != g[1].n || memcmp(g[0].p, g[1].p, g[0].n) || memcmp(z->pub[0], z->pub[1], pc)) { if (!diff[e]++) printf("DIFF e%d n %lu %lu %lu %lu reply %lu %lu\n", e, n[0], n[1], n[2], n[3], g[0].n, g[1].n); }
  free(g[0].p); free(g[1].p); }
static void resize(u8 **a, u64 *n, u64 l, int junk) { u8 *b = calloc(1, l + 1); memcpy(b, *a, l < *n ? l : *n); if (junk) for (u64 u = *n; u < l && u < *n + 100000; u++) b[u] = rnd(256); free(*a); *a = b; *n = l; }
static void bend(u8 **a, u64 *n, int hot, int hn) { u64 l = *n; int how = rnd(6); bent++;
  if (how == 0) resize(a, n, (u64[]){0, 1, 2, 16, 32, 33, 79, 80, 81, 63, 64, 65, 67, 68, 228, 229, 230, 261, 5440, 8813, l + 1, l ? l - 1 : 0, l + 32, l > 32 ? l - 32 : 0, l + 64, l > 64 ? l - 64 : 0, 2 * l, l / 2, rnd(99999), rnd(300), 1 << 20, rnd(9) ? rnd(4000) : 1 << 24, rnd(9) ? rnd(30000) : (1 << 25) + 1}[rnd(33)], rnd(2));
  else if (how == 1 && hn) for (u64 u = rnd(3) + 1; l && u--;) (*a)[(hot + rnd(hn)) % l] = (u8[]){0, 1, 2, 3, 127, 128, 191, 192, 193, 194, 254, 255, rnd(256), rnd(256), rnd(32), 192 + rnd(64)}[rnd(16)];
  else if (how == 2) for (u64 u = rnd(3) + 1; l && u--;) (*a)[rnd(l < 300 ? l : 300)] = rnd(3) ? rnd(256) : 255;
  else if (how == 3) for (u64 u = rnd(300) + 1; l && u--;) (*a)[rnd(l)] = rnd(3) ? rnd(256) : 255;
  else if (how == 4) { u64 o = rnd(l), c = rnd(l - o + 1); memset(*a + o, rnd(2) ? 255 : 0, c); }
  else if (l) (*a)[l - 1 - rnd(l < 200 ? l : 200)] ^= 1 << rnd(8); }
void __sanitizer_set_death_callback(void (*)(void)) __attribute__((weak));
static void death(void) { printf("DEATH in e%d n %lu %lu %lu %lu\n", last_e, last_n[0], last_n[1], last_n[2], last_n[3]); fflush(stdout); }
int main(int c, char **v) { int batchcoord = v[1][0] == 'c', wild = v[1][1] == 'w'; s ^= atoll(v[4]) * 0x9e3779b97f4a7c15ULL; time_t t0 = time(0), lim = atoi(v[5]); u64 sd = 0; if (__sanitizer_set_death_callback) __sanitizer_set_death_callback(death);
  for (int r = atoi(v[3]) > 1; r < atoi(v[3]) && time(0) - t0 < lim; r++) { FILE *t = fopen(v[2], "rb"); u64 rate = r ? 1 : 1ULL << 60, h[8]; uint32_t q[5];
    while ((batchcoord ? fread(h, 8, 8, t) == 8 : fread(q, 4, 5, t) == 5) && time(0) - t0 < lim) { int e = batchcoord ? 9 + h[0] : q[0]; u8 *a[4]; u64 n[4];
      for (int i = 0; i < 4; i++) { n[i] = batchcoord ? h[4 + i] : q[1 + i]; if (fread(a[i] = malloc(n[i] + 1), 1, n[i], t) != n[i]) goto out; }
      if (!batchcoord) { int p = e > 4, open = e % 5 == 0; store *z = S + p;
        if (open) { if (r) rate = (u64[]){3, 10, 40, 400}[rnd(4)]; sd += secdiff(z); if (!wild || rnd(3) || !z->pub[0]) fresh(z, 1 << 20, p ? 0 : 1 << 25); }
        if (e == 4 && r && rnd(30)) goto skip;
        if (!rnd(rate)) { int m = e % 5;
          if (open) { int i = rnd(4 - 2 * p); bend(a + i, n + i, p ? (i ? 8808 : rnd(2) ? 64 : 129) : i == 2 ? 2600 : 32, p ? 5 : i == 2 ? 4 : 8); }
          else if (m == 1) { if (rnd(3)) bend(a, n, 0, 8); else a[1][0] = rnd(rnd(2) ? (p && !wild ? 128 : 256) : 8); }
          else for (u64 u = 0; u < n[0]; u++) a[0][u] = rnd(2) ? rnd(8) : rnd(u || m != 3 || wild ? 256 : 128);
          if (!open && !rnd(4)) { /* a further call in any order */ int f = (p ? 6 : 1) + rnd(p ? 3 : 4); u8 b0[3] = {rnd(2) ? rnd(8) : rnd(128), rnd(2) ? rnd(8) : rnd(256), rnd(7)}, b1[1] = {rnd(2) ? rnd(8) : rnd(128)}, *x[4] = {b0, b1, b0, b0}; u64 l[4] = {(u64[]){0, 0, 1, 2, 3}[f % 5], f % 5 == 1, 0, 0};
            if (f % 5 == 1) x[0] = a[0], l[0] = n[0]; run(f, z, z->sn, x, l, 0); }
          if (!open && !rnd(6)) goto skip; }
        run(e, z, z->sn, a, n, 0); if (!open && r && !rnd(4 * rate)) run(e, z, z->sn, a, n, 0); }
      else { store *bk = S, *z = bk; int m = h[0];
        if (m == 0) { if (r) rate = (u64[]){2, 4, 10, 30}[rnd(4)]; sd += secdiff(bk); fresh(bk, 1 << 19, 1 << 25); if (r & 1) for (int k = 0; k < 2; k++) memset(bk->sec[k], 255 - (r & 2) * 40, 1 << 22); }
        if (m >= 6) { int k; for (k = 1; k <= ns && S[k].id != h[1]; k++); if (k > ns) { ns = k; S[k].id = h[1]; } z = S + k;
          if (m == 6) { sd += secdiff(z); u64 pa = h[2], pb = h[3]; if (r && !rnd(6)) { if (rnd(2)) pa = (u64[]){0, 1, 108799, 108800, pa - 1, pa + 1, pa / 2}[rnd(7)]; else pb = (u64[]){0, 1, 85671, 85672, pb - 1, pb + 1, pb / 2}[rnd(7)]; } fresh(z, pa, pb); } }
        int reps = r && m >= 2 && m <= 5 ? 6 : 1;
        if (r && (m == 0 || m == 1)) for (int u = 0; u < 8; u++) { /* trial on a copy of the coordinator's record */ static store Y; u8 *x[4]; u64 l[4]; if (!Y.pub[0]) fresh(&Y, 1 << 19, 1 << 25);
          for (int k = 0; k < 2; k++) memcpy(Y.pub[k], bk->pub[k], 1 << 19);
          for (int i = 0; i < 4; i++) memcpy(x[i] = malloc(n[i] + 1), a[i], l[i] = n[i]);
          for (int w = rnd(2) + 1; w--;) { int i = m ? 0 : rnd(2); bend(x + i, l + i, m ? 0 : i ? 8808 : 64, m ? 40 : i ? 5 : 12); }
          run(9 + m, &Y, 0, x, l, 0);
          for (int w = 0; w < 3; w++) { u8 k2[65] = {rnd(2) ? rnd(8) : rnd(256), rnd(2)}, *y[4] = {x[0], k2, x[0], x[0]}; u64 j[4] = {l[0], 2, rnd(2) * 64 * rnd(9) % (l[0] + 1), rnd(l[0] + 1)}; run(12, &Y, Y.sn, y, j, 0);
            u64 j2[4] = {rnd(44) % (l[0] + 1), 0, 0, 0}; run(11, &Y, Y.sn, y, j2, 0); }
          for (int i = 0; i < 4; i++) free(x[i]); }
        for (int u = 0; u < reps; u++) { u8 *x[4]; u64 l[4]; for (int i = 0; i < 4; i++) memcpy(x[i] = malloc(n[i] + 1), a[i], l[i] = n[i]);
          if (r && (m >= 2 && m <= 5 ? u : !rnd(m < 2 ? 20 * rate : 2 * rate))) for (int w = rnd(2) + 1; w--;) { int i = rnd(4);
            if (m == 3 && i == 1) x[1][0] = rnd(2) ? rnd(10) : rnd(256), x[1][1] = rnd(wild ? 256 : 2);
            else if (m == 5 && i == 0) x[0][0] = rnd(256), x[0][1] = rnd(2) ? rnd(94) : rnd(256);
            else if ((m == 4 || m == 6) && i == 1) { if (rnd(2)) x[1][0] = rnd(2) ? rnd(10) : rnd(256); else { bend(x + 1, l + 1, 0, 0); if (!l[1]) resize(x + 1, l + 1, 1, 0); } }
            else if (m == 6 && i == 2) continue;
            else if (m == 8 && i == 2) x[2][rnd(64)] ^= 1;
            else if ((m == 1 || m == 2 || m == 7) && i) bend(x, l, m == 2 ? 32 : 0, m == 2 ? 8 : 40);
            else if ((m == 0 && i > 1) || (m == 8 && i == 3)) continue;
            else bend(x + i, l + i, 0, 40); }
          run(e, z, m < 2 ? 0 : z->sn, x, l, m == 6 ? bk->pub : 0);
          if (m >= 6 && z->pn > 1 << 20 && memcmp(z->pub[0], z->pub[1], z->pn)) diff[e]++;
          for (int i = 0; i < 4; i++) free(x[i]); } }
      skip: for (int i = 0; i < 4; i++) free(a[i]); }
    out: fclose(t); }
  for (int k = 0; k <= ns + 1; k++) sd += secdiff(S + k);
  printf("bent %lu, sec differs %lu\n", bent, sd); for (int e = 0; e < 18; e++) if (calls[e]) printf("e%d calls %lu said %lu diff %lu odd %lu inpub %lu\n", e, calls[e], said[e], diff[e], odd[e], inpub[e]); return 0; }
