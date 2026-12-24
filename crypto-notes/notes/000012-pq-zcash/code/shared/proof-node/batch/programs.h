// programs in slot form, deferred tables (include after interface.h)
#pragma once
// index groups: row = G2<<12|G1<<6|G0 (GB2,6,6 bits); inner = G5<<14|G4<<6|G3 (2,8,6); outer = G7<<6|G6 (9,6). Tables are zero off their support.
// program table: G0..2 slot p; G5 sel (0 A,1 B,2 C,3 D); G4 = slotbit<<5|lane, G3 = z; G6 = pair h; G7 = unit<<3|sub
typedef struct {
  u32 tab, val, fac[8];
} Clm; // fac[g] = factor id or ~0 (vector e_0); val = index of the value among the x slots
typedef struct {
  u32 grp, off, len;
} Fac; // x slots off..off+len, off aligned to the power of two >= len
// type section: kind letter, export type and digest type, the record of the child (pg = digest of its program); z[0] = deleted check + 1
enum { yLANE, yLEAF, yMRG, yRNK };
typedef struct {
  u32 fd[8], pg[8], xt[8], ty, rank, g, xw, ns, par, z[2];
  int h[80], q[16];
} Ch;
typedef struct {
  u32 k, ty, n, par, z[4], xt[8];
  Ch c[7];
  u32 y[112];
} Ty;
typedef struct {
  u32 C, H, inb, nu, sp, ns, nx, nview, nphi, natom, nform, nent, ncoef, npub, nword, nop, nin, ncall, nclm, nfac, voff,
      rank, cls[14], gb[8],
      pad[20]; // 64 words; cls[s] = first slot of rows of size 2^s (descending s), cls[13] = slots of list pairs, in front (top only); ns = slots used; gb = group bits of the node that accumulates this program's claims
  F *view, *coef;
  u32 *phi, *atom, *fo, *ent, *S[4], *op, *loc, *ct;
  Clm *clm;
  Fac *fac;
  Ty *ty;
  u8 dg[32];
} Pg;
// view[128*v+i] = image of bit i; phi[2k] = place, phi[2k+1] = view; atom[3a] = outer, +1 phi, +2 word; form f = ent[2e] atom, ent[2e+1] coef for fo[f]<=e<fo[f+1]; form 0 = zero; coef[0] = 1; view 0 = identity
// S[0..2][p], p<ns: forms of a, b, c; S[3][x], x<nx. places: 2g+c, g<10 (cv0 cv1 m0..m3 s0..s3), c = call parity; 20+j, j<32 hint words; 52+i public word i (weight 1 at inner position i of unit nu-1, in = 0)
static inline int ppos(int pl, int b) {
  if (pl >= 52) return pl - 52;
  if (pl >= 20) return (pl - 20) << 7 | b;
  int p = b & 3;
  return !(p % 3) << 11 | (pl / 2 + 10 * (p > 1)) << 6 | (pl & 1) << 5 | (b & 28) | b >> 5;
}
static const int GMX[8] = {6, 6, GB2, 6, 8, 2, 6, 9};
#define PGSEC(X) \
  X(view, 16L * 128 * P->nview) \
  X(coef, 16L * P->ncoef) X(phi, 8L * P->nphi) X(atom, 12L * P->natom) X(fo, 4L * P->nform + 4) X(ent, 8L * P->nent) \
      X(S[0], 4L * P->ns) X(S[1], 4L * P->ns) X(S[2], 4L * P->ns) X(S[3], 4L * P->nx) X(op, 4L * P->nop) \
          X(loc, 4L * P->nword) X(ct, 4096L * P->C) X(clm, 40L * P->nclm) X(fac, 12L * P->nfac) X(ty, 4096)
int pg_census(const Pg *);
static inline Pg *pg_load(const char *fn) {
  FILE *f = fopen(fn, "rb");
  if (!f) {
    printf("no %s\n", fn);
    exit(3);
  }
  fseek(f, 0, 2);
  long n = ftell(f);
  rewind(f);
  u8 *b = (u8 *)aligned_alloc(64, n + 127 & -64);
  if (fread(b, 1, n, f) != (size_t)n) exit(3);
  fclose(f);
  Pg *P = (Pg *)calloc(1, sizeof *P);
  memcpy(P, b, 256);
  b3(P->dg, 32, b, n);
  long o = 256;
#define X_(m, z) \
  *(void **)&P->m = b + o; \
  o += (z) + 63 & -64;
  PGSEC(X_) if (o != n) exit(3);
  if ((n = pg_census(P))) {
    printf("%s: census rule %ld\n", fn, n);
    exit(7);
  }
  return P;
}
// tables: 0..3 NU_L; 4..6 NW_L (3+L, L=1..3); 7..10 NC_L; 11.. programs
enum { TNU = 0, TNW = 3, TNC = 7, TP = 11, TMAX = 48 };
void tb_init(void);
int tb_prog(int id, const Pg *P);
// nr = sum gb quadratic rounds (m0, m2 sent, tr_ch(t,1)) in group order 2,1,0,5,4,3,7,6, top bit first, on sum_k wk[k] sum_c wc[c] <T_c, u_kc>; X[k*nx+i] = x slots of child k; out pt[g][], T[tab] = value of each used table at pt
void ac_rounds(Tr *t, const Pg *P, long K, const F *X, const F *wk, const F *wc, F pt[8][9], F *T);
