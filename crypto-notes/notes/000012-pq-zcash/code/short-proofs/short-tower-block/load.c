// Reads the program and the formats, from a circuit file or from a folder of parts, and checks their shape.
#include "interface.h"
#include "oracle.h"
#include "top.h"
#include "blake3.h"
#include "top_census.h"

static u8 *slurp(const char *path, size_t *n) {
  FILE *f = fopen(path, "rb");
  if (!f) return 0;
  fseek(f, 0, SEEK_END);
  *n = ftell(f);
  rewind(f);
  u8 *b = aligned_alloc(64, *n + 127 & -64);
  if (fread(b, 1, *n, f) != *n) return 0;
  fclose(f);
  return b;
}
// the word that form f is, if it is one word under the identity with coefficient 1; otherwise 0
static u32 plain_word(const Pg *P, u32 f) {
  if (P->fo[f + 1] != P->fo[f] + 1) return 0;
  const u32 *e = P->ent + 2 * P->fo[f], *a = P->atom + 3 * *e;
  return e[1] || P->phi[2 * a[1] + 1] ? 0 : a[2];
}
static int is_bit(const Pg *P, u32 f) {
  if (P->fo[f + 1] != P->fo[f] + 1) return 0;
  const u32 *e = P->ent + 2 * P->fo[f], *a = P->atom + 3 * *e;
  const F *v = P->view + 128 * P->phi[2 * a[1] + 1];
  int n = 0;
  for (int i = 0; i < 128; i++) n += fz(v[i]) ? 0 : fe(v[i], F1) ? 1 : 2;
  return !e[1] && a[2] && n == 1;
}
// Slots 4 i .. 4 i + 3 hold a live bit times the words of item i and, for even i, of its anchor; slots of the fourth
// kind 16 i .. 16 i + 15 hold its index bits and its live bit.
static int list_layout(const Top *T) {
  const Pg *P = T->P;
  for (u32 p = 0; p < P->cls[12]; p++) {
    u32 i = p / 4, used = p < P->cls[13] && (i % 2 == 0 || p % 4 < 2);
    if (P->S[2][p] || (used ? P->S[0][p] != P->S[0][4 * i] || !is_bit(P, P->S[0][p]) || !plain_word(P, P->S[1][p])
                            : P->S[0][p] | P->S[1][p]))
      return 0;
  }
  for (u32 x = 0; x < P->pad[1]; x++) {
    u32 i = x / 16, t = x % 16, f = P->S[3][x];
    if (i % 2 && !t && T->bounded) {
      if (!f) return 0; // twice the bound of the cell before
      continue;
    }
    if (i % 2 || t >= T->la && t < 15 ? f != 0 : t < 15 ? !is_bit(P, f) : f != P->S[0][4 * i]) return 0;
  }
  return 1;
}
// Pads and products are hint words of their own. Only their pad slots and their product rows read them.
static int pad_layout(const Pg *P) {
  u8 *role = calloc(1, P->nword), *reads = calloc(1, P->nform), *product = calloc(1, P->ns);
  u32 *row = calloc(4, P->nword), *X = P->S[3] + P->pad[1], last = P->pad[3];
  int ok = last >= P->cls[0] && last < P->ns;
  for (const u32 *p = P->op; *p; p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5) {
    if (*p == 1 && p[2] == 16 && !~p[3]) role[p[1]] = 1; // read freely
    if (*p == 2 && p[2] == 1 && ~p[3]) role[p[3]] = 2, row[p[3]] = p[1];
  }
  for (int i = 0; ok && i < PAD_SLOTS + 3; i++) {
    int j = i - PAD_SLOTS, third = j < 0 ? i < 3 * PAD_TRIPLES && i % 3 == 2 : j == 2;
    u32 w = plain_word(P, j < 0 ? X[i] : P->S[j][last]), place = P->loc[w] & 4095, r = row[w];
    ok = w && place >= 20 && place < 52 && role[w] == 1 + third;
    if (ok && third) {
      ok = r >= P->cls[0] && plain_word(P, P->S[2][r]) == w &&
           (j < 0 ? P->S[0][r] == X[i - 2] && P->S[1][r] == X[i - 1] : r == last);
      product[r] = 1;
    }
    role[w] = 3;
  }
  for (u32 f = 0; f < P->nform; f++)
    for (u32 e = P->fo[f]; e < P->fo[f + 1]; e++) reads[f] |= role[P->atom[3 * P->ent[2 * e] + 2]] == 3;
  for (u32 p = 0; ok && p < P->ns; p++) ok = product[p] || !(reads[P->S[0][p]] | reads[P->S[1][p]] | reads[P->S[2][p]]);
  for (u32 x = 0; ok && x < P->pad[1]; x++) ok = !reads[P->S[3][x]];
  free(role), free(reads), free(product), free(row);
  return ok;
}
static const char *program(Top *T, const u8 *b, size_t n) {
  if (n < 256 + 4096 || n >> 27) return "program: size";
  Pg *P = T->P = calloc(1, sizeof *P);
  memcpy(P, b, 256);
  if (P->nview > 4096 || (P->ncoef | P->nphi | P->natom | P->nform | P->nent | P->ns | P->nx | P->nop | P->nword) >> 24 ||
      P->C > 32 || P->nclm || P->nfac)
    return "program: counts";
  long o = 256;
  PGSEC(X_)
  if (o != n) return "program: size";
  static char why[32];
  int rule = pg_census(P);
  if (rule) return sprintf(why, "program: census rule %d", rule), why;
  T->lb = log2_up(P->cls[13] / 4);
  T->la = P->pad[12];
  T->bounded = P->nx > 16 && P->S[3][16];
  if (P->cls[13] != 4 << T->lb || T->lb < 7 || T->lb + 4 > P->sp || P->pad[0] || P->pad[1] != 16 << T->lb ||
      P->pad[2] != PAD_SLOTS || P->nx != P->pad[1] + PAD_SLOTS || T->la < 1 || T->la > 15 || P->pad[13] ||
      P->pad[14] != 1 || P->npub != 1)
    return "program: header";
  if (!list_layout(T)) return "program: live bits or index bits";
  if (!pad_layout(P)) return "program: pads";
  return 0;
}
static const char *formats(Top *T, const u8 *b, size_t n) {
  if (!n || n % sizeof(Format) || n > 16 * sizeof(Format)) return "formats: size";
  T->format = (const Format *)b;
  T->formats = n / sizeof(Format);
  for (int i = 0; i < T->formats; i++) {
    const Format *f = T->format + i;
    if (f->g > 6 || f->three != 3 || f->one != 1 || f->live > 1 || T->bounded && !f->live || f->margin < 4 || f->margin > 12 || f->fb0 != 1 ||
        f->ln < 8 || f->ln > 20 || f->levels < 2 || f->levels > 7 || f->g2 != f->g || f->one2 != 1 || f->last > 1024)
      return "formats: header";
    long segments = (units(T, f) - 1L << f->g) + 1;
    if (f->chunks != segments + (1 << f->ln - 3) - 1 >> f->ln - 3 || f->chunks > 16 || units(T, f) > 256)
      return "formats: message length";
    int ni = 9 + log2_up(T->P->C) + f->g, ln = f->g + T->lb;
    if (ni > 19 || 8 * ni + 200 + f->live * ln * (ln - 1) + 14 + 2 * T->la + 8 * ln > PAD_SLOTS - 3 * PAD_TRIPLES ||
        8 + f->live * ln > PAD_TRIPLES || 68 + 3 * f->g + 3 * T->P->sp + 2 * log2_up(T->P->nu) > 192)
      return "formats: more pads than the program has";
    int k = f->ln + 5;
    for (int l = 0; l < MAX_LEVELS; l++) {
      const Level *q = f->level + l;
      if (l >= f->levels) {
        if (memcmp(q, &(Level){0}, sizeof *q)) return "formats: unused level";
        continue;
      }
      if (l) k -= q->fold;
      if ((l ? q->fold < 2 || q->fold > 5 : q->fold != 1) || q->log_coset != k || q->cosets & q->cosets - 1 ||
          q->cosets < 16 || k + log2_up(q->cosets) > 30 || !q->queries || q->queries > MAX_QUERIES ||
          q->query_bits > 30 || q->fold_bits + f->margin > 30 || q->samples != (l ? q->fold + 3 : SAMPLES) || q->zero)
        return "formats: level";
    }
    if (k < 2 || f->last != 256 * segments + (1L << f->ln + 5 - k) - 1 >> f->ln + 5 - k) return "formats: last vector";
  }
  return 0;
}
// Section 10 holds the verifiers' source files. Under a pinned digest they must be those that this program was built from.
static int own_source(const u8 *b, size_t n) {
  const u64 *h = (const u64 *)b;
  size_t at = 1024;
  for (int i = 0; i < 10; i++)
    if (h[24 + i] > n || (at += h[24 + i] + 63 & -64) > n) return 0;
  if (h[34] < 32 || h[34] > n - at) return 0;
  u8 d[32];
  char hex[65];
  b3(d, 32, b + at + 32, h[34] - 32);
  for (int i = 0; i < 32; i++) sprintf(hex + 2 * i, "%02x", d[i]);
  return !strcmp(hex, SOURCES);
}
// The circuit file: a header of 128 words, then sections padded to 64 bytes; word 24 + i is the length of section i.
const char *top_read(Top *T, const u8 *b, size_t n) {
  const u64 *h = (const u64 *)b;
  if (n < 1024 || h[0] != 0x6567616d692d7170 || h[12] > 32 || h[24] > n || h[25] > n || h[26] > n) return "circuit file";
  size_t at1 = 1024 + (h[24] + 63 & -64), at2 = at1 + (h[25] + 63 & -64);
  if (at2 + h[26] > n) return "circuit file";
  const char *e = program(T, b + at2, h[26]);
  if (e || (e = formats(T, b + at1, h[25]))) return e;
  if (h[11] != T->lb || h[14] != T->la || h[13] != T->formats) return "circuit file: header";
  if (getenv("PIN") && !own_source(b, n)) return "circuit file: not this program's source";
  T->first = h[12];
  g_digest(b, n, T->digest);
  return 0;
}
const char *top_open(Top *T, const char *path) {
  char s[1024];
  size_t n, m;
  f_init();
  snprintf(s, sizeof s, "%s/top.prog", path);
  u8 *p = slurp(s, &n);
  if (!p) return (p = slurp(path, &n)) ? top_read(T, p, n) : "no circuit file";
  snprintf(s, sizeof s, "%s/top.fmt", path);
  u8 *f = slurp(s, &m);
  const char *e = f ? program(T, p, n) : "no top.fmt";
  if (e || (e = formats(T, f, m))) return e;
  // a folder has no header: its digest covers the two parts
  u8 *both = malloc(n + m);
  memcpy(both, f, m);
  memcpy(both + m, p, n);
  g_digest(both, n + m, T->digest);
  free(both);
  T->first = 0;
  return 0;
}
