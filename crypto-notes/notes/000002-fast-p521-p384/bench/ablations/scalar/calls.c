/* calls check FORMS.so LIST          compares each form of LIST with fastp_multiply in portable C: on random scalars, on those
 *                                    near 0, n and powers of two, and on points that have to be refused
 * calls time (FORMS.so LIST)..       times all forms by turns, and ECDH of the C implementation under mulx beside them */
#include "../turns.h"
#include "fastp.h"
#include <dlfcn.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/sendfile.h>

typedef uint8_t u8;
typedef int form(u8 *, const u8 *, const u8 *);
static const char *const order[] = {
    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409"};
static fastp_curve curves[2][3] __attribute__((aligned(64))); /* portable, mulx, mulx with routines */
static fastp_extra extra[2];
static fastp_work work __attribute__((aligned(64)));
static u8 keys[2][64][66], points[2][64][132], seed[32], out[132];

static void draw(int wide, u8 *k, u8 *point) {
  do {
    for (int j = 0; j < 66; j++) k[j] = (u8)rand();
    k[0] &= wide ? 1 : 255;
  } while (fastp_public_key(&curves[wide][1], &work, point, k));
}

static int wrong(form *f, int wide) {
  int size = wide ? 66 : 48, count = 0;
  for (int i = 0; i < 9200; i++) {
    u8 k[66], point[132], a[132], b[132];
    draw(wide, k, point), draw(wide, k, a);
    if (i < 2200) memset(k, 0, size), k[size - 1] = (u8)i, k[size - 2] = (u8)(i >> 8);
    else if (i < 4400) {
      for (int j = 0; j < size; j++) sscanf(order[wide] + 2 * j, "%2hhx", &k[j]);
      for (int j = size - 1, d = i - 2200; d; j--) {
        int t = k[j] - (d & 255);
        k[j] = (u8)t, d = (d >> 8) + (t < 0);
      }
    } else if (i < 6600) {
      int e = (i - 4400) / 4 % (wide ? 521 : 384);
      memset(k, i & 1 ? 255 : 0, size), k[0] &= wide ? 1 : 255, k[size - 1 - e / 8] ^= 1 << e % 8;
      if (i & 2) k[size - 1] ^= 1 + rand() % 255;
    } else if (i >= 9100) memset(point + i % 2 * size, 255, size); /* not below p */
    else if (i >= 9000) point[rand() % (2 * size)] ^= 1 << rand() % 8; /* not on the curve */
    int status = fastp_multiply(&curves[wide][0], &extra[wide], &work, a, k, point, seed);
    count += status != f(b, k, point) || memcmp(a, b, 2 * size);
  }
  return count;
}

typedef struct { form *f; int wide, choice, i; } job;
static void call(void *x) {
  job *j = x;
  int i = j->i++ % 64;
  if (j->f ? j->f(out, keys[j->wide][i], points[j->wide][i])
           : fastp_ecdh(&curves[j->wide][j->choice], &work, out, keys[j->wide][i], points[j->wide][i], seed)) abort();
}
static void add(form *f, int wide, int choice, const char *name) {
  job *j = malloc(sizeof *j);
  *j = (job){f, wide, choice, 0};
  turn("mul", wide ? 521 : 384, "scalar", "mul", name, 0, call, j)->calls = 4;
}

/* load takes a copy, so that each process has the code in other physical pages. */
static void *load(const char *path) {
  char name[40];
  int from = open(path, O_RDONLY), to = memfd_create("forms", 0);
  while (sendfile(to, from, 0, 1 << 30) > 0) {}
  snprintf(name, sizeof name, "/proc/self/fd/%d", to);
  return dlopen(name, RTLD_NOW);
}

int main(int argc, char **argv) {
  int check = argc == 4 && !strcmp(argv[1], "check"), bad = 0;
  for (int wide = 0; wide < 2; wide++) {
    for (int i = 0; i < 3; i++)
      if (fastp_init(&curves[wide][i], &work, wide ? 521 : 384, (unsigned[]){0, FASTP_MULX, FASTP_MULX | FASTP_TUNED}[i])) return 1;
    if (fastp_extend(&curves[wide][0], &extra[wide])) return 1;
    for (int i = 0; i < 64; i++) draw(wide, keys[wide][i], points[wide][(i + 1) % 64]);
    if (!check) add(0, wide, 1, "program"), add(0, wide, 2, "routine");
  }
  for (int a = 2; a + 1 < argc; a += 2) {
    char line[999], name[40], symbol[60];
    void *forms = load(argv[a]);
    FILE *list = fopen(argv[a + 1], "r");
    if (!forms || !list) return fprintf(stderr, "cannot load %s\n", argv[a]), 1;
    while (fgets(line, sizeof line, list) && sscanf(line, "%39s", name) == 1)
      for (int wide = 0; wide < 2; wide++) {
        snprintf(symbol, sizeof symbol, "p%d_mul_%s", wide ? 521 : 384, name);
        form *f = (form *)dlsym(forms, symbol);
        if (f && check) {
          int n = wrong(f, wide);
          printf("%s %d wrong\n", name, n), bad += n;
        } else if (f) add(f, wide, 0, name);
      }
  }
  if (!check) turns();
  return bad != 0;
}
