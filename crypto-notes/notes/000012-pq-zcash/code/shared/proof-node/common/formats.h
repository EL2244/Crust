// formats. file: rank g gx shape mask tab pgfile; optionally "word n"; then "tab id pgfile" lines for lower programs
typedef struct {
  int rank, g, gx, nl, mask, a[2], y[2], tab[2], ln[2], z[2], neu, nU, nh, h[80];
  u32 gb[8], fd[8] __attribute__((aligned(16)));
  Pg *P[2], *low[TMAX];
  char sh[128];
  long ns, xw, pl, cs;
} Fm; // ns counts the statement's words. The fields y and z are always 0, and only pad the hashed header.
// reg.txt: "net n", "branch n", "leaf|lane|check hex", "fmt file". Counts the lines of a name (equal to x if given); o gets the last value
static inline int reg(const char *nm, const void *x, void *o) {
  FILE *g = fopen("reg.txt", "r");
  char a[16], s[80];
  int n = 0;
  if (!g) {
    puts("no reg.txt");
    exit(4);
  }
  while (fscanf(g, "%15s %79s", a, s) == 2)
    if (!strcmp(a, nm)) {
      u8 d[32] = {0};
      if (strlen(s) == 64)
        for (int i = 0; i < 32; i++) sscanf(s + 2 * i, "%2hhx", d + i);
      else
        *(u64 *)d = strtoull(s, 0, 10);
      if (!x || !memcmp(x, d, 32)) {
        n++;
        if (o) memcpy(o, d, 32);
      }
    }
  fclose(g);
  return n;
}
static inline u64 reg1(const char *nm) {
  u64 d[4];
  if (reg(nm, 0, d) != 1) {
    printf("reg.txt: one %s line wanted\n", nm);
    exit(4);
  }
  return *d;
}
void ty_recount(void), ty_of(Ch *, const Fm *), ty_set(Ty *), ty_walk(const Pg *, Pg **);
void tabdg(const Pg *P, Pg **low, u32 *o);
void fm_load(Fm *f, const char *fn), fm_set(Fm *f, int pr), g_dig(const F *w, long n, u32 rank, u8 *o);
F *gk_om(const Pg *, const F *);
