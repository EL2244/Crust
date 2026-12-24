// A record of the release: the shapes of the three tables of a window, and the pools of gadgets
struct Table { int lgR, words, d, a, slices; }; // lg of the rows, 16-byte words in a row, path, lg of the rows in a run, slices
struct Shape {
  char name[16];
  Table t[3];     // Bodies, Words, Tags
  int g[2], n[2][KINDS], surplus, parts; // lg of the runs in a proof of B or O, their gadgets, the limit on the surplus, proofs of B
};
enum { BODIES, WORDS, TAGS };
static Shape SH;
static int lgc(long n) { int k = 0; while (1L << k < n) k++; return k; }
static int slicew(const Table &t) { return t.words / t.slices; }
static int point(const Table &t) { return lgc(slicew(t)) + t.lgR; } // coordinates of a slice's point
static long runs(int j) { return (j ? 1L : SH.parts) << SH.g[j]; }
static void shape_load(const char *file, const char *name) {
  FILE *f = fopen(file, "r");
  char s[999];
  while (f && fgets(s, 999, f)) {
    char *p = strtok(s, " \n");
    if (!p || strcmp(p, name)) continue;
    snprintf(SH.name, sizeof SH.name, "%.15s", p);
    auto nx = [] { char *x = strtok(0, " |\n"); if (!x) puts("short shape"), exit(2); return atoi(x); };
    for (auto &t : SH.t) t.lgR = nx(), t.words = nx(), t.d = nx(), t.a = nx(), t.slices = nx();
    SH.surplus = nx(), SH.parts = nx();
    R(j, 2) { SH.g[j] = nx(); R(k, KINDS) SH.n[j][k] = nx(); }
    LGB = SH.t[WORDS].lgR + 1, UNITS = SH.t[BODIES].words / 2, DEPTH = SH.t[BODIES].d;
    return (void)fclose(f);
  }
  puts("no such shape"), exit(2);
}
