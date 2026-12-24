// prover_main.h: the prover's command line
#include <sys/resource.h>
#include <sys/prctl.h>
#include <fcntl.h>
#include <unistd.h>
// Prover entry. With two arguments it is a resident prover: it opens the circuit files and their expanded layout
// (.tab), then proves witnesses named on stdin. Test builds (HOOKS) instead take five arguments: they build the layout
// from a circuit file and a shape, and write n proofs, honest or cheating, to a file.
int main(int c, char **a) {
  setbuf(stdout, 0);
  f_init();
  consts();
  if (c == 3) {
    // Open the circuit files. WL_ is the length of a proof in wire form. The table file a[1].tab must hash to the
    // 32 bytes at DC.s+128; otherwise the program refuses it.
    WL_ = ck_open(a[1], a[2], 0);
    char s[300];
    snprintf(s, 300, "%s.tab", a[1]);
    int f = open(s, O_RDONLY);
    vector<u8> b(std::max(0L, lseek(f, 0, 2)));
    if (pread(f, &b[0], b.size(), 0) != b.size() || (b3(s, 32, &b[0], b.size()), memcmp(s, DC.s + 128, 32)))
      return puts("other table"), 1;
    close(f);
    // Parse the shape string DC.s, fix the committed order of the carries, and read the expanded layout from the table
    // file. Then derive the sizes, check that the shape is certified, and build the layer DAG.
    shp(DC.s);
    wperm();
    tab(b, 0);
    dims();
    gate();
    dag0();
  } else {
#ifndef HOOKS
    return puts("prover program pin"), 1;
#endif
    // Test build: expand the layout from circuit file a[1] under shape a[2]. dags builds the layer DAG and hashes the
    // expanded circuit into the format digest cid.
    load(a[1], a[2]);
    dags();
  }
  // Set up the prover. L is the length of a proof record. o holds the record and wi_ holds the wire form.
  init();
  long L = reclen();
  u8 *o = (u8 *)calloc(2, L + 4096), *wi_ = o + L + 4096;
  if (c == 3) {
    // Resident mode: core dumps are disabled. Each stdin line 'p|r witness out' proves one witness of NB0*nw0 words.
    // The witness is then erased, the wire form (p) or record (r) is written to the output file, and the time in ms is
    // printed.
    char s[999], p[3][300], y;
    long wl = 8L * NB0 * nw0;
    u64 *W = (u64 *)malloc(wl);
    rlimit z = {};
    if (setrlimit(RLIMIT_CORE, &z) || prctl(PR_SET_DUMPABLE, 0)) return 1;
    printf("ready %ld %ld\n", WL_, L); // resident: p (wire) or r (record) witness out
    while (fgets(s, 999, stdin)) {
      u64 t = nanos();
      int e = sscanf(s, "%c %299s %299s %299s", &y, p[0], p[1], p[2]) != 3 || y != 'p' && y != 'r';
      if (!e) {
        int f = open(p[0], O_RDONLY);
        e = f < 0 || read(f, W, wl) != wl;
        close(f);
      }
      e = e || !release(W, o, wi_);
      explicit_bzero(W, wl);
      if (!e) {
        FILE *f = fopen(p[1], "wb");
        e = !f || fwrite(y == 'p' ? wi_ : o, y == 'p' ? WL_ : L, 1, f) != 1 | fclose(f);
      }
      printf(e ? "err\n" : "0 %.1f\n", (nanos() - t) * 1e-6);
    }
    return 0;
  }
#ifdef HOOKS
  // Test mode: prove n witnesses, cycled from file a[3], into file a[5] after a 48-byte header of n, L-32 and NX.
  // CHEAT=md selects a cheating prover and seeds rand. ch1 and ch2 choose what the cheat alters.
  int n = atoi(a[4]);
  FILE *f = fopen(a[3], "rb");
  fseek(f, 0, 2);
  long wl = (long)NB0 * nw0, nw = ftell(f) / 8 / wl;
  rewind(f);
  u64 *W = (u64 *)malloc(8 * nw * wl);
  fread(W, 8, nw * wl, f);
  fclose(f);
  f = fopen(a[5], "wb");
  u32 h[12] = {(u32)n, (u32)L - 32, NX};
  fwrite(h, 48, 1, f);
  int md = getenv("CHEAT") ? atoi(getenv("CHEAT")) : 0;
  srand(md);
  for (int i = 0; i < n; i++) {
    u64 *wi = W + i % nw * wl, sv;
    long z = -1;
    nof = cheat = md;
    if (md == 1) ch1 = rand() % 14, ch2 = rand() % 6;
    if (md == 2) ch1 = rand() % 7, ch2 = rand() % 64;
    if (md == 3) ch1 = K1 + rand() % (MU - 1), ch2 = rand() % (MW - 4);
    if (md == 4) ch1 = 8 * ((3 * i + 1) % NX) + rand() % 8;
    if (md == 5) {
      // Mode 5: flip one random witness bit, retrying until the honest prover refuses the witness.
      // Then prove it with cheating on.
      do z = rand() % wl, cheat = 0, sv = wi[z], wi[z] ^= 1ull << rand() % 64;
      while (prove(wi, o) && (wi[z] = sv, 1));
      cheat = md;
    }
    if (md > 5) ch1 = rand() % rho;
    // Honest runs go through release, as in resident mode. Cheating runs call prove directly. Refused proofs are
    // skipped.
    if (md ? !prove(wi, o) : !release(wi, o, wi_)) {
      printf("refused %d\n", i);
      continue;
    }
    if (z >= 0) wi[z] = sv;
    if (md == 3) MP[(long)ch1 * MW + ch2] = 0;
    fwrite(o, L, 1, f);
  }
  fclose(f);
#endif
}
