// prove format.kf records out [repetitions] : proves a batch from a queue of records
// prove format.kf records                   : admission only; a pass over eight records takes as long with one
// SEED=n, a number, fixes the salt. With -DHOOKS, the tests of run.sh: NOADM (admission off), FLIP=step (byte flips at
// admission), FAULT=lane,copy,bit,late (a false lane), LAYER=layer,step (a false message in step 4),
// CLOSE=1|2|3 (false closing claims), STOP=n (the first n tries stop), LAZY (no grinding).
#include <sys/random.h>
#include "stages.h"
extern "C" int sb_chl, sb_chs, tr_lazy;

static Batch batch;

static long read_records(const char *name) {
  FILE *f = fopen(name, "rb");
  if (!f) printf("no %s\n", name), exit(1);
  fseek(f, 0, SEEK_END);
  long n = ftell(f) / batch.G.rec;
  if (!n || ftell(f) % batch.G.rec) printf("%s is not a whole number of records\n", name), exit(1);
  rewind(f);
  batch.records = (u8 *)big(batch.G.rec * (n + 8) + 64);
  if (fread(batch.records, batch.G.rec, n, f) != (size_t)n) exit(1);
  fclose(f);
  return n;
}

static double median(vector<double> t) {
  std::sort(t.begin(), t.end());
  return t[t.size() / 2];
}

static int admission_only(long n) {
  long passed = 0, at[8];
  vector<double> eight, one;
  for (long i = 0; i < n; i += 8) {
    for (int j = 0; j < 8; j++) at[j] = batch.G.rec * std::min(i + j, n - 1);
    u64 t = nanos();
    int bad = batch.run(0, at);
    eight.push_back((nanos() - t) / 8e6);
    for (int j = 0; j < 8 && i + j < n; j++) passed += ~bad >> j & 1;
  }
  printf("admitted %ld of %ld\n", passed, n);
  fprintf(stderr, "ms a record: %.3f in groups of eight, %.3f alone\n", median(eight), 8 * median(eight));
  return passed != n;
}

#ifdef HOOKS
// Seven records with one flipped bit each, beside an honest one
static int flips(long n, long step) {
  long rec = batch.G.rec, admitted = 0, honest = 0, passes = 0, at[8];
  for (long q = 0; q < rec; q += 7 * step, passes++) {
    for (int i = 0; i < 8; i++) {
      u8 *r = batch.records + rec * (n + i);
      memcpy(r, batch.records + rec * (i % n), rec);
      if (i < 7) r[(q + step * i) % rec] ^= 1 << rand() % 8;
      at[i] = r - batch.records;
    }
    int bad = batch.run(0, at);
    admitted += __builtin_popcount(~bad & 127);
    honest += !(bad >> 7);
  }
  printf("flips admitted %ld of %ld, honest neighbour %ld of %ld\n", admitted, 7 * passes, honest, passes);
  return 0;
}
#endif

static void draw_salt(vector<u64> &salt, u64 attempt) {
  const char *s = getenv("SEED");
  char *end = 0;
  u64 fixed = s ? strtoull(s, &end, 0) : 0;
  if (s && *s && !*end) {
    u64 seed[2] = {fixed, attempt};
    b3(salt.data(), 8 * salt.size(), seed, 16);
  } else if (getrandom(salt.data(), 32, 0) == 32) {
    u64 seed[4];
    memcpy(seed, salt.data(), 32);
    b3(salt.data(), 8 * salt.size(), seed, 32);
  } else
    exit(1);
}

int main(int c, char **v) {
  if (c < 3) return puts("prove format.kf records [out [repetitions]]"), 1;
  batch.open(v[1], c > 3);
  long n = read_records(v[2]);
  int stops = 0;
#ifdef HOOKS
  if (getenv("FLIP")) return flips(n, atol(getenv("FLIP")));
  if (getenv("NOADM")) batch.admission = false;
  if (getenv("CLOSE")) kb_ch = atoi(getenv("CLOSE"));
  if (getenv("LAYER")) sscanf(getenv("LAYER"), "%d,%d", &sb_chl, &sb_chs);
  tr_lazy = !!getenv("LAZY");
  if (getenv("STOP")) stops = atoi(getenv("STOP"));
  if (Fault &f = batch.fault; getenv("FAULT")) sscanf(getenv("FAULT"), "%ld,%d,%d,%d", &f.lane, &f.copy, &f.bit, &f.late);
#endif
  if (c < 4) return admission_only(n);
  int repetitions = c > 4 ? atoi(v[4]) : 1, tries = 0;
  long live = 0;
  vector<double> seconds, phase[PHASES];
  vector<u64> salt(batch.copies);
  auto usual = batch.first_draw;
  batch.first_draw = [&](Batch &b, Tr &t, FirstDraw &d) {
    if (stops && stops--) batch_stop();
    usual(b, t, d);
  };
  for (int k = 0; k < repetitions; k++) {
    memset(batch.nanoseconds, 0, sizeof batch.nanoseconds);
    u64 t = nanos();
    for (tries = 1;; tries++) {
      if (!(live = batch.admit(n))) return puts("no record admitted"), 1;
      draw_salt(salt, tries);
      if (batch.prove(salt.data())) break;
      if (tries == 4) return puts("four tries stopped"), 1;
    }
    seconds.push_back((nanos() - t) / 1e9);
    for (int i = 0; i < PHASES; i++) phase[i].push_back(batch.nanoseconds[i] / 1e3 / batch.copies);
  }
  FILE *f = fopen(v[3], "wb");
  fwrite(batch.file, 1, batch.size, f);
  fclose(f);
  printf("slots %d, admitted %ld, refused %ld, read %ld, tries %d, items %zu B, proof %zu B\n", batch.copies, live,
         batch.refused, batch.taken, tries, batch.item_bytes(), batch.size - batch.item_bytes());
  fprintf(stderr, "median %.2f s, %.2f ms a slot, %.2f us a call; us a slot:", median(seconds),
          median(seconds) * 1e3 / batch.copies, median(seconds) * 1e6 / batch.copies / batch.G.ncall);
  for (int i = 0; i < PHASES; i++) fprintf(stderr, " %s %.0f", PHASE_NAME[i], median(phase[i]));
  char line[99];
  for (f = fopen("/proc/self/status", "r"); fgets(line, 99, f);)
    if (!strncmp(line, "VmHWM", 5)) fprintf(stderr, "; peak memory %.2f GB\n", atol(line + 6) * 1024e-9);
}
