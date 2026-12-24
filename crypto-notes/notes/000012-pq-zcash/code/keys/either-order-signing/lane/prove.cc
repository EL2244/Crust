// prove top|plain format.kf records out [repetitions] : proves a batch with the signature lane
// With -DHOOKS: NOADM (admission off), FORGE=n (power number n is wrong), WORD=n (the lane runs on a changed word n).
#include <sys/random.h>
#include "stages.h"
#include "native.h"
#include "lane_file.h"
using namespace sig;
static Batch batch;
struct Wire_ : Channel {
  Tr &t;
  Wire_(Tr &t) : t(t) {}
  void message(u128 *m, long n) { tr_send(&t, (F *)m, n); }
  void draw(int g, u128 *o, long n) { vector<u128> x(n + 64); tr_xof(&t, g, (F *)&x[0], n), memcpy(o, &x[0], 16 * n); }
};
static double median(vector<double> t) { std::sort(t.begin(), t.end()); return t[t.size() / 2]; }
int main(int c, char **v) {
  if (c < 5 || (c > 5 && atoi(v[5]) < 1)) return puts("prove top|plain format.kf records out [repetitions]"), 1;
  Form form = *v[1] == 't' ? TOP : PLAIN;
  batch.open(v[2], true);
  FILE *f = fopen(v[3], "rb");
  if (!f) return perror(v[3]), 1;
  fseek(f, 0, SEEK_END);
  long n = ftell(f) / batch.G.rec, live = 0, forged = -1;
  rewind(f);
  batch.records = (u8 *)big(batch.G.rec * (n + 8) + 64);
  if (fread(batch.records, batch.G.rec, n, f) != (size_t)n) return 1;
#ifdef HOOKS
  if (getenv("NOADM")) batch.admission = false;
  if (getenv("FORGE")) forged = atol(getenv("FORGE"));
#endif
  LaneFile file(batch.shape.program, batch.G, form);
  Prover P(form, file.A, batch.LN);
  vector<u32> at[2];
  for (int io = 0; io < 2; io++) for (int i = 0; i < LAY[form].stride * ROWS; i++) at[io].push_back(file.lane(io, i));
  double lane_ms = 0;
  long rounds = 0, words = 0;
  vector<int> bits;
  batch.first_draw = [&](Batch &b, Tr &tr, FirstDraw &d) {
    u64 t0 = nanos();
    long G = b.copies / 8;
    for (long g = 0; g < G; g++) for (int i = 0; i < LAY[form].stride * ROWS; i++)
      _mm512_stream_si512((V *)P.W + i * G + g, vx(lane_or_zero(b.in + g % b.groups * b.lanes, b.out + g % b.groups * b.lanes, at[0][i]), lane_or_zero(b.in + g % b.groups * b.lanes, b.out + g % b.groups * b.lanes, at[1][i])));
    _mm_sfence();
#ifdef HOOKS
    if (getenv("WORD")) for (int i = 0; i < LAY[form].stride; i++) if (file_word(form, i) == atoi(getenv("WORD"))) P.W[(long)i << b.LN] ^= 2;
#endif
    Wire_ ch(tr);
    Native nb(ch, true);
    nb.forged = forged;
    Text<Native> t(nb, form, file.A, b.LN);
    P.attach(t), t.run(b.constraint_bits);
    memcpy(d.point, &t.rc[0], 16 * b.LN), memcpy(d.theta, &t.nu[0], 16 * b.constraint_bits), memcpy(d.bit_weight, &t.bit[0], 1024);
    d.claim = uf(t.v0);
    for (int io = 0; io < 2; io++) for (int i = 0; i < LAY[form].stride * ROWS; i++) if (u32 l = at[io][i]; l != NOL) d.lanes.push_back({l, uf(t.word[i])});
    lane_ms = (nanos() - t0) / 1e6, rounds = nb.rounds, words = nb.words, bits = nb.bits_drawn;
  };
  vector<double> all, part;
  vector<u64> salt(batch.copies);
  for (int k = 0; k < (c > 5 ? atoi(v[5]) : 1); k++) {
    u64 t = nanos(), seed[4];
    if (!(live = batch.admit(n))) return puts("no record admitted"), 1;
    for (int tries = 1;; tries++) {
      if (getrandom(seed, 32, 0) != 32) return 1;
      b3(salt.data(), 8 * salt.size(), seed, 32);
      if (batch.prove(salt.data())) break;
      if (tries == 4) return puts("four tries stopped"), 1;
    }
    all.push_back((nanos() - t) / 1e6 / batch.copies), part.push_back(lane_ms / batch.copies);
  }
  f = fopen(v[4], "wb");
  if (!f || fwrite(batch.file, 1, batch.size, f) != batch.size || fclose(f)) return perror(v[4]), 1;
  printf("slots %d, admitted %ld, refused %ld, proof %zu B, lane rounds %ld, lane words %ld\n", batch.copies, live, batch.refused, batch.size - batch.item_bytes(), rounds, words);
  if (getenv("ROUNDS")) { for (int g : bits) printf("%d ", g); puts(""); }
  fprintf(stderr, "median %.2f ms a slot, of which the lane %.2f\n", median(all), median(part));
}
