// Counts over honest releases of nine kinds: attempts of the masking step, restarts and their causes, bytes drawn
// from the generator, sizes, and the room that honest inputs leave under the caps. release_counts ROUNDS
// Link with -Wl,--wrap=EVP_EncryptUpdate, through which every draw of the generator passes.
#include "driver.h"
#include <unistd.h>

struct Stat {
  double n = 0, sum = 0, squares = 0, least = 1e99, most = 0;
  void add(double x) { n++, sum += x, squares += x * x, least = std::min(least, x), most = std::max(most, x); }
  double mean() const { return sum / n; }
  double sd() const { return sqrt(std::max(squares / n - mean() * mean(), 0.)); }
};

// The generator's calls show how far each run of a release got. A run followed by another has restarted.
static bool counting;
static u64 drawn;
static int run_seen = -1, mode_seen;
static std::map<std::string, int> causes;
static void watch() {
  if (nrs != run_seen && run_seen >= 0 && nrs > run_seen)
    causes[mode_seen == 1 ? "blinding step: a challenge above the cap or out of range"
           : natt == 0    ? "masking step: Y out of range"
           : natt > 64    ? "masking step: 64 attempts dropped"
                          : "masking step: response out of range or not admissible"]++;
  if (MD == 2 && (mode_seen != 2 || nrs != run_seen)) natt = 0;
  run_seen = nrs, mode_seen = MD;
}
extern "C" int __real_EVP_EncryptUpdate(EVP_CIPHER_CTX*, unsigned char*, int*, const unsigned char*, int);
extern "C" int __wrap_EVP_EncryptUpdate(EVP_CIPHER_CTX* c, unsigned char* out, int* n, const unsigned char* in,
                                        int len) {
  if (MD && counting) drawn += len, watch();
  return __real_EVP_EncryptUpdate(c, out, n, in, len);
}

// (t, f, l) of the five columns that Adm tests
static std::map<std::string, Stat> adm[3], bound;
static void measure(const char* kind, const O& o) {
  static int8_t* c = al<int8_t>(5 * NC);
  u64 norm;
  digits(o.z, c, c + NC, norm), cG1(c + 2 * NC, o), cG3(c + 4 * NC, o);
  Col k[5] = {c, c + NC, c + 2 * NC, c + 3 * NC, c + 4 * NC};
  double x[4];
  spec2(k, 5, 0, x, 0);
  adm[0][kind].add(x[0] / 64 / UN), adm[1][kind].add(x[1] / 64 / UN / UN), adm[2][kind].add(x[2] / UN);
}

int main(int, char** argv) try {
  int rounds = atoi(argv[1]), refused = 0, restarts = 0, second = 0;
  init();
  RETRY = 0, FGN = 0;  // no second route through a step in mode P
  Stat attempts, bytes, size;
  auto release = [&](const char* kind, auto f) -> O* {
    drawn = 0, run_seen = -1, mode_seen = 0, counting = 1;
    int before = NP2;
    O* o;
    try {
      o = f();
    } catch (Err& e) {
      printf("%s refused: %s\n", kind, e.e);
      return refused++, nullptr;
    }
    counting = 0;
    restarts += nrs, second += NP2 - before;
    attempts.add(natt), bytes.add(drawn);
    size.add(WIRE[o].size() - 32 * (len(o->set) + len(o->set + 4096)));
    bound[kind].add(AJ[3] * AJ[3] / BZ2);
    if (const char* e = Decide(*o)) printf("%s rejected: %s\n", kind, e), refused++;
    measure("release", *o);
    return o;
  };

  Led L;
  L.subsidy = MAXM / 4;
  std::vector<Acct> A;
  std::vector<Held> held;
  auto mint = [&](Acct& a, int i) {
    for (u64 v : {1000 + lo64(rnd()) % MAXM / 8, 1000 + lo64(rnd()) % 999, 1000ULL}) held.push_back(minto(L, a, v));
    L.filler(lo64(rnd()) % 3000, i);
    blk(L, {});
  };
  A.reserve(4);
  for (int i = 0; i < 4; i++) A.push_back(acct(i, 1 + (i > 1), 1 + i * 2 / 3)), mint(A[i], 2 * i + 1);
  L.to(2 * EL);
  for (int i = 0; i < 4; i++) mint(A[i], 2 * i + 2);

  for (int r = 0; r < rounds; r++) {
    Fr frame;
    int i = r & 3, k = r >> 2;
    Held x = held[3 * i + 12 * (k & 1) + k % 3], y = held[3 * i + 12 * (k >> 1 & 1) + (k + 1) % 3];
    u64 fee = 100 + lo64(rnd()) % 900;
    Plan P = plan(L, {{x, 0}, {y, 0}}, {{&A[(i + 1) & 3], x.v + y.v - fee, 0}}, {&A[i]}, fee, 50, 0);
    P.fill(L.h + GAP - 1, lo64(rnd()) % 50);
    O* old[2] = {};
    for (int j = 0; j < 2; j++)
      if (!P.e0[j]) {
        old[j] = synced(0, L, (j ? y : x).cm(), mkof(P.sp[j], 0), 0, 1 + (r & 1));
        measure("private step: an old note", *old[j]);
      }
    O *spends = acts(0, L, P, old), *approval = okobj(0, A[i], P);
    measure("private step: spends", *spends), measure("private step: approval", *approval);
    O* payment = release("Sig with Join", [&] { return close(0, P, spends, A[i], 1); });
    O* alone = release("Sig with Join, alone", [&] { return close(0, P, 0, A[i], 1, 0, 0); });
    O* roots = release("Flush", [&] { return facts(0, 0, L, P, old, -1, 1, 0, 1); });
    release("Join", [&] { return join(0, P, roots, approval, 1); });
    Es e = {{rnd(), rnd()}};
    O* share = release("Part", [&] { return part(0, P, 0, approval, 1, 8, e, e); });
    release("PartClose", [&] { return pclose(0, P, pmerge(0, share, 0), roots, 1); });
    release("Merge", [&] { return merge(0, roots, alone, 1); });
    measure("public merge of two releases", *merge(0, roots, alone, 0));
    release("Id", [&] { return one1(0, S_ID, payment, 0, 1); });
    release("Drop actions", [&] { return one1(0, S_DROP, spends, 0, 1); });
  }

  printf("%.0f releases accepted, %d refused\n", size.n, refused);
  printf("restarts: %d, so a run finishes at rate %.4f\n", restarts, size.n / (size.n + restarts));
  for (auto& [cause, n] : causes) printf("  %s: %d\n", cause.c_str(), n);
  printf("attempts of the masking step in the last run: mean %.2f, at most %.0f\n", attempts.mean(), attempts.most);
  printf("steps that needed a second padded try: %d\n", second);
  printf("drawn from the generator: mean %.2f MB, least %.2f MB\n", bytes.mean() / 1e6, bytes.least / 1e6);
  printf("loose form without the set: %.0f to %.0f bytes, mean %.0f\n", size.least, size.most, size.mean());
  double least = 1e99;
  puts("Adm: mean, cap and the room between them in standard deviations");
  for (auto& [kind, t] : adm[0]) {
    printf("  %-30s", kind.c_str());
    for (int i = 0; i < 3; i++) {
      Stat& s = adm[i][kind];
      double room = (OI[i] / 1000. - s.mean()) / s.sd();
      least = std::min(least, room);
      printf(" %c %.3f of %.2f (%.0f sd)", "tfl"[i], s.mean(), OI[i] / 1000., room);
    }
    puts("");
  }
  printf("least room under Adm: %.0f standard deviations\n", least);
  puts("joint test: the bound on |z|^2 as a share of bz^2");
  for (auto& [kind, s] : bound) printf("  %-30s mean %.3f, largest %.3f\n", kind.c_str(), s.mean(), s.most);
  int explained = 0;
  for (auto& c : causes) explained += c.second;
  fflush(stdout);
  _exit(refused || explained != restarts);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
