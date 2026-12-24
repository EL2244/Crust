// tape.cpp: the wallet's prover, opened up for comparison with the prover in Lean. Built on the chain's payment library, once as released
// and once with -DTEST, which lets challenges be programmed.
//   tape table PID OUT          the constraint tables
//   tape prove PID DIR          proves the groups in DIR (heads, records, witnesses, ck) as a release does, and writes for group j the witness with
//                               its keys (wit.j), the body (body.j), all salts (salt.j) and the first 8,192 columns (cols.j); and the stub
//   tape check PID DIR J [PTS]  Check of stub and body.J; PTS holds seven points of G, whose answers then stand for the challenges
#include "wires.cpp"
#include <string>
using std::string;
static std::vector<u8> slurp(const string& f) {
  FILE* a = fopen(f.c_str(), "rb"); if (!a) { perror(f.c_str()); exit(2); }
  std::vector<u8> b; u8 t[65536]; for (size_t n; (n = fread(t, 1, sizeof t, a));) b.insert(b.end(), t, t + n);
  fclose(a); return b;
}
static void spill(const string& f, const void* p, size_t n) { FILE* a = fopen(f.c_str(), "wb"); fwrite(p, 1, n, a); fclose(a); }
static int group(const string& dir, int j, Stm* s, Wit* w, const u8* ck, u8* stub) {
  u8 *body = (u8*)big(BSZ + 64), *other = (u8*)big(BSZ + 64);
  keys(s, w, ck);
  if (prove(s, w, ck, stub, body, 0) || check(s, stub, body)) return 1;
  string n = "." + std::to_string(j);
  spill(dir + "/wit" + n, w, sizeof *w); spill(dir + "/body" + n, body, BSZ);
  std::vector<u64> salt(4 * 65536);
  for (int p = 0; p < 65536; p++) for (int i = 0; i < 4; i++) salt[4 * p + i] = SLT[NX * i + p];
  spill(dir + "/salt" + n, salt.data(), 8 * salt.size());
  const size_t width = 128 * NB - 16; std::vector<u8> cols(width * 8200);
  for (int p = 0; p < 8192; p += TQ) {
    int x[TQ]; for (int q = 0; q < TQ; q++) x[q] = std::min(p + q, 8191);
    opens(x, other);
    for (int q = 0; q < TQ && p + q < 8192; q++) memcpy(&cols[width * (p + q)], other + oC + CS * q + 16, width);
  }
  spill(dir + "/cols" + n, cols.data(), width * 8192); return 0;
}
int main(int ac, char** av) {
  u8 pid[32] = {}; for (int i = 0; i < 31; i++) sscanf(av[2] + 2 * i, "%2hhx", pid + i);
  pay_init(pid); string cmd = av[1], dir = av[3];
  if (cmd == "table") { std::vector<u32> o; size_t n = ser(o); spill(dir, o.data(), n); return 0; }
  auto heads = slurp(dir + "/heads"), records = slurp(dir + "/records"); int n = heads.size() / HDS;
  Stm* s = (Stm*)big(sizeof(Stm)); memcpy(s, records.data(), sizeof *s);
  if (cmd == "check") {
    int j = atoi(av[4]); memcpy(s, &heads[HDS * j], HDS);
    auto stub = slurp(dir + "/stub"), body = slurp(dir + "/body." + av[4]); static Xof points[7];
    if (body.size() != BSZ || stub.size() != 7 * WD) return puts("refuse: length"), 1;
#ifdef TEST
    if (ac > 5) memcpy(points, slurp(av[5]).data(), sizeof points), CX = points;
#endif
    u8* b = (u8*)big(BSZ + 64); memcpy(b, body.data(), BSZ); stub.resize(448);
    int e = check(s, stub.data(), b); printf(e ? "refuse %x\n" : "accept\n", e); return !!e;
  }
  auto wit = slurp(dir + "/witnesses"), ck = slurp(dir + "/ck"); Wit* w = (Wit*)big(n * sizeof(Wit)); memcpy(w, wit.data(), n * sizeof(Wit));
  u64 k[36]; memcpy(k, ck.data(), 32);      // the key of the sheaf, as pay_sheaf derives it
  for (int j = 0; j < n; j++) g32("cw", (u8*)(w + j), sizeof *w, k + 4 + 4 * j);
  g32("ck", (u8*)k, 32 + 32 * n, k);
  u8* shared = (u8*)mmap(0, 4096, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0); int bad = 0;
  if (n > 1) SH_ = (Shf*)shared, SH_->n = n;
  for (int j = 0; j < n; j++) if (!fork()) { u8 t[448]; memcpy(s, &heads[HDS * j], HDS); _exit(group(dir, j, s, w + j, (u8*)k, j ? t : shared + 2048)); }
  for (int x; wait(&x) > 0;) bad |= x;
  spill(dir + "/stub", shared + 2048, 7 * WD); return !!bad;
}
