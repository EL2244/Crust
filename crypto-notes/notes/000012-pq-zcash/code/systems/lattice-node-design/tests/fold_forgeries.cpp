// A deviating prover for 43 of the 45 checks that all rules share (Appendix G, Section 3). Dec should accept its
// proof once that check is deleted from the circuit, and refuse it when all checks are present. Each forgery
// runs in up to three places, putting the false proof at the top or as child 0, as child 1, and as the proof in
// mode A under a release. Build with -DREAL -DHOOKS.
#include "forger.h"

enum Place { FIRST, SECOND, UNDER_B, N_PLACES };
static int place;

static Obj *A, *Z0, *Y, *Q, *R;  // an honest stamp, an empty one with no anchor, two inner proofs and the result
static F e, dl, az[256];         // e is a value that no step inserts
static const int ANC = HO + ST_ANC, gV = 64 * (jS + 4), gLambda = 64 * K, gB = gLambda + SM;

static void add_root(Obj& x) {
  x.deg = pdeg(x.set) + 1;
  for (int i = x.deg; i >= 0; i--) x.set[i] = (i ? x.set[i - 1] : F0) - e * x.set[i];
}
static void commit_set(const F* s, F* u) {
  cells(gout, s, 8192);
  Col c[2] = {gout, gout + NC};
  commit(c, 2, u);
}
// The proof that a parent will verify: in mode A under a release, and in mode P elsewhere.
static void low(const Request& r, Obj& x) { forge(r, x, place == UNDER_B); }
// A parent of x, which it takes in position pos.
static void over(Obj* x, Obj& o, int pos) {
  HOOKED = pos;
  forge(!pos ? id(x) : x->hd()[0] == fu(T_STAMP) ? merge(Z0, x) : Request(R_PAIR, Z0, x), o);
  HOOKED = 0;
}
static void up(Obj* x = Y) {
  if (place == UNDER_B) forge(id(x), *R, 2);
  else over(x, *R, place);
}
// Y is the false proof itself. In the first place it goes to the decider as it is.
static void present_y() {
  if (place == FIRST) memcpy(R, Y, sizeof *Y);
  else up();
}
static void top(const Request& r) { low(r, *Y), present_y(); }
// Runs the verifier on a proof made by low.
static void look(Obj& x) {
  x.hu = 0;
  if (place != UNDER_B) return (void)decide(x);
  const Obj* c[2] = {&x, DUM};
  F f[2] = {F1, F0};
  u64 nu[2] = {};
  MM.reset();
  circuit(c, f, App{}, VK, nu, 0, 0, 1);
  memset(B.tD, 0, 16 * NX);
}
// The change of one word that closes FIN2 of a proof made by low, or FIN1 of the result. Both are affine in
// the word.
static F closes(Obj& x, F& w, bool fin1 = 0) {
  auto gap = [&] {
    if (fin1) x.hu = 0, decide(x);
    else look(x);
    return fin1 ? LAST_GX : LAST_GAP;
  };
  F a = gap();
  w += F1;
  F b = gap();
  w -= F1;
  return a * inv(a - b);
}
// Identity with e added to the set. Word g of G_3 takes up the error.
static void lie(int g, bool values = 1) {
  dl = F0;
  for (int t = 0; t <= (g >= 0); t++) {
    if (t) dl = closes(*Y, Y->G3[g]);
    HOOK = [=](At w, void* a, void*) {
      F* x = (F*)a;
      if (w == AT_SET) add_root(*(Obj*)a);
      if (w == AT_SETVAL && values) x[23] = x[21], x[27] = x[25];
      if (w == AT_G3 && t) x[g] += dl;
    };
    low(id(A), *Y);
  }
}
// True columns under the commitment of the set with e.
static void swapped(bool zero_c = 0) {
  static F u[512];
  memcpy(Q, A, sizeof *A);
  add_root(*Q);
  commit_set(Q->set, u);
  HOOK = [=](At w, void* a, void* b) {
    if (w == AT_STAGE) memcpy((F*)b + 256 * (jS + 4), u, 32 * 512);
    if (w == AT_C && zero_c) memset(a, 0, NCE * 96);
  };
  low(id(A), *Y);
  add_root(*Y);
  u64 nu;
  digits(Y->z, col[0], col[1], nu);
  commit((Col*)col, 2, u);
  for (int i = 0; i < 256; i++) az[i] = u[i] + fu(256) * u[256 + i];
}
static const F SEVEN = fu(7);
static Request seed_a() { return leaf(fu(5), &SEVEN); }
// The anchor in the header changes after the challenges, in a way that keeps IO(eta). Q is the proof before
// the change. In mode A the two lanes of G_1b are masked and hashed again.
static void late_change() {
  low(seed_a(), *Y);
  look(*Y);
  memcpy(Q, Y, sizeof *Y);
  Y->G1[ANC] += F1;
  Y->G1[ANC + 1] -= inv(XE(X_S + M_ETA));
  if (place != UNDER_B) return;
  int16_t* g[2] = {Y->gm + 2 * NC, Y->gm + 3 * NC};
  for (int s = 0; s < 2; s++) masked(Y->G1 + 4096 + s, 2, g[s]);
  commit16(g, 2, Y->UX + 512);
  pre2(Y->UX + 512, Y->Tx);
}
// The same readings in cells that make the response too long, or in mode A a long column 0.
static void too_long() {
  if (place == UNDER_B) {
    HOOK = [](At w, void* a, void*) {
      if (w == AT_COLUMN0)
        for (int i = 0; i < NC; i++) ((int16_t*)a)[i] = RG.h() & 1 ? 7000 : -7000;
    };
    return low(seed_a(), *Y);
  }
  for (int i = 0; i < 800; i++) {
    PT.push_back({jW + 5, 2 * i, 0, fu(8192)});
    PT.push_back({jW + 5, 2 * i, 1, -fu(32)});
  }
  HOOK = [](At w, void*, void* b) {
    if (w == AT_SHORT) *(u64*)b = 0;
  };
  forge(seed_a(), *Y);
}
// A column with halves in one row that nothing reads, so that the response has halves too.
const int HR = 2000;
static int par, cj;
static void halves(int j, int p) {
  for (int u = 0; u < 64; u++) PT.push_back({j, HR, u, inv(fu(2))});
  cj = j, par = p;
  wanted = [](const int8_t* c) {
    int s = 0;
    for (int u = 0; u < 64; u++) s += c[64 * cj + u];
    return (s & 1) == par && capped(c);
  };
}
static void half(int z, Obj& x, int pos = 0) {
  static int8_t c[64];
  F rd = F0, *E = B.E + HR * SE + 18;
  for (int u = 0; u < 32; u++) rd = rd * fu(256) + F1;
  rd *= inv(fu(2)) * raw(1);
  halves(jW + 3, 1);
  HOOK = [=](At w, void* a, void*) {
    if (w == AT_G1) E[0] += rd, E[1] += rd;
    if (w == AT_C) memcpy(c, (int8_t*)a + 64 * cj, 64);
    if (w == AT_SHORT) *(bool*)a = 1;
  };
  forge(seed_a(), *Y);
  E[0] = E[1] = F0;
  i64 n = 16;
  for (int u = 0; u < 64; u++) {
    int s = -1;
    for (int t = 0; t < 64; t++) s += t <= u ? c[t] : -c[t];
    n += Y->z[64 * HR + u] += s / 2;
  }
  halves(2 * pos, 0);
  HOOK = [=](At w, void* a, void*) {
    if (w == AT_NORM) ((u64*)a)[pos] += n;
    if (z == 1 && w == AT_Y) memset(a, 0, 8 * NR);
    if (z == 1 && w == AT_ZETA) memset(a, 0, 32 * 64);
    if (z == 2 && w == AT_ZWORDS) memset(a, 0, 32 * NZ);
  };
  over(Y, x, pos);
}
// A child with a 1 in a row of stage column c that should hold 0.
static void unfixed(int c) {
  int i = c > 1 ? O0 + 320 : c ? PS : RZ;
  HOOK = [=](At w, void* a, void*) {
    if (w == (c > 1 ? AT_G3 : AT_G1)) ((F*)a)[i] = F1;
  };
  low(seed_a(), *Y);
  HOOK = [=](At w, void*, void*) {
    if (w == AT_WIRES) B.E[(i & 4095) / 2 * SE + 6 * (place == SECOND) + 2 * c + (i & 1)] = F1;
  };
  up();
}
static void clear_outputs() {
  for (int k = 0; k < NK; k++) XE(kx(k)) = F0;
  for (int i = 0; i < 16; i++) XE(1024 + X_S + 32 + i) = F0;
}

#include "fold_forgeries_plays.h"

// The final proof takes only a release, so a proof in mode P is released first.
static const char* sealed() {
  if (R->G1[MO + M_MB] == F1) return final_proof(*R);
  release(R, *Q);
  return final_proof(*Q);
}

// The checks that only the last verifier makes. Each proof satisfies Ver, and fails one of them.
static bool outside() {
  struct {
    const char* check;
    std::function<void()> make;
  } cases[] = {{"norm", [] { too_long(); }},
               {"Az", [] { swapped(); }},
               {"set", [] { low(seed_a(), *Y), add_root(*Y); }},
               {"eval", [] { lie(gV); }},
               {"key claim", [] { lie(gB); }},
               {"wiring claim", [] { lie(gLambda); }},
               {"set not monic", [] {
                  Request r(S_UNMERGE, A);  // A = 2 times half of A
                  r.free2 = Poly(8192, F0), r.free2[0] = fu(2), wv<WGen>(r.p).x = F1;
                  for (int i = 0; i < 8192; i++) r.set[i] = A->set[i] * inv(fu(2));
                  low(r, *Y);
                }}};
  bool good = 1;
  puts("checks outside the circuit");
  for (auto& c : cases) {
    forge(seed_a(), *A);
    c.make(), present_y();
    const char *v = Decide(*R), *f = sealed();
    printf("%-14s decider: %s; final proof: %s\n", c.check, verdict(v), verdict(f));
    good &= v && !strcmp(v, c.check) && f;
  }
  // A release that moves its child's anchor, and covers the error with one false word, or lists a false commitment.
  puts("the same checks on a release, and in its final proof");
  struct {
    const char* check;
    int word;
  } covers[] = {{"eval", gV}, {"key claim", gB}, {"wiring claim", gLambda}, {"Az", -1}};
  for (auto& c : covers) {
    for (STREAM = 0;; STREAM += 4) {
      STOPPED = 0, dl = F0;
      forge(id(A), *Y, 1);
      for (int t = 0; t <= (c.word >= 0); t++) {
        if (t) dl = closes(*R, R->G3[c.word]);
        HOOK = [=](At w, void* a, void*) {
          if (w == AT_WIRES && c.word >= 0) XE(1024 + X_S + 32 + ST_ANC) += F1;
          if (w == AT_G3 && t) ((F*)a)[c.word] += dl;
          if (w == AT_G1 && c.word < 0) ((F*)a)[256 * jW] += F1;
        };
        forge(id(Y), *R, 2);
      }
      if (!STOPPED) break;
    }
    const char *v = Decide(*R), *f = sealed();
    printf("%-14s decider: %s; final proof: %s\n", c.check, verdict(v), verdict(f));
    good &= v && !strcmp(v, c.check) && f;
  }
  return good;
}

int main(int argc, char** argv) {
  if (argc > 1 && std::none_of(std::begin(PLAYS), std::end(PLAYS), [&](auto& p) { return !strcmp(argv[1], p.name); }))
    return fputs("usage: fold_forgeries [name of a check]\n", stderr), 2;
  A = nO(), Z0 = nO(), Y = nO(), Q = nO(), R = nO();
  init();
  CLK = 9;  // so that the parser does not stop a rank before the circuit does
  e = hashF("never inserted", 0);
  const char* title[] = {"the false proof at the top, or as child 0", "as child 1", "in mode A, under a release"};
  forge(leaf(F0), *Z0);
  bool good = outside();
  puts("checks inside the circuit: the verdicts of Dec and of a final proof, with the check deleted and present");
  for (place = 0; place < N_PLACES; place++) {
    // Runs a play from fresh tables, and again on another stream if a prover asked for a new run.
    auto run = [](const std::function<void()>& play, u64 deleted) -> const char* {
      rebuild(deleted);
      forge(leaf(F0), *Z0);
      for (STREAM = 0;; STREAM += 4) {
        STOPPED = 0;
        forge(seed_a(), *A);
        play();
        if (!STOPPED) break;
      }
      return Decide(*R);
    };
    const char* v = run([] { low(id(A), *Y), up(); }, 0);
    const char* f = sealed();
    printf("%s\nno deviation: %s; final proof: %s\n", title[place], verdict(v), verdict(f));
    good &= !v && !f;
    int n = 0, as_expected = 0, sealed_twice = 0;
    for (auto& p : PLAYS) {
      if (!(p.places >> place & 1) || (argc > 1 && strcmp(argv[1], p.name))) continue;
      const char *dec[2], *fin[2];
      for (int kept = 0; kept < 2; kept++) {
        dec[kept] = run(p.play, (u64)!kept << p.check | (u64)p.open_fin2 << C_FIN2);
        if (p.open_fin2 && !dec[kept] && LAST_GAP != F0) dec[kept] = "FIN2";
        fin[kept] = p.open_fin2 ? "not run" : sealed();
      }
      printf("%-7s %-46s deleted: %s, %s; present: %s, %s\n", p.name, p.harm, verdict(dec[0]), verdict(fin[0]),
             verdict(dec[1]), verdict(fin[1]));
      n++, as_expected += !dec[0] && dec[1], sealed_twice += !fin[0] && fin[1];
      good &= !dec[0] && dec[1] && (p.open_fin2 || (!fin[0] && fin[1]));
    }
    printf("%d forgeries: %d accepted by Dec only when the check is deleted, %d of them likewise in a final proof\n", n,
           as_expected, sealed_twice);
  }
  u64 attacked = 0;
  for (auto& p : PLAYS) attacked |= 1ULL << p.check;
  printf("checks with a forgery: %d of %d; none for the flags (FLAG) and the row mask (RM)\n",
         __builtin_popcountll(attacked), C_N);
  good &= (attacked | 1ULL << C_FLAG | 1ULL << C_RM) + 1 == 1ULL << C_N && !(attacked >> C_FLAG & 1) &&
          !(attacked >> C_RM & 1);
  fflush(stdout);
  _exit(!good);
}
