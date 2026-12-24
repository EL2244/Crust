// False witnesses for the steps of residue evidence (Appendix E). Build with -DREAL.
// The program records honest calls of each step. It then searches single edits (a witness word,
// a column, another child) for one that violates a given check and as few others as possible.
// Each such edit is proved by force and must be rejected. It is then proved again in a new
// process whose circuit lacks the violated checks, and should be accepted.
// The search cannot see a check that a step lacks. So the program also lists the edits that violate
// no check and change the output header, for comparison with the freedoms that Appendix E allows.
#include "driver.h"
#include "again.h"
#include <unistd.h>

const char* STEP_NAME[] = {"Ingest", "Route", "RouteStore", "TJoin", "Seg on a TREE",
                           "Old",    "Bind",  "Pair",       "Seg on a PAIR", "NoteInit"};
const int PER_LINE = 2;  // checks tried for each line of a step's source

struct Call {  // one call of a step, with its own copies of the free columns
  Sw p;
  F column[3][8192];
  O* child[2];
  void copy(const Sw& q, O* a, O* b) {
    p = q;
    const F** slot[3] = {&p.s1, &p.s2, &p.s3};
    for (int i = 0; i < 3; i++)
      if (*slot[i]) memcpy(column[i], *slot[i], sizeof column[i]), *slot[i] = column[i];
    child[0] = a, child[1] = b;
  }
};
static std::vector<Call*> honest;
static std::vector<O*> pool;  // every object that some step took as a child

static O* pooled(O* x) {
  if (!x) return 0;
  for (O* y : pool)
    if (!memcmp(HD(*x), HD(*y), 512) && !memcmp(ST(*x), ST(*y), 32 * 8192)) return y;
  O* y = al<O>(1);
  memcpy(y, x, sizeof(O));
  pool.push_back(y);
  return y;
}

// Keeps the first call of each step for each pattern of children.
static void record(Sw& p, O* a, O* b) {
  a = pooled(a), b = pooled(b);
  if (p.id < S_INGEST || p.id > S_NINIT) return;
  static std::set<int> seen;
  int split = p.id == S_STORE && wv<WRoute>(p).sp == F1;
  if (!seen.insert(8 * p.id + 4 * split + 2 * !!a + !!b).second) return;
  honest.push_back(al<Call>(1));
  honest.back()->copy(p, a, b);
}

static Led* ledger;
static void scenario() {
  ledger = new Led;
  Acct owner = acct(1);
  F cm = minto(*ledger, owner, 700).cm(), mk = rnd();
  for (int n : {3600, 100, 3600, 3600, 3600}) ledger->filler(n, ledger->h), blk(*ledger, {});
  for (u64 e = 1; e < 6; e++) {
    ledger->to(e * EL);
    ledger->filler(300, 100 + e), blk(*ledger, {});
  }
  spy = record;
  O* note = synced(0, *ledger, cm, mk, 0, 1);
  BYBK = 1, synced(0, *ledger, cm, mk, 0, 3), BYBK = 0;
  VF nf;
  for (u64 j = 1; j < 5; j++) nf.push_back(nfat(mk, j));
  Sw bind = bindw();
  go(0, bind, note, recv(0, *segment(*ledger, nf, 1, 5)));
  spy = 0;
}

// Edit number n of a call. Returns a description, or "" if the number is unused.
const int VALUES = 6, WORD_EDITS = NWIT * VALUES, COLUMN_EDITS = 12, CHILD_EDITS = 2 * 64;
const int EDITS = WORD_EDITS + COLUMN_EDITS + CHILD_EDITS + 2;
static std::string edit(Call& c, int n) {
  char text[80];
  if (n < WORD_EDITS) {
    F& w = c.p.w[n / VALUES];
    F v[VALUES] = {w + F1, w - F1, F0, F1 - w, fu(2), hashF("edit", n)};
    if (v[n % VALUES] == w) return "";
    w = v[n % VALUES];
    sprintf(text, "witness word %d", n / VALUES);
    return text;
  }
  n -= WORD_EDITS;
  if (n < COLUMN_EDITS) {
    int i = n / 4, half = n / 2 % 2;
    if (!(i == 0 ? c.p.s1 : i == 1 ? c.p.s2 : c.p.s3)) return "";
    F* s = c.column[i] + 4096 * half;
    if (n % 2) vscale(s, s, fu(3), 4096);
    else s[0] += F1;
    c.p.hn = 0;
    sprintf(text, "column %d%c %s", i + 1, "lh"[half], n % 2 ? "scaled" : "changed");
    return text;
  }
  n -= COLUMN_EDITS;
  if (n < CHILD_EDITS) {
    size_t j = n % 2, k = n / 2;
    if (k > pool.size() || (k ? pool[k - 1] : 0) == c.child[j]) return "";
    if (c.p.id == S_INGEST && !c.p.s1) return "";  // this call has no copy of a child's column
    c.child[j] = k ? pool[k - 1] : 0;
    if (k) sprintf(text, "child %zu is object %zu, of type %llu", j, k, lo64(HD(*pool[k - 1])[0]));
    else sprintf(text, "child %zu absent", j);
    return text;
  }
  n -= CHILD_EDITS;
  if (n == 0 && (c.p.id == S_SEG1 || c.p.id == S_SEG2)) {  // read a value that was recorded
    u64 e = lo64(HD(*c.child[1])[TR_E]);
    SNet* net = snet(*ledger, e);
    F x = schunks(*ledger, e)[0].rt[0];
    auto& w = wv<WSeg>(c.p);
    w.x[0] = x;
    net->fill(c.p, 0, x, w.p[0], PD2, c.column[2]);
    return "reads a recorded value";
  }
  if (n == 1 && c.p.id == S_ROUTE) {  // exchange the two sides of a split
    std::swap_ranges(c.column[2], c.column[2] + 4096, c.column[2] + 4096);
    return "sides exchanged";
  }
  return "";
}

// The checks that a call violates on ideal objects. The output header is left in header.
static F header[16];
static std::vector<int> violated(Call& c) {
  static F set[8192];
  O *a = c.child[0], *b = c.child[1];
  mk::run(c.p, a ? HD(*a) : 0, a ? ST(*a) : 0, b ? HD(*b) : 0, b ? ST(*b) : 0, header, set);
  return mk::FS_;
}

static const char* verdict(Call& c) {
  Fr frame;
  O* o = nO();
  FORCE = 1;
  const char* e = go0(0, c.p, c.child[0], c.child[1], *o, 0);
  FORCE = 0;
  if (!e) e = Decide(*o);
  return e ? e : "ACCEPTED";
}

// Usage: sync_attacks, or sync_attacks CALL EDIT STEP CHECK... with those checks deleted.
int main(int argc, char** argv) try {
  for (int i = 4; i < argc; i++) DX[ND_][0] = atoi(argv[3]), DX[ND_++][1] = atoi(argv[i]);
  init();
  scenario();
  static Call c;
  if (argc > 1) {
    Call& h = *honest[atoi(argv[1])];
    c.copy(h.p, h.child[0], h.child[1]);
    edit(c, atoi(argv[2]));
    puts(verdict(c));
    fflush(stdout);
    _exit(0);
  }

  // For each check of each step, the edit that violates it with the fewest others.
  struct Best { int call, edit; std::vector<int> checks; std::string text; };
  std::map<std::pair<int, int>, Best> best;
  std::map<int, std::vector<int>> lines;  // source line of each check
  std::map<int, std::set<std::string>> passing;
  for (size_t i = 0; i < honest.size(); i++) {
    Call& h = *honest[i];
    violated(h);
    F honest_header[16];
    memcpy(honest_header, header, 512);
    lines[h.p.id].assign(mk::LN2, mk::LN2 + mk::C.nck);
    for (int n = 0; n < EDITS; n++) {
      c.copy(h.p, h.child[0], h.child[1]);
      std::string text = edit(c, n);
      if (text.empty()) continue;
      auto checks = violated(c);
      if (checks.empty()) {
        std::string words;
        for (int k = 0; k < 16; k++)
          if (header[k] != honest_header[k]) words += " " + std::to_string(k);
        size_t number = text.find("object ");  // list other children by type only
        if (number != std::string::npos) text.erase(number, text.find(", ") + 2 - number);
        if (words.size()) passing[h.p.id].insert(text + " (header words" + words + ")");
      }
      if (checks.size() > 7) continue;
      if (n >= EDITS - 2) best[{h.p.id, -1}] = {(int)i, n, checks, text};  // always tried
      for (int k : checks) {
        auto& b = best[{h.p.id, k}];
        if (b.checks.empty() || checks.size() < b.checks.size()) b = {(int)i, n, checks, text};
      }
    }
  }

  int total = 0, rejected = 0, switched = 0, reopened = 0;
  for (auto& [id, line] : lines) {
    std::map<int, int> tried;
    std::set<std::pair<int, int>> done;
    for (int k = -1; k < (int)line.size(); k++) {
      if (!best.count({id, k})) continue;
      Best& b = best[{id, k}];
      if ((k >= 0 && tried[line[k]]++ >= PER_LINE) ||
          !done.insert({b.call, b.edit}).second)
        continue;
      Call& h = *honest[b.call];
      c.copy(h.p, h.child[0], h.child[1]);
      edit(c, b.edit);
      std::string first = verdict(c), list;
      bool link = false;  // the fold's link between a column and a child's set has no switch
      for (int j : b.checks) {
        list += " " + std::to_string(j);
        link |= id <= S_STORE && (line[j] == -6 || line[j] == -7);
      }
      total++, rejected += first == "forced object rejected";
      if (link) {
        printf("%-14s %-36s %s; breaks a link\n", STEP_NAME[id - S_INGEST], b.text.c_str(),
               first.c_str());
        continue;
      }
      char answer[100] = "no output\n";
      FILE* f = again(std::to_string(b.call) + " " + std::to_string(b.edit) + " " + std::to_string(id) + list);
      fgets(answer, sizeof answer, f);
      pclose(f);
      printf("%-14s %-36s %s; without%s: %s", STEP_NAME[id - S_INGEST], b.text.c_str(),
             first.c_str(), list.c_str(), answer);
      fflush(stdout);
      switched++, reopened += !strcmp(answer, "ACCEPTED\n");
    }
    printf("%-14s %zu checks; not violated by any edit:", STEP_NAME[id - S_INGEST], line.size());
    for (int k = 0; k < (int)line.size(); k++)
      if (!best.count({id, k})) printf(" %d", k);
    puts("");
    for (auto& text : passing[id])
      printf("%-14s allowed: %s\n", STEP_NAME[id - S_INGEST], text.c_str());
  }
  printf("%d false witnesses, %d rejected; %d of %d accepted once their checks are deleted\n",
         total, rejected, reopened, switched);
  fflush(stdout);
  _exit(rejected != total);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
