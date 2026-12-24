// tool.h: the command line of history.cpp (-DTOOL). ID is the chain id, 64 hex digits in byte order.
//   history ID toy OUT r0 r1 ..   a toy chain, with runs of r0, r1, .. reads
//   history ID pay DIR k OUT      payment k of the witness files in DIR
//   history ID inputs DIR LIST n OUT   for payments 0..n-1, the values of the variables in the file LIST, for the filler of V
//   history ID faults DIR LIST PROGRAM k   changes payment k's history proof, statement and variables, one word at a time, and compares
//                                 the verdicts of the verifier and of V's witness program; then the same for the child's cheating commitments
// toy and pay write OUT.statement, OUT.proof and OUT.values.
#include "../witness.h"
static vector<u64> slurp(std::string name, size_t from, size_t n) {
  vector<u64> v(n);
  FILE *f = fopen(name.c_str(), "rb");
  if (!f || fseek(f, 8 * from, SEEK_SET) || fread(v.data(), 8, n, f) != n) perror(name.c_str()), exit(1);
  fclose(f);
  return v;
}
static void spill(std::string name, const u64 *v, size_t n) {
  FILE *f = fopen(name.c_str(), "wb");
  fwrite(v, 8, n, f);
  fclose(f);
}
// The statement inside V's variables: hist is word 14, port j is word 272 + j, number 13 + j and bit 250 + j.
static void statement_of(const u64 *v, u64 *st) {
  memcpy(st, v + 6 * 14, 32);
  for (int j = 0; j < MR; j++) {
    memcpy(st + 6 + 6 * j, v + 6 * (272 + j), 32);
    st[10 + 6 * j] = v[6 * (13 + j) + 4];
    st[11 + 6 * j] = v[6 * (250 + j) + 5];
  }
}
static size_t prove_payment(std::string dir, size_t k, u64 *st, u64 *proof, size_t &reads) {
  auto span = slurp(dir + "/reads.index", 2 * k, 2), rows = slurp(dir + "/reads.rows", HISTORY_READ * span[0], HISTORY_READ * span[1]);
  memset(st, 0, 8 * NST);
  statement_of(slurp(dir + "/v.vars", 6 * 290 * k, 6 * 290).data(), st);
  reads = span[1];
  return API(prove)(st, rows.data(), reads, proof);
}
static vector<u64> read_list(const char *name) {
  vector<u64> list;
  FILE *f = fopen(name, "r");
  for (u64 v; f && fscanf(f, "%lu", &v) == 1;) list.push_back(v);
  return list;
}
static int plant_faults(std::string dir, const char *list, const char *program, size_t k) {
  wc_program *V = wc_load(program);
  vector<u64> wanted = read_list(list), proof(HISTORY_PROOF), value(API(variables)()), child(wanted.size()), scratch(V->values), table(V->blocks * V->words);
  vector<u64> own = slurp(dir + "/v.vars", 6 * 290 * k, 6 * 290);
  u64 st[NST];
  size_t reads, words = prove_payment(dir, k, st, proof.data(), reads);
  std::map<std::string, long> first; // the first false check of V
  auto circuit = [&] {
    const u64 *in[2] = {own.data(), child.data()};
    const char *name = "none";
    long bad = wc_fill(V, in, scratch.data(), table.data(), &name);
    first[name]++;
    return bad == 0;
  };
  auto both = [&](long &accepted, long &differ) {
    bool a = !API(values)(st, proof.data(), words, value.data());
    for (size_t j = 0; j < wanted.size(); j++) child[j] = value[wanted[j]];
    bool b = circuit();
    accepted += b;
    differ += a != b;
  };
  auto report = [&](const char *what, size_t n, long accepted, long differ) {
    printf("%s: %zu, accepted by V %ld, verdicts that differ %ld; first false check:", what, n, accepted, differ);
    for (auto &x : first) printf(" %s %ld", x.first.c_str(), x.second);
    puts("");
    first.clear();
  };
  long accepted = 0, differ = 0, wrong = 0;
  both(accepted, differ);
  report("honest", 1, accepted, differ);
  wrong += accepted != 1 || differ;
  for (auto part : {std::make_pair(proof.data(), words), std::make_pair(st, (size_t)NST)}) {
    accepted = differ = 0;
    for (size_t i = 0; i < part.second; i++) {
      u64 bit = 1ull << rn() % 64;
      part.first[i] ^= bit;
      both(accepted, differ);
      part.first[i] ^= bit;
    }
    report(part.first == st ? "words of the statement" : "words of the proof", part.second, accepted, differ);
    wrong += accepted || differ;
  }
  both(accepted, differ);
  first.clear();
  vector<u64> loose;
  for (size_t j = 0; j < wanted.size(); j++) {
    u64 bit = child[j] < 2 ? 1 : 1ull << rn() % 64;
    child[j] ^= bit;
    if (circuit()) loose.push_back(wanted[j]);
    child[j] ^= bit;
  }
  report("variables", wanted.size(), loose.size(), 0);
  printf("free variables, as 256 b + j:");
  for (size_t i = 0; i < loose.size(); i++)
    if (!i || loose[i - 1] + 1 != loose[i]) printf(" %lu.%lu", loose[i] / 256, loose[i] % 256);
    else if (i + 1 == loose.size() || loose[i] + 1 != loose[i + 1]) printf("-%lu", loose[i] % 256);
  puts("");
  printf("cheating commitments, with the first false check of V:");
  for (pcs_cheat = 1; pcs_cheat < (shape->wf ? 13 : 11); pcs_cheat++) {
    if (pcs_cheat == 7) continue; // it changes a control word, which V computes and does not take as a variable
    first.clear();
    words = prove_payment(dir, k, st, proof.data(), reads);
    both(accepted = 0, differ = 0);
    printf(" %d %s", pcs_cheat, first.begin()->first.c_str());
    wrong += accepted || differ;
  }
  puts("");
  return wrong != 0;
}
static int write_inputs(std::string dir, const char *list, size_t n, std::string out) {
  vector<u64> wanted = read_list(list), proof(HISTORY_PROOF), value(API(variables)()), all;
  size_t refused = 0, reads, sum = 0;
  for (size_t k = 0; k < n; k++) {
    u64 st[NST];
    size_t words = prove_payment(dir, k, st, proof.data(), reads);
    refused += API(values)(st, proof.data(), words, value.data()) != 0;
    sum += reads;
    for (u64 v : wanted) all.push_back(value.at(v));
  }
  spill(out, all.data(), all.size());
  printf("%zu history proofs, %zu reads, %zu refused, %zu values each\n", n, sum, refused, wanted.size());
  return refused != 0;
}
int main(int c, char **a) {
  if (c < 4 || strlen(a[1]) != 64) return puts("usage: see tool.h"), 1;
  u64 id[4], st[NST] = {};
  for (int i = 0; i < 32; i++) sscanf(a[1] + 2 * i, "%2hhx", (u8 *)id + i);
  API(open)(id);
  std::string mode = a[2], out = a[c - 1];
  if (mode == "faults") return plant_faults(a[3], a[4], a[5], atoi(a[6]));
  if (mode == "inputs") return write_inputs(a[3], a[4], atoi(a[5]), out);
  vector<u64> proof(HISTORY_PROOF), value(API(variables)());
  size_t words, reads = 0;
  double t0 = now();
  if (mode == "toy") {
    World world;
    Ch chain;
    int most = 0;
    for (int j = 4; j < c; j++) most = std::max(most, atoi(a[j]));
    world.make(most + 5, 40);
    memcpy(chain.st.hr, world.hr, 32);
    for (int j = 4; j < c; j++) {
      Wd key = rw4();
      chain.add(j - 4, world.hr, key, world.rows(key, atoi(a[j])));
    }
    out = a[3];
    reads = chain.n;
    t0 = now();
    words = prove(chain.st, chain.r, proof.data());
    memcpy(st, &chain.st, sizeof st);
  } else {
    words = prove_payment(a[3], atoi(a[4]), st, proof.data(), reads);
  }
  double t1 = now();
  int bad = API(values)(st, proof.data(), words, value.data());
  fprintf(stderr, "prove %.1f ms, values %.1f ms\n", t1 - t0, now() - t1);
  printf("reads %zu proof %zu bytes, failed checks %d\n", reads, 8 * words, bad);
  spill(out + ".statement", st, NST);
  spill(out + ".proof", proof.data(), words);
  spill(out + ".values", value.data(), value.size());
  return bad != 0;
}
