// test_cheats.h: cheating provers and malformed lists. For each check of the verifier, it counts the cheats that the check refuses first, and those that pass without it.
// Of the messages it takes the first 20, the last 100 and every step-th; of the unground nonces, the first 20, the last 100 and every (10 step)-th. JOBS: processes at once.
#include <sys/wait.h>
static int cheats(const LevelList& e, const List& list, const List& seen, const Bytes& honest, int step) {
  using namespace cheat;
  struct Case { std::string name; std::function<void(List&, List&, Bytes&)> make; };
  std::vector<Case> cases; int total[KINDS]; memcpy(total, count, sizeof total); bool coded = entryFor(e, list)->codedNonces(); std::set<std::string> all = checks;
  auto hook = [&](const char* name, cheat::Kind k, int n, int step) {
    for (int i = 0; i < n; i++) if (i < 20 || i + 100 >= n || i % step == 0)
      cases.push_back({name, [=, &e](List& l, List&, Bytes& p) { kind = k; at = i; memset(count, 0, sizeof count); p = prove(e, l); kind = NONE; if (!done) _exit(0); }});
  };
  hook("a changed message", MESSAGE, total[MESSAGE], step);
  if (coded) hook("a late nonce", LATE, 10, 1); else hook("an unground nonce", UNGROUND, total[UNGROUND], 10 * step);
  hook("columns of another table", TABLE, entryFor(e, list)->levels.size(), 1); hook("h changed within the claim", CLAIM_KEPT, total[CLAIM_KEPT], 1);
  auto bytes = [&](const char* name, std::function<void(Bytes&)> f) { cases.push_back({name, [=](List&, List&, Bytes& p) { f(p); }}); };
  size_t n = honest[0] | honest[1] << 8;
  bytes("a changed sibling", [](Bytes& p) { p.back() ^= 1; });
  bytes("a byte more", [](Bytes& p) { p.push_back(0); });
  bytes("a byte less", [](Bytes& p) { p.pop_back(); });
  bytes("a longer stream of nonces", [=](Bytes& p) { p.insert(p.begin() + 2 + n, 0); p[0] = n + 1; p[1] = (n + 1) >> 8; });
  bytes("a shorter stream of nonces", [=](Bytes& p) { p.erase(p.begin() + 1 + n); p[0] = n - 1; p[1] = (n - 1) >> 8; });
  bytes("no stream of nonces", [=](Bytes& p) { p[0] = p[1] = 0; });
  bytes("the stream's last bit", [=](Bytes& p) { p[1 + n] ^= 128; });
  auto lists = [&](const char* name, bool again, std::function<void(List&)> f) {
    cases.push_back({name, [=, &e](List& l, List& s, Bytes& p) { f(l); f(s); if (again) { if (!entryFor(e, l)) _exit(0); p = prove(e, l); } }}); };
  lists("a type twice", true, [](List& l) { l.parts.push_back(l.parts[0]); });
  lists("nine types", true, [](List& l) {
    l.parts.resize(1); l.parts[0].second.resize(1);
    for (int i = 1; i < 9; i++) { Type* t = new Type(*l.parts[0].first); t->id[0] ^= i; l.parts.push_back({t, l.parts[0].second}); } });
  lists("no type", false, [](List& l) { l.parts.clear(); });
  lists("a type with no record", false, [](List& l) { l.parts[0].second.clear(); });
  lists("a list that fits no entry", false, [](List& l) { l.parts[0].second.resize(1 << 14, l.parts[0].second[0]); });
  lists("a record of another type", false, [](List& l) { Rec* r = (Rec*)aligned_alloc(64, (sizeof(Rec) + 63) & ~63); *r = *l.parts[0].second[0].record; r->beta -= 2; l.parts[0].second[0].record = r; });
#ifdef SET_A
  lists("a record with other tops", false, [](List& l) { l.parts[0].second.back().tops = nullptr; });
#endif
  int pipes[2], jobs = getenv("JOBS") ? atoi(getenv("JOBS")) : 1, live = 0; if (pipe(pipes)) return 2;
  std::map<std::string, std::array<int, 2>> byCase, byCheck; std::string text;
  fcntl(pipes[0], F_SETFL, O_NONBLOCK);
  auto drain = [&] { char b[4096]; for (long k; (k = read(pipes[0], b, sizeof b)) > 0;) text.append(b, k); };
  for (auto& c : cases) {
    if (live == jobs) wait(nullptr), live--, drain();
    live++; if (fork()) continue;
    auto say = [&](std::string s) { s += "\n"; if (write(pipes[1], s.data(), s.size()) < 0) _exit(1); };
    List l = list, s = seen; Bytes p = honest; c.make(l, s, p);
    if (verify(e, s, p.data(), p.size())) say("a\t" + c.name), _exit(0);
    say("r\t" + c.name + "\t" + refused); skip = refused;
    if (skip.find("end - s") == skip.npos && skip != "bit < bits" && verify(e, s, p.data(), p.size())) say("o\t\t" + skip);   // without these two it would read past the proof
    _exit(0);
  }
  while (live--) wait(nullptr);
  drain(); std::istringstream in(text); int accepted = 0; for (auto& x : all) byCheck[x];
  for (std::string s; std::getline(in, s);) {
    size_t k = s.find('\t', 2); std::string name = s.substr(2, k - 2), check = k == s.npos ? "" : s.substr(k + 1);
    if (s[0] == 'o') { byCheck[check][1]++; continue; }
    byCase[name][0]++; if (s[0] == 'a') byCase[name][1]++, accepted++; else byCheck[check][0]++;
  }
  for (auto& x : byCase) printf("%s: %d accepted of %d\n", x.first.c_str(), x.second[1], x.second[0]);
  for (auto& x : byCheck) printf("  first to refuse %d, alone %d: %s\n", x.second[0], x.second[1], x.first.c_str());
  return accepted;
}
