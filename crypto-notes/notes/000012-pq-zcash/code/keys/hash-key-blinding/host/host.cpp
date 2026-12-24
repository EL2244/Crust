// host run IMAGE R PLANS OUT : authorizes every group, checks it, writes the records for the batch, and prints sizes and median times.
// host sessions IMAGE R PLANS : the tests of sessions (sessions.h).
// IMAGE is a folder made by ../circuits/image.py. Set BIND for a link with a binding key.
#include <chrono>
#include "sessions.h"
using namespace host;

static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static void report(const char* name, std::vector<double> t) {
  std::sort(t.begin(), t.end());
  if (!t.empty()) printf("%s: median %.2f ms, 5%% %.2f, 95%% %.2f (%zu runs)\n", name, t[t.size() / 2], t[t.size() / 20], t[t.size() - 1 - t.size() / 20], t.size());
}

int main(int argc, char** argv) {
  if (argc < 5) return puts("host run|sessions image r plans [out]"), 2;
  std::vector<Plan> plans = read_plans(argv[4]);
  Host h(argv[2], {plans[0].id[0], plans[0].id[1], plans[0].id[2], plans[0].id[3]}, atoi(argv[3]), getenv("BIND"));
  if (argv[1][0] == 's') {
    Checker side(std::string(argv[2]) + "/S.prog");
    return sessions(h, side, plans);
  }
  FILE* out = fopen(argv[5], "wb");
  std::vector<double> link, dummy, after, check;
  for (const Plan& p : plans) {
    std::vector<int> seats = first_seats(p);
    std::vector<Chain> chains;
    for (size_t j = 0; j < p.groups.size(); j++) {
      double t = now();
      chains.push_back(h.chain(p, j, seats));
      if (const char* failed = h.prove_link(p, j, seats, chains[j])) return printf("link: %s\n", failed), 1;
      link.push_back(now() - t);
    }
    double t = now();
    Session x = h.open(p, seats, chains, fresh());
    if (size_t n = h.r * chains.size() - seats.size()) dummy.push_back((now() - t) / n);
    std::vector<Bytes> replies;
    for (size_t n = 0; n < seats.size(); n++) replies.push_back(*Device{h.net, p.members[seats[n]].seed, p.id}.sign(h.request(chains[0], x.group[0], n), {}));
    for (size_t n = 0; n + 1 < seats.size(); n++) h.accept(chains[0], x, n, replies[n]);
    t = now();  // the last approval arrives
    if (!h.accept(chains[0], x, seats.size() - 1, replies.back())) return puts("reply refused"), 1;
    Bytes first = h.upload(chains[0], x.group[0]);
    after.push_back(now() - t);
    for (size_t j = 0; j < chains.size(); j++) {
      Bytes u = h.upload(chains[j], x.group[j]), b = h.record(p.groups[j].a, j, p.before(j).a, p.txid, u);
      t = now();
      if (!h.check(p.groups[j].a, j, p.before(j).a, p.txid, u)) return puts("group refused"), 1;
      check.push_back(now() - t);
      fwrite(b.data(), b.size(), 1, out);
    }
  }
  fclose(out);
  printf("groups %zu; link proof %zu bytes, key proof %d, authority side of the upload %zu\n", check.size(), h.link_bytes(), row_bytes(), h.upload_bytes());
  report("link proof", link), report("dummy", dummy), report("after approval", after), report("check of the authority side", check);
}
