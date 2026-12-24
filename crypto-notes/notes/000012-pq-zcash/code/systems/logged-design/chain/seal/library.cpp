// library.cpp: the block proofs of one branch, behind the interface of api.h.
#include <dlfcn.h>
#include <set>
#include "files.h"
#include "front_prove.h"
#include "full_fold.h"
#include "head.h"
#include "top.h"
using namespace seal;
unsigned char seal_pay[33];

static void* open(const std::string& name) { void* l = dlopen(name.c_str(), RTLD_NOW | RTLD_LOCAL); need(l); return l; }
template <class Fn> static Fn* symbol(void* l, const char* name) { void* f = dlsym(l, name); need(f); return (Fn*)f; }

int seal_files(const char* dir, const char* lib, const u8* pid, int stage, const unsigned* K, int steps, const unsigned* timing, u8* f0) try {
  Files f; memcpy(f.pid.data(), pid, 32); f.stage = stage; f.steps = steps; f.hm.resize(144); f.each([](const std::string&, Bytes&) {});
  std::vector<Bytes> items, covers, topCovers;
  for (int s = 0; s < steps; s++) {
    void* l = open(std::string(lib) + "/libpaytest_" + " QM"[stage] + "_" + std::to_string(K[s]) + ".so");
    symbol<void(const u8*)>(l, "pay_init")(pid); symbol<void(u8*)>(l, "pay_hm")(f.hm.data());
    auto tables = symbol<size_t(u8*)>(l, "test_tables"); items.emplace_back(tables(nullptr)); tables(items[s].data());
    GroupKit kit(items[s]); Program full = kit.program(false), pair = kit.program(true);
    f.full[s] = full.bytes(); f.pair[s] = pair.bytes();
    Circuit a(full), b(pair);
    for (bool stack : {false, true}) for (auto* c : {&a, &b}) for (auto& x : c->compile(stack)) covers.push_back(x);
  }
  for (int s = 0; s < steps; s++) for (u32 j = 0; j < HEADS; j++) f.heads[HEADS * s + j] = headProgram(stage, K[s], j / 8, j % 8).bytes();
  if (stage == 2) {
    TopKit kit(lib, {K, K + steps}, pid, timing);
    for (u32 j = 0; j < TOPS * steps; j++) { Program p = kit.program(j / TOPS, j % TOPS); f.tops[j] = p.bytes(); for (auto& x : Circuit(p).compile(false)) topCovers.push_back(x); }
  }
  items.push_back(ApprovalTable().bytes()); items.emplace_back();
  items.insert(items.end(), covers.begin(), covers.end()); items.insert(items.end(), topCovers.begin(), topCovers.end());
  f.tabs = Files::pack(items); f.write(dir); memcpy(f0, f.f0().data(), 32); return 0;
} catch (std::exception&) { return 1; }

static struct Branch {
  u32 stage; Digest fd; std::unique_ptr<Circuits> G; std::vector<std::unique_ptr<GroupKit>> groups; std::vector<std::unique_ptr<FullType>> types;
  std::unique_ptr<TopKit> tops;
} branch;

int seal_init(const char* dir, const char* lib, const u8* pid, int stage, const unsigned* K, int steps, const u8* bd, const u8* ty, const u8* aty, const u8* nty, int nn,
              u8* f0, u8* fd) try {
  branch = Branch(); Files f; memcpy(f.pid.data(), pid, 32); f.stage = branch.stage = stage; f.steps = steps; f.read(dir);
  Bytes names(bd, bd + 32); names.insert(names.end(), ty, ty + 32 * std::max(2, steps)); names.insert(names.end(), aty, aty + 32);
  if (stage == 2) names.insert(names.end(), nty, nty + 32 * nn);
  branch.fd = f.fd(names); memcpy(fd, branch.fd.data(), 32); memcpy(f0, f.f0().data(), 32);
  auto items = f.items(); need(items[steps] == ApprovalTable().bytes());
  if (stage == 2) branch.tops = std::make_unique<TopKit>(lib, std::vector<u32>(K, K + steps), pid, nullptr);
  for (int s = 0; s < steps; s++) {
    branch.groups.push_back(std::make_unique<GroupKit>(items[s])); need(branch.groups[s]->T.K == K[s]); memcpy(branch.groups[s]->approvalType.data(), aty, 32);
    GroupKit& kit = *branch.groups[s]; memcpy(kit.pid.data(), pid, 32); memcpy(kit.type.data(), ty + 32 * s, 32);
    // The code that forms words and calls is written for these programs, so the files must hold them.
    need(!memcmp(kit.T.hm, f.hm.data(), 144) && f.full[s] == kit.program(false).bytes() && f.pair[s] == kit.program(true).bytes());
    for (u32 j = 0; j < HEADS; j++) need(f.heads[HEADS * s + j] == headProgram(stage, K[s], j / 8, j % 8).bytes());
    for (u32 j = 0; j < TOPS && stage == 2; j++) need(f.tops[TOPS * s + j] == branch.tops->program(s, j).bytes());
    for (bool pair : {true, false}) branch.types.push_back(std::make_unique<FullType>(*branch.groups[s], pair));
  }
  branch.G = std::make_unique<Circuits>(std::move(f)); return 0;
} catch (std::exception&) { return 1; }

/// A list of items, sorted into classes.
struct List {
  std::vector<std::unique_ptr<Item>> items; std::vector<Class> classes; std::vector<u32> numbers; u32 entry;
  struct Underived {};
  enum Use { COUNT, VERIFY, CLOSE };
  List(int n, const seal_item* x, Use use) : items(std::max(n, 0)) {
    std::vector<u32> number(items.size()); std::atomic<bool> refused{false};
    need(n <= 8192);
    for (int i = 0; i < n; i++) need(x[i].step >= 0 && size_t(x[i].step) < branch.groups.size() && x[i].kind >= 0 && x[i].kind <= (branch.stage < 2 ? 0 : 2));
    parallel(items.size(), [&](size_t i) {
      int step = x[i].step, j = 0; Head h;
      if (x[i].kind < 2) { memcpy(h.b, x[i].c->hd, 784); if (!branch.groups[step]->admits(h)) { refused = true; return; } }
      if (x[i].kind == 1) items[i] = headItem(*x[i].c, use == CLOSE, j), number[i] = 64 * step + HEAD + j;
      if (x[i].kind == 2) items[i] = branch.tops->item(x[i].rec, x[i].body, x[i].nb, use == CLOSE, step, j), number[i] = 64 * step + TOP + j;
      if (x[i].kind) { if (!items[i]) refused = true; return; }
      const jc& c = *x[i].c; const GroupKit& K = *branch.groups[x[i].step]; number[i] = 64 * x[i].step + (c.as ? PAIR : FULL);
      if (use == COUNT) return;
      auto item = std::make_unique<FullItem>(K, c.hd, K.table(h, (const u8*)c.tab + 784), c.stub, c.as);
      if (!item->derive() || (use == CLOSE && !item->hold(c.body, c.nb, c.ab, c.na))) refused = true;
      items[i] = std::move(item);
    });
    if (refused) throw Underived();
    std::map<u32, std::vector<const Item*>> by;
    for (size_t i = 0; i < items.size(); i++) by[number[i]].push_back(items[i].get());
    for (auto& [k, v] : by) {
      bool full = k % 64 < HEAD; const Circuit* G;
      if (k % 64 < TOP || use == CLOSE) G = (*branch.G)(k);
      else { const TopType& T = branch.tops->type(k / 64, k % 64 - TOP); G = branch.G->beside(k, [&] { return T.beside(); }); }
      classes.push_back({G, full ? branch.types[2 * (k / 64) + k % 64].get() : nullptr, v, full}); numbers.push_back(k);
    }
    std::set<Digest> tables;
    for (int i = 0; i < n; i++) if (!x[i].kind) { Digest d; memcpy(d.data(), x[i].c->hd + Head::NR, 32); tables.insert(d); }
    need(tables.size() <= 8); entry = fit(classes);
  }
  Digest sid() const { return sidOf(branch.fd, branch.stage, entry, classes, numbers, seal_pay); }
};

long seal_sites(int n, const seal_item* x) try { List l(n, x, List::COUNT); return laySites(l.classes); } catch (...) { return -1; }

static void verify(List& l, const Digest& sid, const u8* proof, size_t len, u8* last) {
  Reader in(sid, proof, len); Shape S = shapeAt(l.entry);
  verifyBack(in, S, [&](int lgJ) { timer.lap(BACK); return verifyFront(in, l.classes, lgJ); });
  auto end = in.finish(); timer.lap(BACK); if (last) memcpy(last, end.data(), 40);
}
int seal_verify(int n, const seal_item* x, const u8* proof, size_t len, int t, u8* last) try {
  for (u8 b : seal_pay) need(!b);
  threads = t; timer = Clock(); List l(n, x, List::VERIFY); timer.lap(RECORDS);
  Digest sid = l.sid(); timer.lap(SID); verify(l, sid, proof, len, last); return 0;
} catch (...) { return 1; }

long seal_close(int n, const seal_item* x, int t, int any, u8* out, size_t room) try {
  threads = t; timer = Clock(); List l(n, x, List::CLOSE); timer.lap(RECORDS);
  Digest sid = l.sid(); timer.lap(SID);
  Shape S = shapeAt(l.entry); std::vector<State> In(S.J, IDLE);
  for (auto& c : l.classes) parallel(c.items.size(), [&](size_t i) { c.items[i]->calls(&In[c.site + i * c.stride()]); });
  timer.lap(CALLS); Writer w(sid); bool holds = true;
  struct False {};
  try { proveBack(w, S, In.data(), [&](int lgJ) { timer.lap(BACK); Front f = proveFront(w, l.classes, In.data(), S.J, lgJ, holds); if (!holds && !any) throw False(); return f; }); }
  catch (False&) { return -3; }
  Bytes b = w.finish(); timer.lap(BACK);
  if (b.size() > room) return -1;
  memcpy(out, b.data(), b.size()); return b.size();
} catch (List::Underived&) { return -2; } catch (...) { return -1; }

void seal_times(double* t) { memcpy(t, timer.t, sizeof timer.t); t[FRONT] += t[WORDS] + t[PRODUCTS] + t[SITES]; }
