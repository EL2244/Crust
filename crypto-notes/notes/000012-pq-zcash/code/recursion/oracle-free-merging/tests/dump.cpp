// dump.cpp DIR: objects for reference.py. DIR/leaves.txt: ids, grinding and gates of the leaves. DIR/k.log, k.body, k.values: a log, the top's body, the native values of its slots over payments
#include <fstream>
#include "../src/log.h"
#include "payments.h"
static void save(std::string f, const Bytes& b) { if (!std::ofstream(f).write((const char*)b.data(), b.size()).flush()) perror(f.c_str()), exit(1); }
static void values(const Occurrence& x, Bytes& o) { for (int c = 0; c < 4; c++) if (x.child[c]) { if (x.child[c]->type > 1) values(*x.child[c], o); else { const u8* p = (const u8*)&x.node().slot[c].value; o.insert(o.end(), p, p + 16); } } }
int main(int argc, char** argv) { if (argc != 2) return fputs("usage: dump DIR\n", stderr), 1;
  std::string dir = argv[1]; system_init(); Town town(2); auto* P = new NodeProver; u32 at = town.chain.height(); std::vector<Object> p;
  FILE* f = fopen((dir + "/leaves.txt").c_str(), "w"); if (!f) return perror(dir.c_str()), 1;
  fprintf(f, "%d %d\n", PAYMENT->layout.calls, (int)H_TXID);
  for (const RowSystem* y : {PAYMENT->sys[0], PAYMENT->sys[1]}) { for (u8 b : y->id.b) fprintf(f, "%02x", b); fprintf(f, " %d", y->s.step); for (int g : y->s.grind) fprintf(f, " %d", g); for (u16 e : y->basis) fprintf(f, " %d", e); for (auto& g : y->gates) fprintf(f, " %d %d", g.a, g.b); fputc('\n', f); }
  fclose(f);
  for (int i = 0; i < 4; i++) { static Made m; town.plan(i / 2, i & 1, m, i); town.prove(*PAYMENT, m); Object o; o.anchor = at - i; o.top = std::make_shared<Occurrence>(); o.top->type = 1; o.top->tx = m.tx; memcpy(o.top->stub, m.stub, STUB);
    p.push_back(*Object::derive(o.log())); p[i].check(PAYMENT->wire(m.record, m.body), town.chain); }
  auto join = [&](std::vector<const Object*> c, int slots) { Object o = *merge(*P, town.chain, c, slots, at); prepare(o); return o; };
  Object a = join({&p[0], &p[1]}, 2), b = join({&p[2]}, 2), c = join({&a, &b}, 2), d = join({&c, &p[3]}, 2), e = join({&p[3]}, 1), g = join({&d, &e, &p[2]}, 4), h = join({&g}, 1);
  Object cut = *h.cut([&](const Tx& t) { return t.txid() == p[0].top->tx.txid() || t.txid() == p[2].top->tx.txid(); }); int k = 0;
  for (Object* o : {&a, &c, &d, &g, &cut}) { auto& T = *NODE[o->top->type]; auto& y = (NodeBody&)*o->body; Bytes w, v; for (int i = 0; i < T.rounds; i++) w.insert(w.end(), y.message[i].begin(), y.message[i].end());
    w.insert(w.end(), y.columns.begin(), y.columns.end()); w.insert(w.end(), y.paths.begin(), y.paths.end()); values(*o->top, v); std::string s = dir + "/" + std::to_string(k++);
    Bytes log = o->log(); const u8* anchor = town.chain.anchor(at).data(); log.insert(log.begin(), anchor, anchor + 64); save(s + ".log", log); save(s + ".body", w); save(s + ".values", v); }
}
