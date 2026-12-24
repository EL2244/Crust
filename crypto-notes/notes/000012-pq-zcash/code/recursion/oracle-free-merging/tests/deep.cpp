// deep.cpp [depth]: the variant without sizes (-DUNSIZED). One payment is lifted again and again, until the block shows all the slots that it may
#include "../src/block.h"
#include "payments.h"
int main(int argc, char** argv) { int depth = argc > 1 ? atoi(argv[1]) : SHOWN_CAP - 1; system_init(); Town town(1); auto* P = new NodeProver; auto* F = new FinalProof(true); u32 at = town.chain.height();
  static Made m; town.plan(0, true, m); town.prove(*PAYMENT, m); Object o; o.anchor = at; o.top = std::make_shared<Occurrence>(); o.top->type = 1; o.top->tx = m.tx; memcpy(o.top->stub, m.stub, STUB);
  Object x = *Object::derive(o.log()); if (x.check(PAYMENT->wire(m.record, m.body), town.chain)) return 1;
  for (int d = 0; d < depth; d++) { if (d % 16 == 0) town.chain.skip(1), at++; auto y = merge(*P, town.chain, {&x}, 1, at); if (!y || prepare(*y)) return printf("failed at depth %d\n", d + 1), 1; if (d) x.top->release(); x = *y; }
  Bytes b = seal(*F, town.chain, {&x})->bytes(); double t = now(); bool ok = !!validate(b, town.chain); t = now() - t;
  printf("depth %d: block of %zu bytes, %s\n", x.top->nodes(), b.size(), ok ? "accepted" : "REFUSED"); fprintf(stderr, "validated in %.1f s\n", t / 1e3); return !ok;
}
