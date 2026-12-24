// test_formats.cpp: small programs that the loader or the emitter must refuse, each with the cheat that it would allow.
#include <functional>
#include "builder.h"
#include "emit.h"
using namespace wrap;
typedef std::function<void(Builder &)> Edit;
// Forty calls with free data and constant tags, of slice 0 but for call 2, and one public word.
static Program small(int slice, Edit more) {
  Builder B(40);
  B.at = 8;
  for (u32 c = 0; c < 40; c++) {
    for (u32 i = 0; i < 25; i++)
      if (i < TAG)
        B.read(B.in(c, i), 8);
      else if (i == TAG && c == 2)
        B.read(B.in(c, i), 0, tag(slice, STEP, c, 0));
      else
        B.tie(B.in(c, i), NOL, NOL, i == TAG ? tag(0, STEP, c, 0) : 0);
    B.op(2, c, 0, 0, 0);
    if (c > 2) B.commit(B.view(B.out(c, 4), B.out(c, 5)) * B.view(B.out(c - 1, 0), B.in(c, 7)));
  }
  more(B);
  B.g.rec = B.at, B.g.npub = 1, B.g.D = 1;
  return B.g;
}
static vector<Export> inputs_of(u32 c, int lanes) {
  vector<Export> e;
  for (int i = 0; i < lanes; i++) e.push_back({Builder::in(c, i), ~u64(0)});
  return e;
}
static void trial(const char *name, std::function<const char *()> f) {
  try {
    printf("%s: %s\n", name, f());
  } catch (Refuse &r) {
    printf("%s: refuse: %s\n", name, r.what());
  }
}
int main() {
  Edit none = [](Builder &) {};
  Options wrap = {16, 32, 2};
  trial("the plain program, with a call exported", [&] { return Layout(small(0, none), inputs_of(2, 20), wrap), "loads"; });
  trial("the verifier's own call names the layer's slice", [&] { return Layout(small(2, none), inputs_of(2, 20), wrap), "loads"; });
  trial("an export covers a constant tag", [&] {
    Layout L(small(0, none), inputs_of(2, 21), wrap);
    Machine m = L.base;
    vector<u64> sent(21), x(1);
    sent[20] = tag(2, STEP, 0, 0);
    return L.evaluate(m, x.data(), sent.data()) ? "the verifier calls its own slice" : "false tag refused";
  });
  trial("an export repeats a lane", [&] { return Layout(small(0, none), {{100, 1}, {100, 2}}, wrap), "loads"; });
  trial("an export of what the verifier computes", [&] {
    auto e = inputs_of(2, 20);
    return e.push_back({Builder::out(2, 0), 1}), Layout(small(0, none), e, wrap), "loads";
  });
  trial("a fixed row and four exports", [&] { // the same eight words
    u32 l[] = {150, 152, 154, 156, 158, 160};
    Program a = small(0, none), b = a;
    a.fx.push_back({{l[0], l[1], l[2], l[3], l[4], l[5]}, {}, K(1) << 64 | 162});
    Layout without(b, {{l[0], l[1]}, {l[2], l[3]}, {l[4], l[5]}, {162, 1}}, wrap);
    a.mp = without.g.mp;
    Layout with(a, {}, wrap);
    return with.serialize() == without.serialize() ? "one digest" : "two digests";
  });
  trial("a public hint that no public constraint fixes", [&] { // the relation: lane 0 of the output of call 5 is x
    u32 hint;
    Program g = small(0, [&](Builder &B) {
      Wire x = {2};
      Expr p = B.put(x, 0, true), h = B.hint(B.freeze(p), 0);
      hint = B.freeze(h), B.zero(h ^ B.view(B.out(5, 0)), "");
    });
    Layout L(g, {}, wrap);
    Format f(L, Shape("0,4,2,11,8,100,1,0,2,2,2,0,0"), true);
    Emitted e = emit(f, 9);
    vector<u8> record(g.rec);
    for (u8 &b : record) b = rand();
    Witness w(L);
    w.m.run(record.data());
    u64 x = w.m.lane[Builder::out(5, 0)] ^ 1;
    memcpy(record.data(), &x, 8), w.m.wrong_hint = f.pub.wrong_hint = hint, w.m.run(record.data()), w.fill(L);
    Proof p = prove(f, w, &x);
    Machine m(e.g);
    for (m.wrong_hint = 0; m.wrong_hint < e.g.w.size(); m.wrong_hint++)
      if (e.g.w[m.wrong_hint].t == 3 && !m.run(p.record.data())) return "the program accepts a false statement";
    return "false statement refused";
  });
}
