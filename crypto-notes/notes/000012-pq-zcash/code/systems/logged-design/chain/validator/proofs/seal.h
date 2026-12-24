// seal.h: the circuit files of a branch, and the check of a block proof on a list of items (Setup.lean, SealItems.lean).
#pragma once
#include "top.h"
namespace pv {
struct Item { int kind; const GroupRecord* group; const MergeRecord* top; };   // kind 0: full, 1: head, 2: top
/// The limits of a list: records, classes, thin records with products, tables of subroots, and the number of its entry.
inline void refuseUnlessFits(size_t records, size_t classes, size_t thin, size_t tables, u32 entry) {
  if (!records || records > 8192 || classes > 64 || thin > 128 || tables > 8 || entry >= 105) NO("vseal.list");
}
class Branch {
  B dir, tabs, ent; vector<pair<size_t, size_t>> items; map<u32, unique_ptr<Program>> programs; map<B, D32> tableDigests; D32 fd; u32 stage, steps;
  B item(size_t j) const { return j < items.size() ? tabs.substr(items[j].first, items[j].second) : B(); }
  B file(const char* name, u32 s, int j = -1) const { return rdf(dir + "/" + name + to_string(s) + (j < 0 ? "" : "-" + to_string(j))); }
  /// A class's number is 64 times its step plus 0 (group and approval), 1 (group), 2 .. 17 (heads) or 18 .. 25 (tops).
  const Program& program(u32 number) {
    auto& p = programs[number]; u32 s = number / 64, k = number % 64;
    auto covers = [&](size_t o) { return [=](int j) { return item(o + j); }; };
    if (p) return *p;
    if (k == 1) p = make_unique<Program>(file("full", s), NOL, 0, covers(steps + 2 + 64 * s));
    else if (!k) { auto& f = program(number + 1); p = make_unique<Program>(file("pair", s), f.n, (f.recl + 63) / 64 * 4, covers(steps + 18 + 64 * s)); }
    else if (k < 18) p = make_unique<Program>(file("head", s, k - 2), NOL, 0, covers(items.size()));
    else { size_t o = 65 * steps + 2 + 16 * (8 * s + k - 18); p = make_unique<Program>(file("top", s, k - 18), NOL, 0, [=](int j) { return j < 16 ? item(o + j) : B(); }); }
    return *p;
  }
  Shape shape(u32 e) const {
    auto w = [&](int i) { return u32(num(ent, 208 * e + 4 * i, 4)); }; Shape s{w(0), w(1), w(2), {}};
    for (u32 i = 0, o = 4; i < w(3); i++, o += 16) s.levels.push_back({w(o), w(o + 1), w(o + 2), w(o + 3), w(o + 4), w(o + 5), w(o + 6), w(o + 8), w(o + 9), w(o + 10), w(o + 11), w(o + 12)});
    return s;
  }
 public:
  vector<unique_ptr<Tables>> tables; unique_ptr<ApprovalTable> approval; unique_ptr<SlotTypes> slots; vector<B> ty; B aty;
  /// timing: E, lag, life, four bytes each; f0 and n0 are the digests in the branch record.
  Branch(const B& dir, const B& pid32, u32 stage, const vector<u32>& K, const B& bd, const B& f0, const B& n0, const B& timing, const B& padRoot) : dir(dir), stage(stage), steps(K.size()) {
    tabs = rdf(dir + "/tabs"); ent = rdf(dir + "/entries"); B hm = GB(3, "hm", pid32).out(144), b = pid32, d;
    for (size_t o = 64; o + 8 <= tabs.size();) { size_t n = min<u64>(num(tabs, o, 8), tabs.size() - o - 8); items.push_back({o + 8, n}); o += 8 + n; }
    u32 tops = stage == 2 ? 8 * steps : 0;
    for (u64 x : {u64(stage - 1), u64(133), u64(5), u64(2), u64(1), u64(0), u64(tabs.size()), u64(22160 + 576 * steps + 32 * tops)}) b += le(x, 4);
    b = zf(b + str(tree(23, tabs)) + hm, 288);
    for (u32 s = 0; s < steps; s++) for (int j = 0; j < 16; j++) b += str(tree(7, file("head", s, j)));
    for (u32 s = 0; s < steps; s++) b += str(tree(7, file("full", s))) + str(tree(7, file("pair", s)));
    b += str(tree(7, rdf(dir + "/approval"))) + ent; b.resize((b.size() + 31) / 32 * 32);
    for (u32 j = 0; j < tops; j++) b += str(tree(7, file("top", j / 8, j % 8)));
    STOP_UNLESS(f0 == str(tree(8, b)));
    vector<const Tables*> T; B names = bd;
    for (u32 s = 0; s < steps; s++) {
      tables.emplace_back(new Tables(item(s), padRoot)); T.push_back(tables[s].get());
      ty.push_back(G("id", pid32 + bd + le(2, 4) + le(K[s], 4) + timing + G("pm", item(s)))); names += ty[s];
    }
    approval = make_unique<ApprovalTable>(item(steps), hm);
    for (u32 x : {71, 64, 4, 37, 5, 26, 4, 60, 0, 0, 0}) d += le(x, 4);
    aty = G("ty a", d + pid32 + hm + bd); names = zf(names, 32 + 32 * max(2u, steps)) + aty;
    if (stage == 2) {
      slots = make_unique<SlotTypes>(T, ty, aty);
      for (u32 t = 0; t < 16; t++) names += t > 4 * steps ? B(32, 0) : t && t % 4 == 0 ? aty : slots->ty[t]->pid;
    }
    STOP_UNLESS(n0 == (slots ? slots->free : B(32, 0)));
    fd = call3(24, 0, d32(f0), tree(40, names), D32());
  }
  void verify(const vector<Item>& list, const B& proof) {
    map<u32, vector<const Item*>> by;
    for (auto& x : list) {
      const Stmt* s = x.kind < 2 ? x.group->x : 0;
      by[x.kind == 0 ? 64 * s->step + !s->pair() : x.kind == 1 ? 64 * s->step + 2 + 8 * s->p() + s->g() % 8 : 64 * x.top->T.step + 18 + 4 * x.top->T.one + Top::form(*x.top)].push_back(&x);
    }
    vector<Class> cs; B counts(512, 0), lengths; vector<B> names; vector<D32> tabd, digests; size_t slow = 0;
    for (auto& z : by) {
      auto& l = z.second; u32 k = z.first % 64; Class c{&program(z.first), l.size()}; counts.replace(2 * z.first, 2, le(l.size(), 2));
      if (k < 2) {
        const Tables& T = *tables[z.first / 64]; size_t fa = program(z.first | 1).rows.size();
        c.words = [&, fa](size_t i, const V& nu) { auto& r = *l[i]->group; Words w; Group(T, *r.x, r.co).words(nu, w[0], w[1]); if (r.x->pair()) Approval(*approval, *r.x, r.ac).words(&nu[fa], w[2], w[3]); return w; };
        c.fold = [&, fa, k](const V& nu, const Words& w) {
          GroupFold g(T, nu, w[0], w[1]); unique_ptr<ApprovalFold> a; if (!k) a = make_unique<ApprovalFold>(&nu[fa], w[2], w[3]); V o;
          for (auto* x : l) { auto& r = *x->group; o.push_back(g(Group(T, *r.x, r.co))); if (a) o.back() += (*a)(Approval(*approval, *r.x, r.ac)); }
          return o;
        };
        for (auto* x : l) {
          auto& r = *x->group; const Stmt& s = *r.x; B nr = s.head.substr(Stmt::NR, 32); size_t j = find(names.begin(), names.end(), nr) - names.begin(); D32 a, number;
          if (j == names.size()) {
            B all(32, 0); for (auto& y : s.hist->recs) all += y;
            names.push_back(nr); lengths += le(all.size() - 32, 4); auto f = tableDigests.find(nr);
            tabd.push_back(f != tableDigests.end() ? f->second : tableDigests[nr] = tree(86, all));
          }
          if (s.pair()) a = tree(70, aty + s.head.substr(Stmt::TXID, 32) + le(s.g(), 4) + s.approval + r.ac);
          number.w[0] = j; digests.push_back(call3(102, !s.pair(), tree(38, s.head + s.stub + r.co), a, number));
        }
      } else if (k < 18) {
        c.kind = Class::HEAD;
        c.fold = [&](const V&, const Words& w) { V o; for (auto* x : l) o.push_back(dot(w[0].data(), words(headRecord(*x->group->x).data(), 18).data(), min<size_t>(18, w[0].size()))); return o; };
        for (auto* x : l) { auto& s = *x->group->x; digests.push_back(call3(102, 2, tree(54, headRecord(s)), d32(B(1, s.p()) + char(s.g() % 8)), D32())); }
      } else {
        c.kind = Class::TOP; c.words = [&](size_t i, const V& nu) { return Top(*l[i]->top).words(nu); };
        c.rest = [&](size_t i, const V& nu, const V& em, Front& f) { Top(*l[i]->top).columns(nu, em, f); };
        for (auto* x : l) digests.push_back(Top(*x->top).digest());
      }
      if (!c.shared()) slow += l.size();
      cs.push_back(c);
    }
    u64 sites = placeClasses(cs); u32 e = 0;
    while (e < 105 && num(ent, 208 * e, 4) < sites) e++;
    refuseUnlessFits(list.size(), cs.size(), slow, names.size(), e);
    counts += le(stage, 4) + le(e, 8) + le(names.size(), 4) + zf(lengths, 32); tabd.resize(8);
    Stream s(call3(0, 0, call3(16, 0, fd, tree(118, counts), tree(182, tabd)), tree(6, digests), tree(166, B(33, 0))), proof);
    checkBack(s, shape(e), [&](int L) { return checkFront(s, cs, L); });
  }
};
}
