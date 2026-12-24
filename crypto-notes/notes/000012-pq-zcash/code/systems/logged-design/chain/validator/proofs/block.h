// block.h: the proofs of a block, for ledger.h: statements, Derive, merge records and block proofs.
// The folder FILES holds one folder of circuit files for each branch, found by its digest f0.
#pragma once
#include <dirent.h>
#include <time.h>
#include "seal.h"
static double SPENT_S[3];   // seconds on records, merge proofs and block proofs
static double seconds() { timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static pv::Branch& branchFiles(const Br& b) {
  static map<B, unique_ptr<pv::Branch>> loaded; auto& p = loaded[b.bd];
  if (p) return *p;
  B root = getenv("FILES"); DIR* d = opendir(root.c_str());
  while (dirent* e = d ? readdir(d) : 0) if (rdf(root + "/" + e->d_name + "/f0", 0) == b.f0) {
    p = make_unique<pv::Branch>(root + "/" + e->d_name, P0, 2 - b.Q, b.K, b.bd, b.f0, b.n0, le(EE, 4) + le(GG0, 4) + le(LA, 4), PADN[19]); break;
  }
  if (!p) { fprintf(stderr, "no circuit files with the digest of the branch record\n"); exit(2); }
  closedir(d); return *p;
}
static const pv::History* historyOf(File* f) {
  static map<B, pv::History> known; auto i = known.find(f->nr);
  if (i == known.end()) { auto& h = known[f->nr]; for (u32 k = 1; k <= f->n; k++) h.add(FL[k]->rec); return &h; }
  return &i->second;
}
/// The statements of a form's groups.
static void statements(const Br& b, const Form& f, vector<pv::Stmt>& out) {
  const St& anchor = ST[CH[f.l - T0]]; File* fe = FL[f.e]; B zd = b.Q ? zid(anchor, fe) : B(), parts, ids(64, 0);
  for (u32 i = 0; i < f.n; i++) parts += le(f.pl[i], 4) + f.lam.substr(32 * i, 32);
  B nx = G("nx", le(f.n + 65536 * f.R, 4) + le(f.l, 4) + le(f.ex, 4) + b.bd + le(f.vb, 8) + le(f.fee, 8) + le(f.tp.size(), 2) + f.tp + f.a + f.cm.substr(62) + parts +
    f.cm.substr(0, 62) + f.nf + anchor.rt + zd), all = H(31, sub(4) + f.C, f.a);
  if (f.ids.size()) ids = zf(f.ids[0], 63) + '\1';
  for (u32 g = 0; g < f.C; g++) {
    B al = H(31, sub(4) + (1ull << 39) + g, all, 32), nf, cm;
    for (u32 d = 0; d < 2; d++) for (u32 j = 0, x = 2 * g; j < 2; j++, x++) nf += d > f.p ? B(32, 0) : x < f.n ? f.nf.substr(32 * (d * f.n + x), 32) : nm(H(11, f.e + d, B(32, 0) + PID));
    for (u32 x = 2 * g; x < 2 * g + 2; x++) cm += zf(x < f.n ? f.cm.substr(62 * x, 62) : mkcm(B(), al, 1, 0), 64);
    B head = le(2, 4) + le(b.K[f.step], 4) + le(f.e, 4) + le(f.p, 4) + le(f.l, 4) + le(f.n + 4096 * g, 4) + le(g ? 0 : f.fee, 8) + le(g || f.vb < 0 ? 0 : f.vb, 8) +
      le(g || f.vb > 0 ? 0 : -f.vb, 8) + P0 + f.m + f.a.substr(32 * g, 32) + ids + al + f.a.substr(32 * ((g + f.C - 1) % f.C), 32) + branchFiles(b).ty[f.step] + nx + fe->nr +
      nf + cm + anchor.rt + zf(zd, 32) + le(f.R, 64);
    out.push_back({head, f.stubs.substr(420 * (g / 8), 420), g < f.R ? f.stubs.substr(420 * ((f.C + 7) / 8) + 180 * g, 180) : B(), historyOf(fe), f.step});
  }
}
static void checkProofs(const Br& b, const vector<Form>& forms, const Log& log, const vector<vector<Item>>& lists, const B& seals) {
  using namespace pv; Branch& F_ = branchFiles(b); double t0 = seconds(); vector<Stmt> st; vector<GroupRecord> rec; set<B> asked;
  for (auto& f : forms) statements(b, f, st);
  rec.resize(st.size()); B co, last;
  for (size_t i = 0; i < st.size(); i++) {
    auto& x = st[i]; auto& r = rec[i]; if (x.g() % 8 == 0) co = groupCoins(*F_.tables[x.step], x, &last);
    r.x = &x; r.co = co; r.name = nodeId(last + 'p' + le(x.g(), 4));
    if (x.pair()) { B l; r.ac = approvalCoins(F_.aty, x, &l); r.name = nodeId(r.name + 'a' + l + le(x.g(), 4)); }
  }
  double t1 = seconds(); vector<unique_ptr<MergeRecord>> nodes(log.N.size());
  for (size_t i = nodes.size(); i--;) {   // children come after their parents in the log
    auto& n = log.N[i]; auto& T = F_.slots->merge(n.ty); auto& r = *(nodes[i] = make_unique<MergeRecord>(T)); Child ch[4]; u64 nonce[8]; B first(1, n.ty);
    r.om = n.omb; r.depth = n.r[0].dep;
    for (int k = 0; k < 8; k++) if (T.w[k].B) { auto& y = n.r[T.ri[k]]; r.root[k] = y.root; r.place[k] = y.pl; nonce[T.ri[k]] = y.v; }
    for (int c = 0; c < n.f; c++) {
      auto& s = n.s[c]; const Record* live = n.mk[c] == 1 ? (Record*)&rec[s.ch] : n.mk[c] == 2 ? nodes[s.ch].get() : 0;
      ch[c] = {live, s.ty, u32(s.pi), live ? live->name : s.name, s.nv}; first += char(s.ty) + le(s.pi, 2) + ch[c].name;
    }
    if (!asked.insert(first + r.root[0] + le(r.place[0], 1) + le(r.depth, 1) + le(nonce[0], 8)).second) NO("vnode.twice");
    deriveMerge(*F_.slots, *F_.approval, r, ch, nonce);
  }
  double t2 = seconds(); Rd q(seals);
  for (auto& l : lists) { vector<pv::Item> items; for (auto& x : l) items.push_back({x.k, x.k < 2 ? &rec[x.i] : 0, x.k < 2 ? 0 : nodes[x.i].get()}); F_.verify(items, q.get(q.leb(1 << 28))); }
  SPENT_S[0] += t1 - t0; SPENT_S[1] += t2 - t1; SPENT_S[2] += seconds() - t2;
}
