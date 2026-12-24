// wrap_main.cpp: the command line of Wrap.
//   wrap p program shape records offset index out   proves the record at offset + index * (its length); writes out
//                                                   (the wire), out.rec (the record) and out.x (the public words)
//   wrap v program shape public wire [runs]         public holds the inner proof's public words
//   wrap e program shape depth out [record]         writes the verifier as a program, with out.exports, and runs it
//   wrap t program shape records offset index flips bit flips and cheating provers (test build)
//   wrap s program shape records offset index       cheats against programs that lack one check (test build)
// A program file may come with program.exports, a list of (lane, mask) pairs.
#include <memory>
#include <set>
#include "files.h"
#include "emit.h"
using namespace wrap;
int main(int c, char **a) {
  keep_memory();
  if (c < 6 || c < (*a[1] == 'p' || *a[1] == 't' ? 8 : *a[1] == 's' ? 7 : 6) || (*a[1] == 'v' && c > 6 && atoi(a[6]) < 1))
    return fputs("usage: see the first lines of wrap_main.cpp\n", stderr), 2;
  try {
    double t0 = seconds();
    Shape s(a[3]);
    Layout L(read_program(a[2]), read_exports(a[2]), {16, 32, s.slice(), false});
    Format f(L, s, test_switch("TOY"));
    double load = seconds() - t0;
    if (*a[1] == 'p') {
      auto b = read_file(a[4]);
      const u8 *rec = record_at(b, L.g, atol(a[5]), atol(a[6]));
      std::map<std::string, double> log;
      double cpu = cpu_seconds();
      t0 = seconds();
      Witness w(L);
      if (w.m.run(rec)) throw Refuse("the inner proof is not accepted");
      w.fill(L);
      Proof p = prove(f, w, (const u64 *)rec, {}, &log);
      if (verify(f, (const u64 *)rec, p.wire) != p.record) throw Refuse("the prover's own check failed");
      printf("calls %d, extra lanes %d, slots %zu, k %d, rows %d; wire %zu B, record %zu B; %.3f s, %.3f core-s\n", L.N, L.Z, f.slots.size(), 16 * f.s.k1,
             f.rows, p.wire.size(), p.record.size(), seconds() - t0, cpu_seconds() - cpu);
      if (getenv("VERBOSE"))
        for (auto &e : log) printf("  %s %.0f\n", e.first.c_str(), e.second);
      write_file(a[7], p.wire), write_file(a[7] + std::string(".rec"), p.record);
      write_file(a[7] + std::string(".x"), vector<u8>(rec, rec + 8 * L.g.npub));
    }
    if (*a[1] == 'v') {
      auto x = read_public(a[4], L.g), w = read_file(a[5]);
      vector<double> t;
      for (int i = 0; i < (c > 6 ? atoi(a[6]) : 1); i++) t0 = seconds(), verify(f, (u64 *)x.data(), w), t.push_back(seconds() - t0);
      std::sort(t.begin(), t.end());
      printf("accept; load %.0f ms, check %.2f ms\n", 1e3 * load, 1e3 * t[t.size() / 2]);
    }
#ifdef HOOKS
    if (*a[1] == 't') {
      auto b = read_file(a[4]);
      const u8 *rec = record_at(b, L.g, atol(a[5]), atol(a[6]));
      const u64 *x = (const u64 *)rec;
      Witness w(L);
      w.m.run(rec), w.fill(L);
      std::unique_ptr<Emitted> e(new Emitted(emit(f, s.inner ? 5 : 9)));
      auto accepts = [&](const u64 *y, const vector<u8> &wire) {
        try {
          return verify(f, y, wire), 1;
        } catch (Refuse &) {
          return 0;
        }
      };
      std::set<std::string> names;
      auto passes = [&](const vector<u8> &record) { // the verifier as a program, on the prover's record
        Machine m(e->g);
        int bad = m.run(record.data());
        for (size_t i = 0; i < e->g.az.size(); i++)
          if (m.wire[e->g.az[i]]) names.insert(e->names[i]);
        return !bad;
      };
      Proof p = prove(f, w, x);
      printf("honest: accepted %d of 1", accepts(x, p.wire));
      if (e) printf(", by the program %d", passes(p.record));
      int n = atoi(a[7]), ok = 0, also = 0;
      for (int i = 0; i < n; i++) {
        size_t at = (i * p.wire.size() * 8 + rand() % (p.wire.size() * 8)) / n;
        p.wire[at / 8] ^= 1 << at % 8, ok += accepts(x, p.wire), p.wire[at / 8] ^= 1 << at % 8;
        at = (i * p.record.size() * 8 + rand() % (p.record.size() * 8)) / n;
        if (e) p.record[at / 8] ^= 1 << at % 8, also += passes(p.record), p.record[at / 8] ^= 1 << at % 8;
      }
      printf("\nflipped bits: accepted %d of %d", ok, n);
      if (e) printf(", by the program %d of %d", also, n);
      Machine m(e->g);
      ok = n = 0;
      for (u32 i = 0, h = 0; i < e->g.w.size(); i++)
        if (e->g.w[i].t == 3 && h++ % 5 == 0) m.wrong_hint = i, n++, ok += !m.run(p.record.data());
      printf("\nfalse hints in the program, later hints following: unnoticed %d of %d", ok, n);
      auto trial = [&](const char *name, int from, int to, long Tamper::*field, int step) {
        ok = also = 0, names.clear();
        for (int i = 0; i < 6; i++) {
          size_t at = 0;
          u64 bit = 0;
          while (to && !bit) at = rand() % L.N * L.lanes + from + rand() % (to - from), bit = u64(1) << rand() % 64 & ~L.dropped[at];
          Tamper t;
          if (field) t.*field = step * i + 1;
          w.row[at] ^= bit;
          Proof q = prove(f, w, x, t);
          w.row[at] ^= bit, ok += accepts(x, q.wire), also += e && passes(q.record);
        }
        printf("\n%s: accepted %d of 6", name, ok);
        if (e) printf(", by the program %d; false:", also);
        for (auto &s : names) printf(" %s,", s.c_str());
      };
      trial("false input", 0, 25, nullptr, 0), trial("false inner state", 25, 75, nullptr, 0), trial("false hint or copy", 75, 77, nullptr, 0);
      trial("false inner state, fold adjusted", 25, 75, &Tamper::adjust, 1);
      trial("false message", 0, 0, &Tamper::element, 53), trial("no grinding", 0, 0, &Tamper::unground, 13);
      trial("symbol changed after the front end's table", 0, 0, &Tamper::symbol, 9973), trial("false answer to a sample", 0, 0, &Tamper::sample, 7);
      trial("false test row", 0, 0, &Tamper::row, 71);
      vector<u64> y(x, x + L.g.npub);
      y[0] ^= 1, printf("\nanother statement: accepted %d of 1\n", accepts(y.data(), p.wire));
    }
    if (*a[1] == 's') {
      auto b = read_file(a[4]);
      const u8 *rec = record_at(b, L.g, atol(a[5]), atol(a[6]));
      Witness w(L);
      w.m.run(rec), w.fill(L);
      struct Case {
        const char *check;
        long Tamper::*field;
        long at;
      };
      for (Case k : {Case{"front end", &Tamper::element, 100}, {"ground bits", &Tamper::unground, 20}, {"test row", &Tamper::row, 5}, {"h", &Tamper::symbol, 7}}) {
        Tamper t;
        t.*k.field = k.at;
        Proof p = prove(f, w, (const u64 *)rec, t);
        Emitted all = emit(f, 5), less = emit(f, 5, k.check);
        printf("%s: false constraints with it %d, without it %d\n", k.check, Machine(all.g).run(p.record.data()), Machine(less.g).run(p.record.data()));
      }
    }
#endif
    if (*a[1] == 'e') {
      Emitted e = emit(f, atoi(a[4]), c > 7 ? a[7] : "");
      write_file(a[5], e.g.write()), write_exports(a[5], e.exports);
      printf("calls %u, hints %u (%d kept), wires %zu, products %zu, record %u B\n", e.g.ncall, e.g.nhint, e.hints, e.g.w.size(), e.g.P.size(), e.g.rec);
      if (c > 6) {
        Machine m(e.g);
        auto rec = read_file(a[6]);
        rec.resize(e.g.rec);
        printf("false constraints %d", m.run(rec.data()));
        std::map<std::string, int> n;
        for (size_t i = 0; i < e.g.az.size(); i++) n[e.names[i]] += m.wire[e.g.az[i]] != 0;
        for (auto &x : n)
          if (x.second) printf(", %s %d", x.first.c_str(), x.second);
        puts("");
      }
    }
  } catch (Refuse &r) {
    return printf("refuse: %s\n", r.what()), 1;
  }
}
