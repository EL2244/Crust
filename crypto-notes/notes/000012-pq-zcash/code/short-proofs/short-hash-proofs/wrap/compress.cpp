// compress.cpp: Compress, the layer of Section 3.3 of the page on terminals over the front end of Theorem C2.
//   compress p program shape records offset index out
//   compress v program shape public proof [runs]
//   compress c shape                                      whether the layer's loader accepts the shape
//   compress t program shape records offset index flips   bit flips and cheating provers (test build)
// The shape is a file in the format of ../../recursive-backend-block-proof/shapes, with one layer. Its first line may
// have stage1=1 (products in stage 1) or units=2^l (the unit option).
#include "files.h"
#include "front.h"
#include "sponge.h"
#include "layer.h"
extern "C" { // the terminal's loaders of other programs, which Compress never calls
void *nx_open(const u8 *, const u8 *, const u8 *, u32 *, void *) { abort(); }
int nt_open(const u32 *, const u8 *, const u8 *, const u8 *, u32 *) { abort(); }
}

// The table is a string of bits. It starts with whole lanes of families of calls whose weights differ only in the
// factor eq(r, i): entry q of a family is bit q / size of its member q mod size. The other bits follow lane by lane.
struct Places {
  struct Family {
    size_t first, size, call, stride, count; // members call + i stride + p, for i < size, and count values of p
    vector<int> lanes;
  };
  vector<Family> family;
  vector<size_t> first; // of each lane's bits outside the families, or none
  size_t bits = 0;
  static const size_t none = ~size_t(0);
  Places(const wrap::Layout &L, int kappa) : first(L.dropped.size()) {
    auto add = [&](size_t size, size_t call, size_t stride, size_t count) {
      family.push_back({bits, size, call, stride, count});
      for (int j = 0; j < L.lanes; j++) {
        u64 m = (L.unit || L.opt.first_stage) && (j < wrap::W1 || j >= wrap::Z0); // these lanes may have late weights
        for (size_t i = 0; i < size * count; i++) m |= L.dropped[(call + i / count * stride + i % count) * L.lanes + j];
        if (!m) family.back().lanes.push_back(j);
        for (size_t i = 0; i < size * count && !m; i++) first[(call + i / count * stride + i % count) * L.lanes + j] = none;
      }
      bits = (bits + 64 * family.back().lanes.size() * size * count + kappa - 1) / kappa * kappa;
    };
    if (L.unit) add(1 << L.l, 0, L.unit, L.N >> L.l);
    for (int c = 0, size = kappa; !L.unit && size > 15; size--)
      for (; kappa % size == 0 && c + size <= L.N; c += size) add(size, c, 1, 1);
    for (size_t i = 0; i < first.size(); i++)
      if (first[i] != none) first[i] = bits, bits += __builtin_popcountll(~L.dropped[i]);
  }
};
struct Wrapped : Circ, wrap::Channel {
  const wrap::Layout &L;
  const Places &at;
  const wrap::Machine &pub;
  const wrap::Witness *wit;
  Layer *layer = nullptr;
  wrap::EndClaim end;
  vector<F> eq;
  size_t period;
  long element = 0, wrong_element = -1;
  Wrapped(const wrap::Layout &L, const Places &at, const wrap::Machine &pub, const wrap::Witness *wit)
      : L(L), at(at), pub(pub), wit(wit), period(max(L.unit, 1)) {
    prover = wit, W = at.bits, J = wrap::LAG - 2, desc = "wrapped program"; // the layer's unused challenge tau is a seventh empty call
    if (!wit) return;
    w.assign(W / 64 + 8, 0);
    for (size_t i = 0; i < at.first.size(); i++)
      if (size_t p = at.first[i]; p != at.none) {
        u64 b = _pext_u64(wit->row[i], ~L.dropped[i]), s = p % 64;
        w[p / 64] |= b << s, w[p / 64 + 1] |= s ? b >> (64 - s) : 0;
      }
    members([&](size_t q, size_t c, int bit) { w[q / 64] |= (wit->row[c * L.lanes + bit / 64] >> bit % 64 & 1) << q % 64; });
  }
  template <class S> void members(S f) const { // f(place, call, bit of its row)
    for (auto &y : at.family)
      for (size_t p = 0, q = y.first; p < y.count; p++)
        for (int j : y.lanes)
          for (int b = 64 * j; b < 64 * j + 64; b++)
            for (size_t i = 0; i < y.size; i++) f(q++, y.call + i * y.stride + p, b);
  }
  vector<F> round(F *m, int n, int mark, int want) override {
    if (wrong_element >= element && wrong_element < element + n) m[wrong_element - element] ^= 1;
    element += n;
    if (n) memcpy(m, layer->post("front", *f, vector<F>(m, m + n)).e.data(), 16 * n);
    Xof x = layer->chal("front", *f, mark);
    vector<F> o(want);
    for (F &a : o) a = f->rnd(x);
    return o;
  }
  vector<F> expand(int mark, int want) override { return round(nullptr, 0, mark, want); }
  F top(Xof &, const GF &k) override {
    f = &k, J = 0;
    end = L.unit ? wrap::front_in_units(L, pub, wit, *this) : wrap::front(L, pub, wit, *this, false);
    eq = wrap::eq_table(end.r.data(), end.r.size());
    return end.v;
  }
  template <class S> void loose(S sink) { // the weights of the bits outside the families, call by call
    vector<u32> late(end.lanes.size() ? at.first.size() : 0, NOL);
    for (size_t i = 0; i < end.lanes.size(); i++) late[end.lanes[i]] = i;
#pragma omp parallel
    {
      UV<F> o(64 * L.lanes + 8);
#pragma omp for
      for (size_t c = 0; c < L.padded(); c++) {
        size_t n = 0, from = 0;
        for (size_t i = c * L.lanes; i < (c + 1) * L.lanes; i++) {
          u64 keep = ~L.dropped[i];
          if (!keep || at.first[i] == at.none) continue;
          if (!n) from = at.first[i];
          alignas(64) F t[64];
          F *p = ~keep ? t : &o[n];
          const F *u = &end.U[64 * (i % (period * L.lanes))];
          bool more = late.size() && ~late[i];
          for (int z = 0; z < 64; z += 4) {
            Z x = wrap::mul4(wrap::splat(eq[c / period]), wrap::load4(u + z));
            wrap::store4(p + z, more ? x ^ wrap::load4(&end.late[64 * late[i] + z]) : x);
          }
          if (p != t) n += 64;
          for (; p == t && keep; keep &= keep - 1) o[n++] = t[__builtin_ctzll(keep)];
        }
        sink(&o[0], from, n);
      }
    }
  }
  F *flat() override {
    if (!a) a = amalloc<F>(W + 256);
    memset(a, 0, 16 * W + 4096);
    loose([&](const F *p, size_t from, size_t n) { memcpy(a + from, p, 16 * n); });
    members([&](size_t q, size_t c, int bit) { a[q] = wrap::mul(eq[c / period], end.U[64 * (c % period) * L.lanes + bit]); });
    return a;
  }
  F fused(vector<And> &, const Sink &k) override { return loose(k), 0; }
  // In a family, the part of a symbol's weight that comes from one bit of the row is a linear map of U at that bit.
  void symbols(const Map &ph, const GF &K, vector<F> &out) override {
    size_t kappa = K.s;
    for (auto &y : at.family) {
      size_t phases = kappa / __gcd(kappa, y.size), per = 64 * y.lanes.size(), n = per * y.count;
      UV<F> base(128 * y.size + 8), u(n / phases + 16), t(u.size());
      for (size_t i = 0; i < y.size; i++) {
        alignas(64) F e[136];
        tpow(*f, eq[(y.call + i * y.stride) / period], e, 128), ph.many(e, e, 128);
        for (int k = 0; k < 128; k++) base[k * y.size + i] = e[k];
      }
      for (size_t phase = 0; phase < phases; phase++) {
        size_t from = phase * y.size % kappa, cut = min(y.size, kappa - from), m = 0;
        for (size_t b = phase; b < n; b += phases) u[m++] = end.U[64 * (L.lanes * (b / per) + y.lanes[b % per / 64]) + b % 64];
        for (int part = 0; part < 1 + (cut < y.size); part++) {
          F image[128];
          for (int k = 0; k < 128; k++)
            image[k] = part ? K.dot(&base[k * y.size + cut], &K.bsS[0], y.size - cut) : K.dot(&base[k * y.size], &K.bsS[from], cut);
          wrap::WideMap map(image);
          map(&u[0], &t[0], (m + 7) & ~7);
          for (size_t i = 0; i < m; i++) out[(y.first + (phase + i * phases) * y.size) / kappa + part] ^= t[i];
        }
      }
    }
  }
  static inline F *a = nullptr;
  size_t ny(int) override { abort(); }
  F pre(int) override { abort(); }
  void yu(int, u64 *, F *) override { abort(); }
  F pull(int, const And &) override { abort(); }
  F truth() override { return wrap::end_value(L, *wit, end); }
};

struct Format {
  Params p;
  wrap::Layout L;
  Places at;
  wrap::Machine pub;
  u32 digest[8];
  Format(const string &program, const string &shape)
      : p(shape), L(wrap::read_program(program), wrap::read_exports(program), {1, 1, -1, p.g.I("stage1", 0) != 0, p.g.I("units", 0) ? wrap::ceil_log2(p.g.I("units")) : -1}),
        at(L, p.ly.at(0).I("L") * p.ly[0].I("D")), pub(L.base) {
    BAD(p.ly.size() != 1 || p.ly[0].I("s") != 128 || p.ly[0].I("L") * p.ly[0].I("D") < 115 && !TY)
    p.er = certify(p);
    auto w = L.serialize();
    w.insert(w.end(), shape.begin(), shape.end());
    Chan c;
    u64 n = 8 * w.size();
    gtree(7, (u8 *)&w[0], n, c.st), c.one(8, &n, 8), memcpy(digest, c.st, 32);
  }
};
static map<string, double> times;
static const char *why;
// wit is null for the verifier
static bool run(Format &f, const wrap::Witness *wit, const u64 *x, vector<u8> &proof, Cheat ct = Cheat(), long skip = -1, long element = -1) {
  Chan ch;
  ch.P = wit, ch.lam = TY ? -9999 : f.p.g.I("lam"), ch.V = f.p.g.I("V"), ch.skip = skip;
  try {
    if (!wit) ch.in.b = proof, ch.in.n = 8 * proof.size();
    vector<u64> sent, head(x, x + f.L.g.npub);
    int s = ch.slot("exports");
    for (auto &e : f.L.exports) {
      int n = __builtin_popcountll(e.mask);
      if (wit) ch.seg[s].d.put(_pext_u64(wit->m.lane[e.lane], e.mask), n);
      sent.push_back(wit ? wit->m.lane[e.lane] & e.mask : _pdep_u64(ch.in.get(n), e.mask));
    }
    wrap::Machine &pub = f.pub;
    if (!f.L.evaluate(pub, x, sent.data())) throw Reject{"a public constraint is false"};
    head.insert(head.end(), sent.begin(), sent.end());
    for (u64 a : f.L.generated(pub)) head.push_back(a);
    head.resize((head.size() + 3) / 4 * 4);
    u8 salt[32] = {};
    GL = 0, ch.start(f.digest, (u8 *)&head[0], 8 * head.size(), 0, salt);
    Wrapped c(f.L, f.at, pub, wit);
    Layer layer(ch, f.p, 0, c, ct, times);
    c.layer = &layer, c.wrong_element = element;
    layer.run();
    auto r = ch.finish();
    if (wit) proof = r;
    times["grinding"] += ch.tgrind;
    if (wit && getenv("VERBOSE")) {
      map<string, size_t> b;
      double worst = -999;
      for (auto &s : ch.seg) b[s.lab] += s.d.n;
      for (auto &s : b) printf("  %s %.0f B\n", s.first.c_str(), s.second / 8.);
      for (auto &r : ch.log) worst = max(worst, r.lgerr + (r.thr ? log2(r.thr) - 64 : 0));
      printf("  %zu rounds, worst error 2^%.2f, ground 2^%.1f; bits %zu\n", ch.log.size(), worst, log2(ch.cgrind), c.W);
    }
  } catch (Reject &r) {
    return why = r.why, false;
  } catch (wrap::Refuse &r) {
    static string s;
    return why = (s = r.what()).c_str(), false;
  }
  return true;
}
int main(int c, char **a) {
  wrap::keep_memory();
  try {
    if (c == 3 && *a[1] == 'c') {
      auto text = wrap::read_file(a[2]);
      return certify(Params(string(text.begin(), text.end()))), 0;
    }
    if (c < 6 || (*a[1] == 'v' ? c > 6 && atoi(a[6]) < 1 : c < 8)) return fputs("usage: see the first lines of compress.cpp\n", stderr), 2;
    double t0 = now();
    auto text = wrap::read_file(a[3]);
    Format f(a[2], string(text.begin(), text.end()));
    double load = now() - t0;
    if (*a[1] == 'v') {
      auto x = wrap::read_public(a[4], f.L.g), p = wrap::read_file(a[5]);
      vector<double> t;
      for (int i = 0; i < (c > 6 ? atoi(a[6]) : 1); i++, t.push_back(now() - t0))
        if (t0 = now(), times.clear(), !run(f, nullptr, (u64 *)x.data(), p)) return printf("refuse: %s\n", why), 1;
      sort(t.begin(), t.end());
      printf("accept; load %.0f ms, check %.2f ms\n", 1e3 * load, 1e3 * t[t.size() / 2]);
      for (auto &e : times)
        if (getenv("VERBOSE")) printf("  %s %.2f ms\n", e.first.c_str(), 1e3 * e.second);
      return 0;
    }
    auto b = wrap::read_file(a[4]);
    const u8 *rec = wrap::record_at(b, f.L.g, atol(a[5]), atol(a[6]));
    const u64 *x = (const u64 *)rec;
    double cpu = wrap::cpu_seconds();
    t0 = now();
    wrap::Witness w(f.L);
    if (w.m.run(rec)) return puts("refuse: the inner proof is not accepted"), 1;
    w.fill(f.L);
    vector<u8> p;
    if (!run(f, &w, x, p)) return printf("refuse: %s\n", why), 1;
    auto tm = times;
    if (!run(f, nullptr, x, p)) return printf("the prover's own check failed: %s\n", why), 1;
    if (*a[1] == 'p') {
      printf("calls %d, extra lanes %d; proof %zu B; %.3f s, %.3f core-s\n", f.L.N, f.L.Z, p.size(), now() - t0, wrap::cpu_seconds() - cpu);
      for (auto &e : tm)
        if (getenv("VERBOSE") && e.second > .002) printf("  %s %.0f ms\n", e.first.c_str(), 1e3 * e.second);
      wrap::write_file(a[7], p), wrap::write_file(a[7] + string(".x"), vector<u8>(rec, rec + 8 * f.L.g.npub));
    }
#ifdef HOOKS
    if (*a[1] == 't') {
      int n = atoi(a[7]), ok = 0, m = 6;
      for (int i = 0; i < n; i++) {
        size_t at = (i * p.size() * 8 + rand() % (p.size() * 8)) / n;
        p[at / 8] ^= 1 << at % 8, ok += run(f, nullptr, x, p), p[at / 8] ^= 1 << at % 8;
      }
      printf("flipped bits: accepted %d of %d\n", ok, n);
      auto trial = [&](const char *name, auto make) {
        int made = 0, ok = 0;
        for (int i = 0; i < m; i++)
          if (vector<u8> q; make(i, q)) made++, ok += run(f, nullptr, x, q);
        printf("%s: accepted %d of %d\n", name, ok, made);
      };
      auto with_bit = [&](int from, int to, int mode) { // a false table; with mode 99 the prover carries its error through the fold
        return [&, from, to, mode](int i, vector<u8> &q) {
          size_t at;
          u64 bit;
          do at = rand() % f.L.padded() * f.L.lanes + from + rand() % (to - from), bit = 1ull << rand() % 64 & ~f.L.dropped[at];
          while (!bit);
          Cheat ct;
          ct.mode = mode, ct.s = i, w.row[at] ^= bit;
          bool r = run(f, &w, x, q, ct);
          return w.row[at] ^= bit, r;
        };
      };
      trial("false input", with_bit(0, 25, 0)), trial("false inner state", with_bit(25, 75, 0));
      trial("false hint or copy", with_bit(75, 77, 0)), trial("false inner state, fold adjusted", with_bit(25, 75, 99));
      trial("false message", [&](int i, vector<u8> &q) { return run(f, &w, x, q, Cheat(), -1, 41 * i + 3); });
      trial("no grinding", [&](int i, vector<u8> &q) { return run(f, &w, x, q, Cheat(), i ? 23 * i : 1); });
      vector<u64> y(x, x + f.L.g.npub);
      y[0] ^= 1, printf("another statement: accepted %d of 1\n", run(f, nullptr, &y[0], p));
    }
#endif
  } catch (Reject &r) {
    return printf("refuse: %s\n", r.why), 1;
  } catch (wrap::Refuse &r) {
    return printf("refuse: %s\n", r.what()), 1;
  }
}
