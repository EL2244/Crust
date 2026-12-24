// The gadgets' language, compiled to a program of proof-node (include after builder.h and node_verifier.h).
#define NATIVE 0
#define IN(x) in()
static L fld(const L &x, int from, int n, int to = 0) {
  static map<array<int, 3>, u32> m;
  if (!from && !to && n == 128) return x;
  auto k = array<int, 3>{from, n, to};
  if (!m.count(k)) m[k] = mid([&](int i) { return i >= from && i < from + n ? (u128)1 << i - from + to : 0; });
  return ap(x, m[k]);
}
struct Lin {
  u32 id;
  void set(function<u128(int)> f) { id = mid(f); }
  L operator()(const L &x) const { return ap(x, id); }
};
