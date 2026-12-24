// test_code lanes k n t : the transform against direct evaluation, an opening against Reader::columns, and times; with no argument, the digest of one call
#include <chrono>
#include <cstdio>
#include <random>
#include "code.h"
using namespace block;
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
int main(int c, char** a) {
  if (c == 1) { u64 w[16], o[4]; for (int i = 0; i < 128; i++) ((u8*)w)[i] = i; blake2b<u64, 4>(w, o); for (int i = 0; i < 32; i++) printf("%02x", ((u8*)o)[i]); return 0; }
  if (c < 5 || atol(a[1]) < 1 || atol(a[2]) < 1 || atol(a[3]) < 2 || atol(a[4]) < 2) return fputs("usage: test_code lanes k n t\n", stderr), 2;
  size_t lanes = atol(a[1]), k = atol(a[2]), n = atol(a[3]), t = atol(a[4]); std::mt19937_64 g(1);
  if (c > 5) threads = atoi(a[5]);
  int W = groupWidth(lanes); size_t size = (lanes + W - 1) / W * W * 4; Buffer m(size * k);
  for (size_t i = 0; i < size * k; i += 8) *(u64*)(m.p + i) = g();
  Code code(1, m.p, lanes, k, n); Digest sid{7}; Writer w(sid);
  double t0 = now(); code.encode([](u64, int, const u8*) {}); double t1 = now(); Digest root = code.commit(w); double t2 = now();
  w.root(root, 1, lg(n)); w.round(4, 1); std::vector<u32> q(t); for (auto& x : q) x = g() % n; q[0] = n - 1;
  auto cols = code.open(w, q); double t3 = now(); Bytes p = w.finish(); int bad = 0;
  for (size_t j = 0; j < 2; j++) for (size_t i : {size_t(0), lanes - 1}) {
    Vec X = Xt(om(q[j]), 1, lg(k)); F s; Bytes z(4 * lanes);
    for (size_t u = 0; u < k; u++) { code.pack(z.data(), m.p + u * size); s += X[u] * tf(F(Code::element(z.data(), lanes, i), 0)); }
    bad += s != tf(F(Code::element(cols[j].data(), lanes, i), 0));
  }
  try { Reader r(sid, p.data(), p.size()); r.root(1, lg(n)); r.round(4, 1); r.columns(0, 1, 4 * lanes, n, q); r.finish(); } catch (Refused&) { bad++; }
  printf("lanes %zu k %zu n %zu: faults %d, opening %zu bytes\n", lanes, k, n, bad, p.size());
  fprintf(stderr, "encode %.3f s (%.1f ns a column), commit %.3f s (%.1f ns), open %.3f s\n", t1 - t0, (t1 - t0) / n * 1e9, t2 - t1, (t2 - t1) / n * 1e9, t3 - t2);
  return bad;
}
