// check-seal-key prog.bp offset dumpdir spec tail out: writes the preimage of the key (shapes, dumped rows, the block
// circuits of seal_tables.h made explicit) and BLAKE3(tag); tests the table values of seal_tables.h against the dumped
// entries at random points
#include "base.h"
#include "field.h"
#include <random>
#include <set>
#include <fstream>
#include <sstream>
#define BAD(c)                                                                                                         \
  if (c) throw Reject{"image: " #c};
#include "seal_tables.h"
typedef vector<u64> VW;
static VW rd(string n) {
  ifstream f(n, ios::binary);
  string s((istreambuf_iterator<char>(f)), {});
  s.resize(s.size() + 7 & -8);
  return VW((u64 *)&s[0], (u64 *)(&s[0] + s.size()));
}
static void h3(const u8 *p, size_t n, u64 c, int r, u32 *o) {
  u32 m[32] = {};
  if (n > 1024) {
    size_t h = 1024;
    while (2 * h < n) h *= 2;
    h3(p, h, c, 0, m);
    h3(p + h, n - h, c + h / 1024, 0, m + 8);
    return b3c(IV, m, 0, 64, 4 | r, o);
  }
  memcpy(o, IV, 32);
  for (size_t i = 0; i < n; i += 64) {
    size_t l = min<size_t>(64, n - i);
    memset(m, 0, 64);
    memcpy(m, p + i, l);
    b3c(o, m, c, l, !i | (i + l == n) * (2 | r), o);
  }
}
static void hs(VW &o, const VW &v) {
  u64 h[8];
  h3((u8 *)&v[0], 8 * v.size(), 0, 8, (u32 *)h);
  o.insert(o.end(), h, h + 4);
}
int main(int c, char **v) {
  if (c == 2) {
    ifstream f(v[1], ios::ate);
    u32 h[16];
    h3((u8 *)&rd(v[1])[0], f.tellg(), 0, 8, h);
    for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)h)[i]);
    return 0;
  }
  VW b = rd(v[1]), W{1}, nar;
  ifstream g0(v[1], ios::ate);
  Cy y((u8 *)&b[0] + atol(v[2]), (u8 *)&b[0] + g0.tellg(), (u32 *)&b[8], (u8 *)&b[15]);
  u32 k[16] = {}, z[16] = {};
  strcpy((char *)k, "pq shielded testagg");
  b3c(IV, k, 0, 19, 43, k);
  b3c(k, z, 0, 0, 75, k);
  W.insert(W.end(), (u64 *)k, (u64 *)k + 4);
  E3 p[34], wv[3];
  FILE *ur = fopen("/dev/urandom", "rb");
  auto g = [&] {
    uint64_t x;
    if (fread(&x, 8, 1, ur) != 1) exit(9);
    return x;
  };
  for (auto &x : p) x = {g(), g(), g()};
  EV er = eq3(p, 14), ec = eq3(p + 14, 20);
  vector<VW> r(3 << 14);
  for (int x = 0; x < 256; x++) {
    VW n(16385 + y.op.size() / 2), t(3 << 14);
    for (int i = 0; i < 64; i++) n[1 + 256 * i + x] = 1ULL << i;
    for (size_t i = 0; i < y.op.size(); i += 2) n[16385 + i / 2] = n[y.op[i]] ^ n[y.op[i + 1]];
    for (int i = 0; i < 3 << 14; i++) {
      t[i] = n[y.row[3 + i / 16384][(i & 63) << 8 | i % 16384 >> 6]];
      E3 s;
      for (u64 l = t[i]; l; l &= l - 1) s ^= ec[__builtin_ctzll(l) << 8 | x];
      wv[i >> 14] ^= s * er[(i & 63) << 8 | i % 16384 >> 6];
      for (u64 l = n[y.row[i >> 14][i % 16384]]; l; l &= l - 1) r[i].push_back(__builtin_ctzll(l) << 8 | x);
      if (x > 199 && (t[i] || r[i].size() && r[i].back() % 256 == x)) return 3;
    }
    if (x < 200) hs(W, t);
  }
  for (u64 x : rd(v[5])) W.push_back(x);
  for (int q = 0; q < 3; q++) {
    u64 s = 0;
    nar.push_back(0);
    for (int i = 0; i < 16384; i++) nar.push_back(s += r[q << 14 | i].size());
    for (int i = 0; i < 16384; i++) {
      auto &a = r[q << 14 | i];
      sort(a.begin(), a.end());
      nar.insert(nar.end(), a.begin(), a.end());
    }
  }
  EV T = y.vals(p);
  u32 ids = 1;
  ifstream f(v[4]);
  for (string l, n; getline(f, l);) {
    istringstream i(l);
    i >> n;
    VW e, a;
    for (u64 x; i >> x;) e.push_back(x);
    a = rd(string(v[3]) + "/c." + to_string(e[0]));
    VW s(e.begin() + 5, e.end());
    s.insert(s.end(), &a[4], &a[6]);
    u64 *t = &a[8], bs[32];
    bool in = !(e[0] >> y.ib);
    for (int q = 0; q < 64; q++) {
      u64 n = t[0], *o = t + 2, j = 0, K = q < 32 ? 1 << a[4] : 1;
      s.push_back(n);
      s.insert(s.end(), o, o + n + 4 * t[1]);
      t = o + n;
      if (q < 32) bs[q] = n * K;
      A3 m;
      for (u64 w = 0; w < n; w++) {
        for (; j < o[w]; j++, t += 4) {
          for (u64 u = 0; u < K && in; u++)
            m.mac(er.at(q < 32 ? w * K + u : bs[q - 32] + w) * ec.at(*t + (*t >> 8 >= a[5] ? 256 * u : 0)),
                  E3{t[1], t[2], t[3]});
        }
      }
      if (in && j) {
        if (~y.um[e[0]] >> q % 32 & 1) return 4;
        T[y.at[32 * e[0] + q % 32]] ^= m.red();
      }
    }
    if (in) ids |= 1u << e[0];
    s.insert(s.end(), nar.begin(), nar.end());
    W.insert(W.end(), &e[0], &e[5]);
    hs(W, s);
  }
  for (int i = 0; i < 32; i++)
    if (!y.um[i] != !(ids >> i & 1)) return 5;
  for (u32 i = 6; i < y.nt; i++)
    if (T[i].a | T[i].b | T[i].c) return 6;
  for (int q = 0; q < 3; q++) {
    A3 m;
    for (int i = 0; i < 16384; i++)
      for (u64 x : r[q << 14 | i]) m.mac(er[i], ec[x]);
    E3 d = m.red() ^ T[q], e = wv[q] ^ T[3 + q];
    if (d.a | d.b | d.c | e.a | e.b | e.c) return 7;
  }
  hs(W, VW(&b[12], &b[20]));
  ofstream(v[6], ios::binary).write((char *)&W[0], 8 * W.size());
  puts("tables equal");
}
