// service : resident history service, framed requests on stdin/stdout. Request u8 op, u32 n, n x (u32 len, bytes); reply u8 status (0 ok, 1
// refused, 2 malformed), u32 us, u32 n, parts. argv[1] = tree key P (64 hex digits, byte order) f: w u32 | lo u32 | prev 32 B, words ->
// rec = c 32 | prev 32 | R 128 | w u32 | lo u32 | D u32 (kept under c)   o: c -> rec   d: c (drop) r: c, word -> row = a u64 | leaf 128 |
// 96 (D-1)   c: rec, word, row -> 1 byte: 0 listed, 1 + u absent; status 1 if rec or row is false
// h: c, runs of rows -> statement and child proof (service_child.cpp)
#include "tree.h"
#include <map>
#include <string>
using std::string;
static u64 P[4];
struct Rc {
  u64 c[4], prev[4], R[16];
  u32 w, lo, D;
} __attribute__((packed));
static std::map<string, std::pair<Rc, EpochFile *>> M;
static int chk(const Rc &e, const u64 *g, const string &s, Row &r) {
  u64 t[4], *o = (u64 *)&s[0];
  int D = e.D;
  recd(e.prev, e.R, e.w, e.lo, t);
  if (memcmp(t, e.c, 32) || D < 1 || D > 19 || s.size() != 40 + 96 * D || o[0] >> 2 * D) return -1;
  TC c = {P, D - 1, 0, 12};
  r.a = o[0];
  c.unrec(r.a, 0, vector<u64>(o + 1, o + 5 + 12 * D), r.leaf, r.nd);
  if (!climb(P, D - 1, r, t) || memcmp(t, e.R + 4 * (r.a >> 2 * D - 2), 32)) return -1;
  for (r.i = 0; r.i < 3; r.i++) {
    if (test(g, r)) return 1 + r.i;
    if (!memcmp(g, r.leaf + 4 * r.i + 4, 32)) return 0;
  }
  return -1;
}
extern "C" void tree_key(u64 *p) { memcpy(p, P, 32); }
extern "C" void kids(int D, const u64 *o, u64 *w) {
  static Row r;
  TC c = {P, D - 1, 0, 12};
  c.unrec(o[0], 0, vector<u64>(o + 1, o + 5 + 12 * D), r.leaf, r.nd);
  memcpy(w, r.leaf, 128 * D);
}
int child(const vector<string> &, vector<string> &);
int main(int c, char **a) {
  for (int i = 0; i < 32; i++) sscanf(a[1] + 2 * i, "%2hhx", (char *)P + i);
  for (int op; (op = getchar()) >= 0;) {
    u32 n, l;
    fread(&n, 4, 1, stdin);
    vector<string> p(n), o;
    for (auto &s : p) fread(&l, 4, 1, stdin), s.resize(l), fread(&s[0], 1, l, stdin);
    double t = omp_get_wtime();
    int st = 2;
    static Row r;
    if (op == 'f' && n == 2 && p[0].size() == 40 && p[1].size() % 32 == 0) {
      Rc e;
      memcpy(&e.w, &p[0][0], 8);
      memcpy(e.prev, &p[0][8], 32);
      EpochFile *z = new EpochFile{{P[0], P[1], P[2], P[3]}, e.w};
      long m = p[1].size() / 32;
      z->keep = m > 1e6 ? 2 : 0;
      z->build(m, [&](long i, int k, u64 *b) { memcpy(b, &p[1][32 * i], 32 * k); });
      memcpy(e.R, z->R, 128);
      e.D = z->D;
      recd(e.prev, e.R, e.w, e.lo, e.c);
      auto &q = M[string((char *)e.c, 32)];
      if (q.second) q.second->drop(), delete q.second;
      q = {e, z};
      o = {string((char *)&e, sizeof e)};
      st = 0;
    }
    if ((op == 'o' || op == 'd' || op == 'r' && n == 2 && p[1].size() == 32) && n && !(st = !M.count(p[0]))) {
      auto &q = M[p[0]];
      EpochFile *z = q.second;
      if (op == 'o') o = {string((char *)&q.first, sizeof(Rc))};
      if (op == 'd') z->drop(), delete z, M.erase(p[0]);
      if (op == 'r') {
        z->exact((u64 *)&p[1][0], r);
        string s((char *)&r.a, 136);
        for (int h = 0; h < z->D - 1; h++)
          for (int j = 1; j < 4; j++) s.append((char *)(r.nd[h] + 4 * ((r.a >> 2 * h & 3) ^ j)), 32);
        o = {s};
      }
    }
    if (op == 'c' && n == 3 && p[0].size() == sizeof(Rc) && p[1].size() == 32) {
      int u = chk(*(Rc *)&p[0][0], (u64 *)&p[1][0], p[2], r);
      if (!(st = u < 0)) o = {string(1, u)};
    }
    if (op == 'h') st = child(p, o);
    putchar(st);
    l = (omp_get_wtime() - t) * 1e6;
    fwrite(&l, 4, 1, stdout);
    n = o.size();
    fwrite(&n, 4, 1, stdout);
    for (auto &s : o) l = s.size(), fwrite(&l, 4, 1, stdout), fwrite(&s[0], 1, l, stdout);
    fflush(stdout);
  }
}
