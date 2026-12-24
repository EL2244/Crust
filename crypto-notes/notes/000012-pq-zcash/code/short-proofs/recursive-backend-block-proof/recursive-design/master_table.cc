// master-table write DIR out     writes the tables of master_table.h from the circuit files DIR/c.1 to DIR/c.31
// master-table value tables      reads a point of 54 elements (162 words) and writes the value of the table there
// master-table check DIR tables [k]
//     compares the tables with the circuit files, entry by entry, at random points: the values over (matrix, id), and
//     the prover's restrictions. With the block file k, it also compares the two triples of bit matrices.
// master-table time tables n     the time to decide an accumulator
#include "base.h"
#include "field.h"
#include <fstream>
#include <malloc.h>
#include <set>
#include <unistd.h>
#include <sys/random.h>
#define BAD(c)                                                                                                         \
  if (c) throw Reject{"image: " #c};
#include "seal_tables.h"
#include "master_table.h"
typedef vector<u64> Words;
static Words words(string n) {
  ifstream f(n, ios::binary | ios::ate);
  if (!f) printf("no %s\n", n.c_str()), exit(3);
  Words v((size_t(f.tellg()) + 7) / 8);
  f.seekg(0);
  f.read((char *)&v[0], 8 * v.size());
  return v;
}
// Calls f(matrix, row, row shift, entries, count) for every row as it is stored in a circuit file
template <class T> static void rows(const Words &c, T f) {
  const u64 *p = &c[8], e = c[4];
  u64 base[32];
  for (int q = 0; q < 64; q++) {
    u64 n = p[0], z = p[1], j = 0;
    const u64 *end = p + 2;
    p = end + n;
    if (q < 32) base[q] = n << e;
    for (u64 y = 0; y < n; j = end[y++])
      if (end[y] > j) f(q % 32, q < 32 ? y : base[q - 32] + y, q < 32 ? e : 0, p + 4 * j, end[y] - j);
    p += 4 * z;
  }
  if (p != &c[0] + c.size()) puts("length of a circuit file"), exit(3);
}
static vector<int> ids(string d) {
  vector<int> o;
  for (int i = 1; i < 32; i++)
    if (!access((d + "/c." + to_string(i)).c_str(), 0)) o.push_back(i);
  return o;
}

static void write(string d, string out) {
  typedef array<u64, 4> Entry;
  map<tuple<u32, u32, u32, u32, vector<Entry>>, u32> shared; // matrix, row shift, block shift, row, entries -> ids
  for (int id : ids(d)) {
    Words c = words(d + "/c." + to_string(id));
    if (c[4] >= MasterTable::MAXSH) puts("too many copies"), exit(3);
    rows(c, [&](u32 q, u32 y, u32 e, const u64 *p, u64 n) {
      vector<Entry> part[2]; // blocks that the copies share, and blocks that move with the copy
      for (u64 i = 0; i < n; i++, p += 4) {
        bool moves = e && *p >> 8 >= c[5];
        if (moves && *p >> 8 & (1 << e) - 1) puts("a copied block is not aligned"), exit(3);
        part[moves].push_back({moves ? *p >> 8 >> e << 8 | *p & 255 : *p, p[1], p[2], p[3]});
      }
      for (int m = 0; m < 2; m++)
        if (part[m].size()) shared[{q, e, m * e, y, part[m]}] ^= 1u << id;
    });
  }
  map<array<u64, 3>, u32> coef;
  map<Words, u32> form; // -> number of uses, later the index
  typedef map<u32, vector<pair<u32, u32 *>>> Tiles; // tile << 5 | matrix -> (row, form)
  map<array<u32, 5>, Tiles> group;
  long pieces = 0;
  for (auto &[k, mask] : shared) {
    auto &[q, sr, sb, y, e] = k;
    auto unit = [&](size_t i, int j) {
      return i < e.size() && e[i][1 + j] == 1 && !e[i][1 + (j + 1) % 3] && !e[i][1 + (j + 2) % 3];
    };
    map<u32, Words> cut;
    for (size_t i = 0; i < e.size(); i++) {
      u64 x = e[i][0], kind;
      if (unit(i, 0) && unit(i + 1, 1) && unit(i + 2, 2) && e[i + 1][0] == x + 1 && e[i + 2][0] == x + 2 && x % 256 < 254)
        kind = 3, i += 2;
      else if (unit(i, 0) || unit(i, 1) || unit(i, 2))
        kind = unit(i, 1) + 2 * unit(i, 2);
      else
        kind = 4 + coef.emplace(array<u64, 3>{e[i][1], e[i][2], e[i][3]}, coef.size()).first->second;
      cut[x >> 10].push_back(kind << 10 | x & 1023);
    }
    for (auto &[t, f] : cut) {
      sort(f.begin(), f.end());
      group[{mask, sr, sb, y >> 14, t >> 10}][(t & 1023) << 5 | q].push_back({y & 16383, &++form[f]});
      pieces++;
    }
  }
  vector<u8> o;
  auto vi = [&](u64 x) {
    for (; x > 127; x >>= 7) o.push_back(x | 128);
    o.push_back(x);
  };
  vi(coef.size());
  vector<array<u64, 3>> cs(coef.size());
  for (auto &x : coef) cs[x.second] = x.first;
  o.insert(o.end(), (u8 *)cs.data(), (u8 *)(cs.data() + cs.size()));
  vector<pair<const Words, u32> *> order;
  for (auto &x : form) order.push_back(&x);
  stable_sort(order.begin(), order.end(), [](auto a, auto b) { return a->second > b->second; });
  vi(order.size());
  for (size_t i = 0; i < order.size(); i++) {
    vi(order[i]->first.size());
    for (u64 x : order[i]->first) vi(x);
    order[i]->second = i;
  }
  vector<pair<array<u32, 5>, Tiles>> parts; // groups are cut into parts that threads can share
  for (auto &[k, tiles] : group) {
    size_t n = 1 << 30;
    for (auto &x : tiles) {
      if (n > 16384) parts.push_back({k, {}}), n = 0;
      n += x.second.size();
      parts.back().second.insert(x);
    }
  }
  vi(parts.size());
  for (auto &[k, tiles] : parts) {
    for (u32 x : k) vi(x);
    vi(tiles.size());
    long y0 = 0, t0 = 0;
    for (auto &[t, v] : tiles) {
      vi(t - t0);
      t0 = t;
      map<u32, vector<u32>> by; // form -> rows
      for (auto &[y, f] : v) by[*f].push_back(y);
      auto row = [&](long y) {
        long s = y - y0;
        vi(s < 0 ? -2 * s - 1 : 2 * s);
        y0 = y;
      };
      long runs = count_if(by.begin(), by.end(), [](auto &x) { return x.second.size() > 1; });
      vi(by.size() - runs);
      for (auto &[y, f] : v)
        if (by[*f].size() == 1) vi(*f), row(y);
      vi(runs);
      for (auto &[f, r] : by)
        if (r.size() > 1) {
          vi(f);
          vi(r.size());
          for (u32 y : r) row(y);
        }
    }
  }
  ofstream(out, ios::binary).write((char *)&o[0], o.size());
  printf("circuits %zu, rows %zu, pieces %ld, forms %zu, coefficients %zu, groups %zu, bytes %zu\n", ids(d).size(),
         shared.size(), pieces, form.size(), coef.size(), parts.size(), o.size());
}

static bool same(const E3 &a, const E3 &b) { return a.a == b.a && a.b == b.b && a.c == b.c; }
static E3 inner(const EV &a, const EV &b) {
  A3 s;
  for (size_t i = 0; i < a.size(); i++) s.mac(a[i], b[i]);
  return s.red();
}
static int check(MasterTable &M, Cy &triples, string d, const char *blockfile) {
  E3 x[54];
  for (auto &z : x)
    if (getrandom(&z, 24, 0) != 24) exit(9);
  EV er = eq3(x, 19), eb = eq3(x + 19, 17), ew = eq3(x + 36, 8), t = M.values(x), plain(1024);
  for (int id : ids(d)) {
    Words c = words(d + "/c." + to_string(id));
    rows(c, [&](u32 q, u32 y, u32 e, const u64 *p, u64 n) {
      for (u32 k = 0; k < 1u << e; k++) {
        A3 s;
        for (u64 i = 0; i < n; i++) {
          const u64 *z = p + 4 * i;
          s.mac(eb.at((*z >> 8) + (*z >> 8 >= c[5] ? k : 0)) * ew[*z & 255], E3{z[1], z[2], z[3]});
        }
        plain[32 * id + q] ^= s.red() * er.at((y << e) + k);
      }
    });
  }
  int bad = 0;
  for (int i = 32; i < 1024; i++) bad += !same(t[i], plain[i]);
  printf("values over (matrix, id) that differ from the circuit files: %d\n", bad);
  if (blockfile) { // six lists of rows: 16,385 offsets, then the columns (bit << 8 | word); wide rows are transposed
    Words k = words(blockfile);
    size_t o = 0;
    int b = 0;
    for (int q = 0; q < 6; q++, o += 16385 + k[o + 16384]) {
      A3 s;
      for (int y = 0; y < 16384; y++) {
        int r = q < 3 ? y : y % 256 * 64 + y / 256;
        E3 u;
        for (u64 i = k[o + r]; i < k[o + r + 1]; i++) u ^= eb[k[o + 16385 + i] >> 8] * ew[k[o + 16385 + i] & 255];
        s.mac(er[y], u);
      }
      b += !same(s.red(), t[q]);
    }
    printf("bit matrices that differ from the block file: %d\n", b);
    bad += b;
  }
  // each restriction must give, at a fresh point of its own coordinates, the value of the table there
  int at[4] = {0, 19, 36, 44}, b = 0;
  for (int i = 0; i < 3; i++) {
    EV v = i == 0 ? M.over_rows(x) : i == 1 ? M.over_blocks(x) : M.over_words(x);
    for (int j = at[i]; j < at[i + 1]; j++)
      if (getrandom(x + j, 24, 0) != 24) exit(9);
    b += !same(inner(v, eq3(x + at[i], at[i + 1] - at[i])), M.value(x));
  }
  printf("restrictions that differ from the table: %d\n", b);
  return bad + b > 0;
}

int main(int c, char **v) {
  if (c < 3) return 2;
  string op = v[1];
  if (op == "write") return write(v[2], v[3]), 0;
  ifstream f(v[op == "check" ? 3 : 2], ios::binary);
  string s((istreambuf_iterator<char>(f)), {});
  const u8 *p = (u8 *)&s[0], *e = p + s.size();
  Cy triples;
  triples.blocks();
  MasterTable M;
  try {
    M.read(p, e, &triples);
    BAD(p != e)
  } catch (Reject &r) {
    return puts(r.why), 4;
  }
  E3 x[54];
  if (op == "check") return check(M, triples, v[2], c > 4 ? v[4] : 0);
  if (op == "value") {
    for (auto &z : x)
      if (fread(&z, 24, 1, stdin) != 1) return 3;
    E3 y = M.value(x);
    return fwrite(&y, 24, 1, stdout) != 1;
  }
  mallopt(M_MMAP_MAX, 0);
  mallopt(M_TRIM_THRESHOLD, -1);
  omp_set_num_threads(1);
  vector<double> t;
  for (int i = atoi(v[3]); i--;) {
    for (auto &z : x)
      if (getrandom(&z, 24, 0) != 24) exit(9);
    double a = now();
    M.value(x);
    t.push_back(now() - a);
  }
  sort(t.begin(), t.end());
  printf("one value: median %.1f ms, least %.1f ms\n", 1e3 * t[t.size() / 2], 1e3 * t[0]);
}
