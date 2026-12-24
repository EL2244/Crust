// The slot types behind Theorem 10 (four parties).  usage: slot_types K > types.txt
// A relation is a primitive vector of Z^3, up to sign, whose entries fit with 0 in an interval of length K.
// Place each relation in Z^4 once for each omitted party, and add the all-ones vector.
// The program visits every flat of this family of vectors, up to permuting the parties, and prints
// the types of its four views and whether it contains the all-ones vector.
// A view's type is the set of relations that it satisfies: none (0), all (z), one relation (r a b c),
// or those orthogonal to a direction (d a b c).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef array<int, 3> V3;
typedef array<int, 4> V4;

template <class V> bool primitive(V &v) {  // divides out the content; false for the zero vector
  int g = 0;
  for (int x : v) g = gcd(g, abs(x));
  if (g) for (int &x : v) x /= g;
  return g;
}
template <class V> V canonical(V v) {  // one name for all permutations and both signs
  V w = v;
  for (int &x : w) x = -x;
  sort(v.begin(), v.end()), sort(w.begin(), w.end());
  return min(v, w);
}
template <class V> uint64_t pack(const V &v) {
  uint64_t k = 0;
  for (int x : v) k = k << 16 | (uint16_t)(x + 32768);
  return k;
}
V3 drop(const V4 &v, int h) {
  V3 r;
  for (int i = 0, j = 0; i < 4; i++) if (i != h) r[j++] = v[i];
  return r;
}
V3 cross(const V3 &a, const V3 &b) { return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]}; }
int dot(const V3 &a, const V3 &b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }

int K;
vector<V3> relations;
map<pair<char, V3>, int> ids;
vector<pair<char, V3>> names;
int type(char kind, V3 v = {0, 0, 0}) {
  auto [it, fresh] = ids.insert({{kind, canonical(v)}, (int)names.size()});
  if (fresh) names.push_back(it->first);
  return it->second;
}
bool fits(const V3 &v) { return max({v[0], v[1], v[2], 0}) - min({v[0], v[1], v[2], 0}) <= K; }
unordered_map<uint64_t, int> cache;
int orthogonal_to(V3 d) {  // the type of the relations orthogonal to d
  if (!primitive(d)) return type('z');
  d = canonical(d);
  auto it = cache.find(pack(d));
  if (it != cache.end()) return it->second;
  int n = 0;
  V3 first;
  for (auto &r : relations) if (!dot(r, d) && !n++) first = r;
  return cache[pack(d)] = n == 0 ? type('0') : n == 1 ? type('r', first) : type('d', d);
}
set<array<int, 5>> slots;
void emit(V4 t, bool ones) {
  sort(t.begin(), t.end());
  slots.insert({t[0], t[1], t[2], t[3], ones});
}

int main(int, char **argv) {
  K = atoi(argv[1]);
  type('0'), type('z');
  for (int a = -K; a <= K; a++) for (int b = -K; b <= K; b++) for (int c = -K; c <= K; c++) {
    V3 v{a, b, c}, w = v;
    if (fits(v) && primitive(w) && w == v && v > V3{0, 0, 0}) relations.push_back(v);
  }
  set<V4> all{{1, 1, 1, 1}};
  for (auto &r : relations) for (int h = 0; h < 4; h++) {
    V4 v;
    for (int i = 0, j = 0; i < 4; i++) v[i] = i == h ? 0 : r[j++];
    all.insert(v);
  }
  vector<V4> vs(all.begin(), all.end()), firsts;  // every flat has a permuted copy through one of firsts
  set<V4> seen;
  long longest = 0;
  for (auto &v : vs) {
    if (seen.insert(canonical(v)).second) firsts.push_back(v);
    longest = max(longest, inner_product(v.begin(), v.end(), v.begin(), 0L));
  }
  emit({0, 0, 0, 0}, false);  // rank 0
  emit({1, 1, 1, 1}, true);   // rank 4, the zero slot
  unordered_set<uint64_t> normals;
  for (auto &u : firsts) {
    V4 t;
    for (int h = 0; h < 4; h++) t[h] = u[h] ? 0 : type('r', drop(u, h));
    emit(t, u == V4{1, 1, 1, 1});  // rank 1
    for (size_t i = 0; i < vs.size(); i++) {
      const V4 &v = vs[i];
      if (v == u) continue;
      int m[4][4];
      for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) m[a][b] = u[a] * v[b] - u[b] * v[a];
      auto normal = [&](const V4 &w) {  // orthogonal to u, v and w; zero when they are dependent
        return V4{w[1] * m[2][3] - w[2] * m[1][3] + w[3] * m[1][2], -w[0] * m[2][3] + w[2] * m[0][3] - w[3] * m[0][2],
                  w[0] * m[1][3] - w[1] * m[0][3] + w[3] * m[0][1], -w[0] * m[1][2] + w[1] * m[0][2] - w[2] * m[0][1]};
      };
      for (int h = 0; h < 4; h++) {  // rank 2: the section x_h = 0 of the plane is the plane itself or a line
        if (!u[h] && !v[h]) { t[h] = orthogonal_to(cross(drop(u, h), drop(v, h))); continue; }
        V3 r = drop({m[h][0], m[h][1], m[h][2], m[h][3]}, h);
        primitive(r);
        t[h] = fits(r) ? type('r', r) : 0;
      }
      emit(t, normal({1, 1, 1, 1}) == V4{0, 0, 0, 0});
      for (size_t j = i + 1; j < vs.size(); j++) {  // rank 3
        V4 c = normal(vs[j]);
        if (!primitive(c)) continue;
        c = canonical(c);
        if (!normals.insert(pack(c)).second) continue;
        for (int h = 0; h < 4; h++) t[h] = orthogonal_to(drop(c, h));
        emit(t, c[0] + c[1] + c[2] + c[3] == 0);
      }
    }
  }
  printf("%d %zu %zu %ld %zu %zu %zu\n", K, relations.size(), vs.size(), longest, normals.size(), names.size(), slots.size());
  for (auto &[k, v] : names) printf("%c %d %d %d\n", k, v[0], v[1], v[2]);
  for (auto &s : slots) printf("%d %d %d %d %d\n", s[0], s[1], s[2], s[3], s[4]);
}
