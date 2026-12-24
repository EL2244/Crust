// files.h: files, clocks and switches for the command lines
#pragma once
#include <malloc.h>
#include <sys/resource.h>
#include <chrono>
#include <fstream>
#include <iterator>
#include "loader.h"

namespace wrap {
static inline vector<u8> read_file(const std::string &n) {
  std::ifstream f(n, std::ios::binary);
  if (!f) throw Refuse("cannot read " + n);
  return vector<u8>((std::istreambuf_iterator<char>(f)), {});
}
static inline void write_file(const std::string &n, const vector<u8> &b) {
  if (!std::ofstream(n, std::ios::binary).write((const char *)b.data(), b.size()).flush()) throw Refuse("cannot write " + n);
}
static inline Program read_program(const std::string &n) {
  Program g;
  if (!g.read(read_file(n))) throw Refuse("malformed program file");
  return g;
}
static inline vector<Export> read_exports(const std::string &n) { // none if there is no such file
  vector<Export> e;
  std::ifstream f(n + ".exports");
  for (u64 a, b; f && !(f >> std::ws).eof(); e.push_back({u32(a), b}))
    if (!(f >> std::dec >> a >> std::hex >> b) || a >> 32) throw Refuse("malformed exports file");
  return e;
}
// the record of g at offset + index * (its length) in the bytes of a file
static inline const u8 *record_at(const vector<u8> &b, const Prog &g, long offset, long index) {
  if (offset < 0 || index < 0 || index >> 31 || size_t(offset) > b.size() || g.rec * size_t(index + 1) > b.size() - offset) throw Refuse("no such record");
  return b.data() + offset + g.rec * size_t(index);
}
static inline vector<u8> read_public(const std::string &n, const Prog &g) {
  auto x = read_file(n);
  if (x.size() != 8 * size_t(g.npub)) throw Refuse("wrong number of public words");
  return x;
}
static inline void write_exports(const std::string &n, const vector<Export> &e) {
  std::ofstream f(n + ".exports");
  for (auto &x : e) f << std::dec << x.lane << ' ' << std::hex << x.mask << '\n';
  if (!f.flush()) throw Refuse("cannot write " + n + ".exports");
}
static inline double seconds() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static inline double cpu_seconds() {
  rusage r;
  getrusage(RUSAGE_SELF, &r);
  return r.ru_utime.tv_sec + r.ru_stime.tv_sec + 1e-6 * (r.ru_utime.tv_usec + r.ru_stime.tv_usec);
}
static inline void keep_memory() { mallopt(M_MMAP_MAX, 0), mallopt(M_TRIM_THRESHOLD, -1); }
static inline bool test_switch(const char *n) { // only in test builds
#ifdef HOOKS
  return getenv(n);
#else
  return false;
#endif
}
} // namespace wrap
