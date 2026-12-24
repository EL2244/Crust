// judged.h: judged(f) gives a verifier's verdict f(). Tests take their verdicts through it, so that mutants.py sees which of the verifier's tests they need.
#pragma once
#include <sys/mman.h>
#include <cstring>
/// A copy of n bytes that ends at a page that cannot be read.
struct Fenced {
  size_t room; unsigned char *m, *p;
  Fenced(const void* s, size_t n) : room((n + 4095) / 4096 * 4096), m((unsigned char*)mmap(0, room + 4096, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0)), p(m + room - n) { mprotect(m + room, 4096, 0); memcpy(p, s, n); }
  ~Fenced() { munmap(m, room + 4096); }
};
#ifndef MUTANTS
template <class Fn> bool judged(Fn f) { return f(); }
#else
#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>
#include <cstdlib>
#include <set>
#include <string>
namespace seal { extern int threads; }
namespace mutant {
inline bool judging; inline int off; inline std::set<int> tried, turned;
inline std::string mark(int n) { return std::string(getenv("MUTANTS")) + "/" + std::to_string(n); }
/// Test n has failed. A child process goes on as if it had passed, and the parent notes whether the child then accepts, crashes or hangs.
inline bool passes(int n) {
  if (off || !judging) return off == n;
  if (!tried.insert(n).second || !access(mark(n).c_str(), F_OK)) return false;
  pid_t p = fork(); int s;
  if (!p) { off = n; close(1); close(2); alarm(60); return true; }
  waitpid(p, &s, 0); if (s) turned.insert(n);
  return false;
}
}
template <class Fn> bool judged(Fn f) {
  using namespace mutant;
  int t = seal::threads; seal::threads = 1; judging = true; tried.clear(); turned.clear();
  bool ok = f();
  if (off) _exit(ok);
  judging = false; seal::threads = t;
  if (!ok) for (int n : turned) close(open(mark(n).c_str(), O_CREAT | O_WRONLY, 0644));
  return ok;
}
#endif
