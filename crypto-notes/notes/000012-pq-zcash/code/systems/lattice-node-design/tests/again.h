// This program again, in a new process.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unistd.h>

static FILE* again(const std::string& args) {
  // safe: the callers pass numbers and fixed words
  FILE* f = popen(("/proc/" + std::to_string(getpid()) + "/exe " + args).c_str(), "r");
  if (!f) abort();
  return f;
}
