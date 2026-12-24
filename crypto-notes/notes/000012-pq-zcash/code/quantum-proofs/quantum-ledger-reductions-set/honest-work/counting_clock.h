// counting_clock.h: makes a program's steady clock read an operation counter, so that its "seconds" are 10^9 words, or gates if GATES is set
#ifdef __cplusplus
#include <chrono>
#include <condition_variable>
#include <cstdlib>
#include <mutex>
#include <thread>
#include "counters.h"
namespace std::chrono {
struct counting_clock {
  using duration = nanoseconds; using time_point = chrono::time_point<counting_clock>;
  static time_point now() { static const int which = getenv("GATES") ? 2 : 1; return time_point(nanoseconds(counters().v[which])); }
};
}
#define steady_clock counting_clock
#endif
