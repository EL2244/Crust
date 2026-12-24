// pool.h: spinning worker pool
#pragma once
#include <thread>
#include <atomic>
#include <vector>
#include <functional>
#include <mutex>
#include <condition_variable>
namespace gate_pool { // node/base.h has a Pool of its own
struct Pool {
  int T;
  std::vector<std::thread> th;
  std::atomic<long> gen{0}, next{0}, left{0};
  long n = 0;
  bool stop = false;
  std::function<void(long, int)> f;
  std::mutex mu;
  std::condition_variable cv;
  std::atomic<int> hot{0};
  Pool(int t) : T(t) {
    for (int i = 1; i < T; i++)
      th.emplace_back([this, i] {
        long g = 0;
        for (;;) {
          while (gen.load(std::memory_order_acquire) == g) {
            if (hot.load())
              __builtin_ia32_pause();
            else {
              std::unique_lock<std::mutex> l(mu);
              cv.wait(l, [&] { return hot.load() || gen.load() != g; });
            }
          }
          g++;
          if (stop) return;
          work(i);
          left.fetch_sub(1);
        }
      });
  }
  void work(int t) {
    for (long i; (i = next.fetch_add(1)) < n;) f(i, t);
    __builtin_ia32_sfence();
  }
  void on() {
    if (T > 1) {
      std::lock_guard<std::mutex> l(mu);
      hot = 1;
      cv.notify_all();
    }
  }
  void off() { hot = 0; }
  template <class F> void run(long n_, F g) {
    if (T == 1 || n_ <= 1) {
      for (long i = 0; i < n_; i++) g(i, 0);
      __builtin_ia32_sfence();
      return;
    }
    f = g;
    n = n_;
    next = 0;
    left = T - 1;
    gen.fetch_add(1, std::memory_order_release);
    work(0);
    while (left.load()) __builtin_ia32_pause();
  }
  ~Pool() {
    stop = true;
    {
      std::lock_guard<std::mutex> l(mu);
      gen++;
      cv.notify_all();
    }
    for (auto &x : th) x.join();
  }
};
} // namespace gate_pool
using gate_pool::Pool;
