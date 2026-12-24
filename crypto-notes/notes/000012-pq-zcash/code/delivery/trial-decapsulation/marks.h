// marks.h: phase marks for tracing tools. PH("name") starts a phase on this thread's process; PH(0) ends the measured part. Natively a refused syscall.
#pragma once
static inline void PH(const char *s) {
#if defined(__aarch64__)
  register long x8 __asm__("x8") = 4242, x0 __asm__("x0") = (long)s;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8) : "memory");
#elif defined(__x86_64__)
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(4242L), "D"(s) : "rcx", "r11", "memory");
#endif
}
