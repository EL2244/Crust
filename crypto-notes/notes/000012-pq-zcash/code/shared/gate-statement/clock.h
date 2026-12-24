// clock.h: monotonic time in nanoseconds
#pragma once
#include <time.h>
static inline unsigned long long now_ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1000000000ULL+t.tv_nsec;}
