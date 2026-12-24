/* What the readings use of this header. */
#ifndef EDGE_STDDEF
#define EDGE_STDDEF
typedef unsigned long size_t;
#define NULL ((void *)0)
#define offsetof(t, m) __builtin_offsetof(t, m)
#endif
