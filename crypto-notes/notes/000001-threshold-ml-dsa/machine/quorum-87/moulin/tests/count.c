/* Counts calls by entry; linked with --wrap=core,--wrap=batchcoord. */
#define A(t) t a, t b, t c, t d, t f, t g, t h, t i, t j, t k, t l, t m, t n
#define W(x) long x##_calls[9]; void *__real_##x(int e, A(long)); void *__wrap_##x(int e, A(long)) { x##_calls[e]++; return __real_##x(e, A()); }
W(core) W(batchcoord)
