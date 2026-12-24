#include <stddef.h>
#include <stdint.h>
#include <string.h>
#pragma GCC visibility push(hidden)
enum kind { A, B = 5, C };
typedef struct { int at, n; } span;
typedef struct { const char *name; uint64_t (*run)(uint64_t); int unit, spare; } field;
typedef struct { uint64_t opaque[12]; } fastp_box;
typedef struct { uint64_t opaque[24]; } fastp_room;
extern const field fastp_one, fastp_two;
extern const field *const fastp_fields[];
uint64_t fastp_use(const fastp_box *b);
void fastp_make(fastp_box *b, int k);
uint64_t fastp_line(fastp_room *w);
static inline span cut(span v, int a, int b) { return (span){v.at + a, b - a}; }
#pragma GCC visibility pop
