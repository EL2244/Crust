/* Cycles of the entry and exit code on x86-64, as it is and for a caller that restores the exception flags of MXCSR after each call.
 * cc -O2 -I../../code/include -I../../code/c -I../../code/tools modes.c ../../code/build/libfastpq.a && ./a.out
 * modes.tsv holds the medians of five runs. */
#include <xmmintrin.h>
#include "clock.h"
#include "edge.h"

int main(void) {
  CYCLES("enter and leave", fastpq_edge_leave_avx2(fastpq_edge_enter_x86(), 0));
  CYCLES("flags restored", (fastpq_edge_leave_avx2(fastpq_edge_enter_x86(), 0), _mm_setcsr(0x1f80)));
  CYCLES("the same value written again", (fastpq_edge_leave_avx2(fastpq_edge_enter_x86(), 0), _mm_setcsr(0x1fbf)));
}
