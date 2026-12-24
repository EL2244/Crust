/* The routines that BASE and TIMES call (machine.h): whole multiplications, each for some kinds of core.
 * A row has the symbol behind fastp, the curve, the instruction, the form of the result and the bytes of stack.
 * gen/routines.go reads the rows. */
#ifndef FASTP_ROUTINES_H
#define FASTP_ROUTINES_H

/* (X, Y, Z) stands for (X/Z², Y/Z³) or (X/Z, Y/Z). */
enum { JAC, HOM };

#define ROUTINES_ARM(R)                                   \
  R(384_core_base_a64h_v2_large, 384, BASE, JAC, 8944)    \
  R(384_core_mul_a64_v2, 384, TIMES, JAC, 13920)          \
  R(384_core_mul_sve2_int, 384, TIMES, JAC, 17552)        \
  R(521_core_base_a64_v2_large, 521, BASE, JAC, 16320)    \
  R(521_core_mul_a64_v2, 521, TIMES, JAC, 21632)

#define ROUTINES_X86(R)                                  \
  R(384_comb, 384, BASE, HOM, 12912)                     \
  R(384_times, 384, TIMES, JAC, 25200)                    \
  R(521_comb, 521, BASE, HOM, 17200)                      \
  R(521_comb_zen5, 521, BASE, HOM, 23936)     \
  R(521_windows, 521, TIMES, JAC, 29104)                  \
  R(384_base_adx, 384, BASE, JAC, 7744)          \
  R(384_times_adx, 384, TIMES, JAC, 13456)         \
  R(521avx2_times, 521, TIMES, JAC, 21952)                \
  R(521_times_adx, 521, TIMES, JAC, 24736)

/* In floating point, whose time can depend on the operands: only fastp_run_open384 reaches these, on public numbers.
 * The point has Z = 1, and the routine for TIMES follows that for BASE. */
#define ROUTINES_OPEN(R)                                  \
  R(384_open_base, 384, BASE, JAC, 23872)                 \
  R(384_open_times, 384, TIMES, JAC, 23872)

/* Numbers count from 1 and are the same in all builds. */
#define NUMBER(name, bits, code, form, stack) r##name,
enum routine { NO_ROUTINE, ROUTINES_ARM(NUMBER) ROUTINES_X86(NUMBER) ROUTINES_OPEN(NUMBER) ROUTINES };
#undef NUMBER

#endif
