// Products in Z[X]/(X^256 + 1) with a polynomial c that has n coefficients of +1 or -1. Link sparse_asm.s.
// The term +X^pos or -X^pos of c is the offset 512 - pos or 256 - pos.
#pragma once
#define SPARSE_TERM(pos, negative) (512 - 256 * (negative) - (pos))
// o[k] is the sum over the terms of the word at t + offset + 4k. With a table of bytes e+s, e-s, e+s (256 each) and t at place b of it,
// byte j of the result is n e + (c s)[b + j], as long as 2 e n < 256.
void sparse_bytes(unsigned o[8], const void *t, const unsigned short *off, unsigned n);
// o[j] = (c v)[b + j] for j < 8, where t holds -v[248..255] and then v[0..255].
void sparse_shorts(int o[8], const short *t, const unsigned short *off, unsigned n, unsigned b);
