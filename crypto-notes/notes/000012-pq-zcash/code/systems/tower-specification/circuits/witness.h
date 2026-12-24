/* The witness program of a wallet circuit, and the filler that runs it. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

/* Words of a block, as the constraints number them: column = 256 block + word. A table stores words T.. of each block. */
enum { W_T = 166, W_LF = 167, W_M = 168, W_CV = 176, W_CUR = 180, W_OUT = 184, W_X = 188, W_Y = 189, W_C = 190, W_CO = 191, W_AND = 192, W_AUX = 193 };
enum { COL_ONE = 168, COL_ITEM = 169, COL_ID = 173 }; /* public words of block 0 */

enum { OP_VAR, OP_BIT, OP_CST, OP_XOR, OP_SC, OP_DOT, OP_GATE, OP_NOT, OP_ISZ, OP_TST, OP_CALL, OP_NODE, OP_ALU, OP_FDOT, OP_BITS,
       OP_DIG, OP_BIT1, OP_TRI, OP_BAND, OP_OUT,
       OP_ZERO,  /* check: the argument is 0 */
       OP_SAME,  /* check: the two arguments are equal (ports) */
       OP_PUB,   /* public word c is the argument */
       OP_COUNT };

/* An operation reads values arg[first .. first + n) and writes values out, out + 1, ..; c is its constant (an input's number, a control word) */
typedef struct { uint32_t kind, n, first, out, block, name; uint64_t c; } wc_op;
typedef struct { uint32_t word, value; } wc_host; /* table word <- value */

typedef struct {
  uint64_t id, blocks, words, parts, ops, args, values, hosts, name_bytes;
  uint64_t *inputs;  /* number of inputs of each part */
  wc_op *op;
  uint32_t *arg;
  wc_host *host;
  uint8_t *used;     /* for each block: 1 a call, 2 an adder */
  char *names;       /* names of the checks; op.name is an offset */
} wc_program;

wc_program *wc_load(const char *file);
void wc_free(wc_program *p);
/* Fills table (blocks * words) from the inputs of each part; values is scratch of p->values words.
   Returns the number of false checks, and the name of the first in *failed if that is not null. */
long wc_fill(const wc_program *p, const uint64_t *const *inputs, uint64_t *values, uint64_t *table, const char **failed);

/* Do the words of one block (from W_T on) meet the constraints on its call, selectors and adder? */
int wc_block_holds(const uint64_t *block);

uint64_t wc_mul(uint64_t a, uint64_t b); /* in GF(2^64) = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1) */
uint64_t wc_inv(uint64_t a);             /* 0 for 0 */
#ifdef __cplusplus
}
#endif
