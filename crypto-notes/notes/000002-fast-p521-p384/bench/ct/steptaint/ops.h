/* ops.h: what code under test has to provide for steptaint and taint.c.
 *
 * An adapter is a shared object that exports ct_open.  The tools load
 * "adapter.so" or "adapter.so:arg" and pass arg (or "") on.
 */
#ifndef CT_H
#define CT_H
#include <stddef.h>
#include <stdint.h>

#define CT_ABI 1
#define CT_OUT_MAX 16384 /* bytes that run may write; prepare writes work_len */

/* The inputs of an operation are described by one letter each, in the order in
 * which they are concatenated.  L is the length of the curve (48 or 66) and all
 * integers are big-endian.
 *
 *   K  scalar, any L bytes (0, n and values above n are accepted)
 *   D  the same, for a scalar that multiplies no point (fewer classes)
 *   N  scalar in [1, n-1]
 *   S  scalar in [0, n-1]
 *   F  field element in [0, p-1], L bytes
 *   P  point on the curve, x || y, 2 L bytes
 *   Q  2 L bytes that may or may not be a point; the time must not tell
 *   E  L arbitrary bytes (a digest as an integer, a seed)
 *   W  2 L arbitrary bytes
 *
 * Upper case: secret, the test tries special values.  Lower case: public,
 * always random and valid.  A digit before a letter makes an array ("8K"). */
struct ct_op {
    const char *curve;  /* "P-384" or "P-521" */
    const char *name;   /* without commas or blanks */
    const char *inputs; /* e.g. "KQ" */
    /* Optional and not timed: converts the inputs into work_len bytes of the
     * code's own format.  If NULL, run gets the inputs as they are. */
    size_t work_len;
    void (*prepare)(const struct ct_op *op, uint8_t *work, const uint8_t *inputs);
    /* Timed.  work is 64-byte aligned if prepare is given (8-byte under STEPTAINT_PLACE).  Returns the status,
     * which has to be 0 for random valid inputs. */
    int (*run)(const struct ct_op *op, uint8_t *out, const uint8_t *work);
    void *fn;   /* the adapter's own */
    size_t len; /* the adapter's own */
};

struct ct_lib {
    unsigned abi;     /* CT_ABI */
    const char *name; /* without commas or blanks */
    size_t n_ops;
    const struct ct_op *ops;
};

/* NULL if arg is not supported. */
__attribute__((visibility("default"))) const struct ct_lib *ct_open(const char *arg);

#endif
