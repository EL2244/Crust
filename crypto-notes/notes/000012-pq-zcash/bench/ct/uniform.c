/* shared/uniform-ciphertext/code.c */
#include <stddef.h>
#include "adapter.h"
#include "code.c"

RUN(decode) { word w; (void)op; uc_unc(work, &w); uc_ct(&w, out); return 0; }
RUN(lift) { (void)op; uc_lift(work, work + 1568, (word *)out); return 0; }
PREPARE(lifted) { (void)op; uc_lift(in, in + 1568, (word *)work); memset(secret, 1, sizeof(word)); }
RUN(inverse) { (void)op; uc_inv((const word *)work, out); return 0; }
PREPARE(pair) { /* the second word is another one, the same, or the same but for its first or its last byte */
    word *w = (word *)work;
    uc_unc(in + 1, w), uc_unc(in + 1 + (in[0] ? 0 : 1688), w + 1);
    work[sizeof *w] ^= in[0] % 2 == 0, work[2 * sizeof *w - 1] ^= in[0] == 3;
    EXPECT(uc_eq(w, w + 1) == (in[0] == 1));
    memset(secret, 1, 2 * sizeof *w);
}
RUN(equal) { (void)op; *out = uc_eq((const word *)work, (const word *)work + 1); return 0; }

static const struct ct_op ops[] = {
    {SET, "decode", "X:1688", 1568, 0, 0, 0, decode},
    {SET, "lift", "Ct:1568,Coins:184", sizeof(word), 0, 0, 0, lift},
    {SET, "inverse", "Ct:1568,Coins:184", 1688, 0, sizeof(word), lifted, inverse},
    {SET, "equal", "Case:other|same|first|last,x:1688,y:1688", 1, 0, 2 * sizeof(word), pair, equal},
};
LIBRARY("uniform", )
