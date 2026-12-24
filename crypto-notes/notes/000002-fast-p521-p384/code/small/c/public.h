/* The further calls of fastp.h (chapter 8). curve.c includes this file. But for multiply and the calls on eight, all data here is public.
 *
 * A comb's teeth need not be multiples of one point. With other points for teeth an addition can fail; then F is zero,
 * as in verify, the result counts as inconclusive, and a complete path decides. If F is not zero, the sum is right. */

enum {
  MULTIPLY, /* d; tables of ONCE_COMB → x, y */
  BASES,    /* the states at stash, a factor in T2 → as ONCE_COMB */
  HALVES,   /* T2 → digits, for pick */
  HALVES_SUM, /* the signs in T1; tables of BASES → sum */
  EQUAL,    /* x in T0, y in T1 → zero in T3 if sum is (x, y) over F, F² in T2 */
  EIGHT_KEYS,       /* eight d; tables of G → eight points */
  EIGHT_SIGNATURES, /* eight d, eight k; eight e at parked; tables of G → eight signatures */
  RANGE,            /* a claim → fails unless its numbers are below p and n; x + 1 and y + 1 of the key in T0 and T1 */
  WEIGH,            /* a claim, its random bytes; see write_weigh */
  OPEN,             /* the programs of a batch, see fastp_group */
  HEADS,            /* teeth; 4b in T3 → heads of tables */
  TABLES,           /* and up to two more: heads → a band of entries in SUM_X, SUM_Y */
  SIGNS = TABLES + 3, /* T0, T1 → the bytes of their sum */
  PIECES,           /* the signs of seven teeth, for two pieces of a band in T0 and T1 → digits */
  ROW,              /* adds NEXT_X, NEXT_Y to SUM_X, SUM_Y */
  JOIN,             /* sum, a band of columns → sum */
  CLOSE,            /* → off in T0, met in T1 */
  LIFT,             /* one compressed point, 4b in T3 → the point; then the same for 4, 8 and 16 */
  SHARES = LIFT + 4, /* the state in plane → teeth at stash, for each of 2, then 3, then 6 points */
  EXTRA = SHARES + 11
};
enum { SPARE_BYTES = 400 };
typedef struct ALIAS {
  uint64_t stamp;
  int start[EXTRA];
  uint64_t store[8200], end[9], offset[9], ahead[9], weigh[2][9];
  uint8_t spare[8 * SPARE_BYTES]; /* claims */
} extra;
typedef char extra_size[sizeof(extra) <= sizeof(fastp_extra) ? 1 : -1];
static const int lifted[4] = {1, 4, 8, 16};
static const vec stash = {72, 32}; /* above the elements of ON_CURVE and the runs of once_from */

/* both_zero sets a to a² + b², which is zero for a = b = 0 alone, since −1 is no square modulo p ≡ 3 (mod 4). */
static void both_zero(frame f, vec a, vec b) {
  sqr(f, a, a);
  sqr(f, b, b);
  add(f, a, a, b);
}

/* all_zero does so for all of v, into v[0]. */
static void all_zero(frame f, vec v) {
  for (int n = v.n; n > 1; n -= n / 2) both_zero(f, slice(v, 0, n / 2), slice(v, n - n / 2, n));
}

/* Calls on eight keep X, N, F² and F³ of their sums here, then eight digests and eight further numbers below n. */
static const vec parked = {CAPACITY - 64, 48};

/* eight_sums computes [k]G for the eight numbers of an input, and clears what lies below parked. With z = (F², F³) it
 * then sets the run by of z to its inverses: one inversion, of the product, and the cofactors. Nonces (input 1) are
 * read once, and kept in the place of N. */
static void eight_sums(frame f, int input, int by) {
  program *p = f.p;
  vec z = slice(parked, 8 * by, 8 * by + 8), others = {POINTS, 8};
  for (int i = 0; i < 8; i++) {
    fastp_emit(p, LOAD, p->c->size, SLOT * T0, input, p->c->size * i);
    word_op(p, CHECK, 0, 0, T0, N);
    if (input) fastp_set(f, elem(parked, 8 + i), T0);
    word_op(p, WMUL, p->c->words, T0, HALF, N);
    fastp_sum(p, &p->c->shapes[SECRET], T0, T0, result, by == 3, 0);
    for (int j = 0; j < 4; j++)
      if (j != 1 || !input) mov(f, elem(parked, 8 * j + i), elem(result, j));
  }
  f.next = others.at + others.n;
  cofactors(f, others, elem(result, 0), z);
  fastp_get(f, T3, elem(result, 0));
  word_op(p, CHECK, 0, 0, T3, P);
  fastp_invert(p, T3, T3, P, 0);
  fastp_set(f, elem(result, 0), T3);
  mul(f, z, others, elem(result, 0));
}

/* clear_all clears the elements, those that units with lanes write back behind parked too, and ends. */
static void clear_all(frame f) {
  for (int i = 1; i < CAPACITY - 8; i += 248) mov(f, ((vec){i, CAPACITY - 8 - i < 248 ? CAPACITY - 8 - i : 248}), zero);
  fastp_emit(f.p, END, 1, 0, 0, 0);
}

static void write_eight(extra *e, program *p) {
  const curve *c = p->c;
  vec x = slice(parked, 0, 8), n = slice(parked, 8, 16), z = slice(parked, 16, 32);
  vec digests = slice(parked, 32, 40), products = slice(parked, 40, 48);
  e->start[EIGHT_KEYS] = p->length;
  frame f = begin(p);
  eight_sums(f, 0, 3);
  mul(f, slice(parked, 8, 24), slice(parked, 8, 24), slice(z, 8, 16)); /* 2y and 1/F */
  sqr(f, slice(z, 0, 8), slice(z, 0, 8));
  mul(f, x, x, slice(z, 0, 8));
  fastp_set(f, elem(result, 0), HALF_Y);
  mul(f, n, n, elem(result, 0));
  for (int i = 0; i < 16; i++) {
    fastp_get(f, T0, elem(parked, i));
    fastp_emit(p, STORE, c->size, c->size * (2 * (i % 8) + i / 8), SLOT * T0, 0);
  }
  clear_all(f);

  /* With R = 2^(64·words), the product of k[0] to k[i] over R^i waits in products[i]. INVERT takes the last to
   * R^8/(2·k[0]···k[7]), which gives up one k after the other. No output is written before all inputs are read. */
  e->start[EIGHT_SIGNATURES] = p->length;
  begin(p);
  eight_sums(f, 1, 2);
  mul(f, x, x, slice(z, 0, 8));
  for (int i = 0; i < 8; i++) {
    fastp_get(f, i ? T0 : T1, elem(n, i));
    if (i) word_op(p, WMUL, c->words, T1, T0, N);
    fastp_set(f, elem(products, i), T1);
  }
  word_op(p, WADD, 0, HALF, T1, ZERO);
  fastp_invert(p, HALF, HALF, N, 0);
  word_op(p, WADD, 0, HALF, HALF, HALF);
  word_op(p, REDUCE, 0, HALF, HALF, N);
  for (int i = 7; i >= 0; i--) {
    fastp_emit(p, LOAD, c->size, SLOT * T1, 0, c->size * i);
    word_op(p, CHECK, 0, 0, T1, N);
    word_op(p, WMUL, c->words, T1, RR, N);
    fastp_get(f, T0, elem(x, i));
    word_op(p, REDUCE, 0, T0, T0, N); /* r */
    word_op(p, CHECK, 0, 0, T0, N);
    fastp_set(f, elem(x, i), T0);
    word_op(p, WMUL, c->words, T1, T0, N);
    fastp_get(f, T2, elem(digests, i));
    word_op(p, WADD, 0, T1, T1, T2);
    word_op(p, REDUCE, 0, T1, T1, N);
    if (i) {
      fastp_get(f, T2, elem(products, i - 1));
      word_op(p, WMUL, c->words, T1, T2, N);
    }
    word_op(p, WMUL, c->words, T1, HALF, N); /* s = (e + r·d)/k */
    word_op(p, CHECK, 0, 0, T1, N);
    if (i) {
      fastp_get(f, T0, elem(n, i));
      word_op(p, WMUL, c->words, HALF, T0, N);
    }
    fastp_set(f, elem(n, i), T1);
  }
  for (int i = 0; i < 16; i++) {
    fastp_get(f, T0, elem(parked, i));
    fastp_emit(p, STORE, c->size, c->size * (2 * (i % 8) + i / 8), SLOT * T0, 0);
  }
  clear_all(f);
}

/* cubic sets y = 4·(x³ − 3x + b), for 4b in T3. */
static void cubic(frame f, vec y, vec x) {
  vec k = take(&f, 1), t = take(&f, x.n);
  add(f, k, one, one);
  add(f, k, k, one);
  mov(f, t, k);
  sqr(f, y, x);
  sub(f, y, y, t);
  mul(f, y, y, x);
  add(f, y, y, y);
  add(f, y, y, y);
  fastp_set(f, k, T3);
  mov(f, t, k);
  add(f, y, y, t);
}

/* squares sets d = a^(2^k)·by, or a^(2^k) if by is empty. */
static void squares(frame f, vec d, vec a, int k, vec by) {
  sqr(f, d, a);
  for (k--; k % 4; k--) sqr(f, d, d);
  if (k > 0) {
    fastp_emit(f.p, REPEAT, k / 4, 0, 0, 0);
    for (int i = 0; i < 4; i++) sqr(f, d, d);
    fastp_emit(f.p, NEXT, 0, 0, 0, 0);
  }
  if (by.n) mul(f, d, d, by);
}

/* root sets y = a^((p + 1)/4), a root of a if it has one (chapter 7). On P-521 the exponent is 2^519. On P-384 it has 255
 * ones, a zero, 32 ones, 63 zeros, a one and 30 zeros; xk below is the power by k ones. */
static void root(frame f, vec y, vec a) {
  if (f.p->c->bits == 521) {
    squares(f, y, a, 519, none);
    return;
  }
  vec u = take(&f, a.n), v = take(&f, a.n), t = take(&f, a.n);
  squares(f, u, a, 1, a);   /* x2 */
  squares(f, v, u, 1, a);   /* x3 */
  squares(f, t, v, 3, v);   /* x6 */
  squares(f, y, t, 6, t);   /* x12 */
  squares(f, y, y, 3, v);   /* x15 */
  mov(f, v, y);
  squares(f, t, v, 15, v);  /* x30 */
  squares(f, y, t, 2, u);   /* x32 */
  mov(f, u, y);
  squares(f, y, t, 30, t);  /* x60 */
  squares(f, t, y, 60, y);  /* x120 */
  squares(f, y, t, 120, t); /* x240 */
  squares(f, y, y, 15, v);  /* x255 */
  squares(f, y, y, 33, u);
  squares(f, y, y, 64, a);
  squares(f, y, y, 30, none);
}

/* write_lift completes n points from their compressed form, with x below p (catalogue, decompress). It fails if one does
 * not exist. For h = y/2 modulo p, y is odd if and only if h ≥ (p + 1)/2, which REDUCE then takes off. No point has y = 0. */
static int pitch(const curve *c) { return (c->size + 8) & ~7; }
static void write_lift(program *p, int n) {
  enum { TWO = WORK, FOUR };
  int size = p->c->size;
  frame f = begin(p);
  vec x = take(&f, n), a = take(&f, n), y = take(&f, n), sign = take(&f, n), k = take(&f, 1), t = take(&f, n);
  word_op(p, WADD, 0, TWO, ONE, ONE);
  word_op(p, WADD, 0, FOUR, TWO, TWO);
  for (int i = 0; i < n; i++) {
    fastp_emit(p, LOAD, size, SLOT * T0, 0, pitch(p->c) * i + 1);
    fastp_set(f, elem(x, i), T0);
    fastp_emit(p, LOAD, 1, SLOT * T0, 0, pitch(p->c) * i);
    word_op(p, CHECK, 0, 0, ONE, T0);
    word_op(p, CHECK, 0, 0, T0, FOUR);
    fastp_set(f, elem(sign, i), T0);
  }
  cubic(f, a, x);
  root(f, y, a); /* ±2y */
  sqr(f, x, y);
  sub(f, x, x, a);
  all_zero(f, x);
  fastp_get(f, T0, elem(x, 0));
  word_op(p, WADD, 0, T0, T0, ONE);
  word_op(p, CHECK, 0, 0, T0, TWO);
  fastp_set(f, k, HALF_Y);
  mul(f, y, y, k);
  mul(f, a, y, k);
  for (int i = 0; i < n; i++) {
    fastp_get(f, T0, elem(a, i));
    word_op(p, REDUCE, 0, T0, T0, HALF_Y);
    fastp_set(f, elem(x, i), T0);
  }
  sub(f, a, a, x); /* 0 or 1/2 */
  add(f, a, a, a);
  add(f, a, a, a);
  mov(f, t, one);
  sub(f, a, t, a); /* −1 if y is odd */
  word_op(p, WADD, 0, T0, FOUR, ONE);
  fastp_set(f, k, T0);
  mov(f, t, k);
  add(f, sign, sign, sign);
  sub(f, sign, t, sign); /* −1 if it is to be odd */
  mul(f, y, y, a);
  mul(f, y, y, sign);
  for (int i = 0; i < n; i++) { /* all input is read before the first output */
    fastp_emit(p, LOAD, size, SLOT * T0, 0, pitch(p->c) * i + 1);
    fastp_set(f, elem(x, i), T0);
  }
  for (int i = 0; i < n; i++) {
    fastp_get(f, T0, elem(x, i));
    fastp_emit(p, STORE, size, 2 * size * i, SLOT * T0, 0);
    fastp_get(f, T0, elem(y, i));
    fastp_emit(p, STORE, size, 2 * size * i + size, SLOT * T0, 0);
  }
  fastp_emit(p, END, 0, 0, 0, 0);
}

/* Programs of a batch read copies of claims and points, in which each number begins on a word, APART bytes behind the last. */
enum { APART = 72, BY = WORK, WEIGHT };
static void write_range(program *p) {
  for (int i = 5; i >= 0; i--) {
    if (i == 5 || i == 3) word_op(p, WADD, 0, T2, i == 5 ? N : P, ONE);
    fastp_emit(p, LOAD, p->c->size, SLOT * (T0 + i % 2), 0, APART * i);
    word_op(p, WADD, 0, T0 + i % 2, T0 + i % 2, ONE);
    word_op(p, CHECK, 0, 0, T0 + i % 2, T2);
  }
  fastp_emit(p, END, 0, 0, 0, 0);
}

/* write_weigh adds u·h/2 to T1 and u·s/2 to T2, for u = 2t + 1 − 2^l, the random t and the length l of a weight. It finds
 * n + 1 − 2^l in T3 and R²/2 in BY, for R = 2^(64·words). */
static void write_weigh(program *p) {
  const curve *c = p->c;
  fastp_emit(p, LOAD, 16, SLOT * WEIGHT, 1, 0);
  word_op(p, WADD, 0, WEIGHT, WEIGHT, WEIGHT);
  word_op(p, WADD, 0, WEIGHT, WEIGHT, T3);
  word_op(p, REDUCE, 0, WEIGHT, WEIGHT, N);
  word_op(p, WMUL, c->words, WEIGHT, BY, N);
  for (int i = 0; i < 2; i++) {
    fastp_emit(p, LOAD, c->size, SLOT * T0, 0, APART * (5 - i));
    word_op(p, WMUL, c->words, T0, WEIGHT, N);
    word_op(p, WADD, 0, T1 + i, T1 + i, T0);
    word_op(p, REDUCE, 0, T1 + i, T1 + i, N);
  }
  fastp_emit(p, END, 0, 0, 0, 0);
}

/* Batches (fastp_group) work on a band of columns at a time. The elements: off and met in the place of start, single ones
 * up to BANDS_AT, five runs as long as a band, and the heads of the tables in the making. HEADS has its scratch in the
 * five runs, JOIN from CHAIN on. Bands are as long as this room allows, since each addition of a row to a band takes an
 * inversion; they divide the places, and weights of 128 bits take two. */
enum { ENTRIES = 64, RUN = 8, BANDS_AT = 32, BAND384 = 96, BAND521 = 88, WEIGHT_BANDS = 2 };
enum { SUM_X, SUM_Y, NEXT_X, NEXT_Y, CHAIN, HEADS_AT };
typedef char bands_fit[BANDS_AT + 5 * BAND384 + 2 * (12 * 3 + 1) <= CAPACITY - 8 && 384 % BAND384 == 0 &&
    BANDS_AT + 5 * BAND521 + 2 * (12 * 4 + 1) <= CAPACITY - 8 && 528 % BAND521 == 0 &&
    (BAND384 | BAND521) % RUN == 0 && WEIGHT_BANDS * BAND521 >= 128 && 3 * BAND521 >= 4 * ENTRIES ? 1 : -1];
static int side(const curve *c) { return c->bits / 128; } /* tables that are made together */
static int places(const curve *c) { return 8 * c->size; }
static int band(const curve *c) { return c->bits == 521 ? BAND521 : BAND384; }
static vec part(const curve *c, int i, int n) { return (vec){BANDS_AT + band(c) * i, n}; }
static const vec off = {12, 1}, met = {13, 1}; /* zero if all teeth are on the curve; zero if an addition has met equal x */
/* Spare teeth: [2^(41v)]G for v from 1 to 7. Another distance would do: the places differ and 2^(7·41) is far below n,
 * so that no sum of them with signs is zero or meets another. */
static const char *const spare[2][14] = {
    {"6f44b85f8cea70bd24d1f005553a465c0b3ccf02d47a1044b6ad34d66ac75da695a624cd1072534d0f5dcfcc46fb3d63",
     "98aa85b54c254ec3abe969010ac087d625cea93dd3971d8ec19b2b31d382eccc2ef7fe8715b257759ed48d41969ed02c",
     "470df2a08d564334f48cc136892db5a3a5224bc9f1ae0df729c526cd0b05c74b4d95d9c0ccbab7337a99761f3a9d8caf",
     "e36389ce96fcbb8d4655716c9942d777c7790f33271bf94454723439d6ba3734656b622f82c88f214f1f6a9e6c143072",
     "a068909f7c3f582957cc340b8b5cf0604cef534f395542c19212c4aee9ce4617e739b7afc66ddad317ef0288c00ea431",
     "bea3c1351abdfcef6f1bdec1e56f1fd6015d6d9b9f9bf24f9a10b64658d2ea8f0c412e87331ef7616fbfaedd5cbf427a",
     "137d087286fea1b0356556fe9d07fdddb56aa4a4f2ddd3e9a02d41138172145c59bbaa8709dd1ca27aa293664ec91657",
     "9586a28c7820e29e732f05a054041a11b603544f6e41c6861283110d41df85f80db3df0ec2472c1542e9a2862f711ecf",
     "522aa0f6a47ab3cd3fb65042eccea1db1632adfa550d64219055df0f99eef87dbc7dc221f5e4f836939adac418ae2aa1",
     "61b26784b039dac956b4d70c88c2f85b466c77a3ffc3ac60e320ede66498df674078d9f414ef8a1b44fa6cbce073d866",
     "b3c3ae918c5dd74237a84668871050ff30ae97483e05d22d7c888fac0f4d33601189e71c092a356642e9d4e4dc0bd11c",
     "70447208859990b481ff2a308886ee6d690bcac2f95c081f65f5caa865610c6ac00ebd7c744cc26ee31c626a7097a773",
     "fdb21f05c0fc08d9d28d47e53592506b6c697751fe1edbbe98e4bdeb8b61b0f060aa7b7d9f82d61a1855da7c6f9e9275",
     "b91c9e3249ddf46a8fd4d490f22d40d52dad6c1795686842d01ae8cc7df51ad44882cd220d9995c856c11bbce5713d3e"},
    {"02d4afedcffd395d1d1384543c64c388edb697d5cef82322b00142644cc66f3bbe"
     "03d44ea3eb32b2e16436d0d6a696e3e7efae0515c63176a50a6149ac821a91383",
     "185a5969ec77e8fae93de73e95b6af2e2693e6f6876de680d87b1f54568f00346b"
     "e8dca1315d98790d2c7c5f3d3dfc8263d003daaa65d827e5ca7b35fac84cec5f9",
     "1133b94b3ebf41158f16147d39bfe11c289860263daeead8f82af97df129ed107a"
     "2f34cdc49b9513257576c89c847e189340bb42c882f02748ec9d22d532c51ab39",
     "16af5d4e58ee9b3c11d863fc87abb498d81f0c76bb60eac5025567a1293f695397"
     "933dd5df87893855db4a79290daf5817f9a54f1a2f71f1726c4c84d7cf747d887",
     "01bf21b5d1d2a79f133433dd2d7c57c66fb1d202d44a6b461ae18d4fc46a291bff"
     "e1b97c831168af442a930bd6a8c208b86b542445a99bb8ab7a549238eb310bea8",
     "1706181d1c0c3f593726cbbd15fb9c12355f4d713a358e5f39859ccfea158910f9"
     "af8111ac33af62c904e1b01fa9711ab88904b8dcd7eff1bd499343aa32ee37543",
     "0b3bcff66acd4a20677417619c6173c7f4f001c2c965b608fa35bf7b3a78429894"
     "7aa71c57f06aa6c21213f80e023f375fe32f47dd21bc66a3f7b9409bb42df612f",
     "12c954bc056a10dc7881e1af5cbda76d272265226c5ff10fa6de40163d89e4c1eb"
     "37eace6f96b0dac71f6a508fddfd32c0d8f39155ef875e59181b9b5640603bc79",
     "0daa82fd7fbd31a6f2fa131ea2135ae7bebc2fd66e44db635786300a32fc5d6363"
     "d6be70c098cecec62b469884dd7e7b5d55568005c7ba3a1a6e3169760d3a4d912",
     "00b3c220ab3a81354f606d1a845b3059f588e9436e30d958521139e88760ffc8eb"
     "05733cc11a70dd871c87881678934a09b72865157a4ea0abe1280d69100deb4b3",
     "056e2d943f5c7ca562dcdf7237b0200ddb12214296a41a8ec10f6e99141ad41ce7"
     "0cd83121b93217c7f07228775f6753eec7cdf9c24e192a20d21e292cb67355505",
     "15dd5a98fdcd51b962f1c54fe695ba3f7a9ea9c160b84162e6bb131c000970be1e"
     "59cbc405a6136b3f73c9e84d12a07248a33ff2e7e31099d8a9f743d7c9627a12e",
     "10532d4dfa067275e49244d471a4eee58a73335377b329a995ed0286777ee94042"
     "33e1ad9a070544b4a8a66701d724bded85aab37984ea30f41758be5677ed6ead3",
     "1a91ad6d24c49ec18e60f1f7a194328f21ca5110c6f5531a41dbef9d961da5bd56"
     "1d9d7cefcd353231a45c515d48523334151c22e8bba0c7d577ef7dd10f91eeef2"},
};

/* row adds n affine points (x2, y2) to (x, y) in six products each. Three of them invert h = x − x2 by Montgomery's trick,
 * in RUN chains side by side. */
static void row(frame f, int n) {
  const curve *c = f.p->c;
  vec x = part(c, SUM_X, n), y = part(c, SUM_Y, n), h = part(c, NEXT_X, n), m = part(c, NEXT_Y, n), l = part(c, CHAIN, n);
  vec u = slice(l, 0, RUN), q = take(&f, 1);
  fastp_linear(f, LESS, h, x, h);
  fastp_linear(f, MINUS, m, m, y);
  for (int i = RUN; i < n; i += RUN) mul(f, slice(l, i, i + RUN), slice(i > RUN ? l : h, i - RUN, i), slice(h, i, i + RUN));
  cofactors(f, u, q, slice(l, n - RUN, n));
  mul(f, met, met, q);
  fastp_get(f, T3, q);
  fastp_invert(f.p, T3, T3, P, 1);
  fastp_set(f, q, T3);
  mul(f, u, u, q);
  for (int i = n - RUN; i > 0; i -= RUN) { /* u inverts the product up to h[i], and l[i] becomes 1/h[i] */
    mul(f, slice(l, i, i + RUN), slice(i > RUN ? l : h, i - RUN, i), u);
    mul(f, u, u, slice(h, i, i + RUN));
  }
  mul(f, m, m, l); /* minus the slope */
  add(f, l, x, x);
  sub(f, l, l, h); /* x + x2 */
  sqr(f, h, m);
  sub(f, h, h, l);
  fastp_linear(f, LESS, l, h, x);
  mov(f, x, h);
  mul(f, m, m, l);
  sub(f, y, m, y);
  fastp_emit(f.p, END, 0, 0, 0, 0);
}

/* The heads of g tables with teeth T0 to T6 are U = T6 ± T5 ± T4 ± T3 and V = T2 ± T1 ± T0, first all x, then all y. They lie
 * in rows of g, one place for each table: eight rows of U, four of V, then a power of F. grow and level put differences
 * behind sums, so bit 0 of a row's number is set if the first ± is minus, bit 1 for the second, bit 2 for the third. */
static vec heads(const curve *c, int i) { return slice(part(c, HEADS_AT, 0), (12 * side(c) + 1) * i, (12 * side(c) + 1) * (i + 1)); }

static void write_heads(frame f) {
  /* The rows of teeth: T6 and T2 begin U and V, which grow side by side by T5 and T1, then T4 and T0; T3 is for U alone. */
  static const int place[7] = {5, 3, 1, 6, 4, 2, 0};
  const curve *c = f.p->c;
  int g = side(c);
  vec t[2], grown[2], third[2], all[2] = {heads(c, 0), heads(c, 1)}, z = take(&f, 2);
  for (int i = 0; i < 2; i++) {
    t[i] = take(&f, 7 * g + 1), grown[i] = take(&f, 8 * g), third[i] = take(&f, 4 * g);
    for (int j = 0; j < 7 * g; j++) {
      fastp_emit(f.p, LOAD, c->size, SLOT * T0, 0, APART * (2 * j + i));
      fastp_set(f, elem(t[i], g * place[j % 7] + j / 7), T0);
    }
    mov(f, elem(t[i], 7 * g), one);
  }
  vec x = slice(t[0], 0, 7 * g), n = slice(t[1], 0, 7 * g), y = slice(all[0], 0, x.n), nn = slice(all[1], 0, x.n);
  add(f, n, n, n);
  cubic(f, y, x);
  sqr(f, nn, n);
  sub(f, y, y, nn);
  mov(f, elem(y, y.n), off);
  all_zero(f, slice(y, 0, y.n + 1));
  sub(f, off, elem(y, 0), zero); /* carries */
  for (int i = 0; i < 2; i++) mov(f, slice(grown[i], 0, 2 * g), slice(t[i], 0, 2 * g));
  fastp_grow(f, grown[0], grown[1], slice(t[0], 2 * g, x.n + 1), slice(t[1], 2 * g, x.n + 1), 2 * g, 2);
  for (int i = 0; i < 2; i++) {
    /* U and V alternate in grown */
    for (int j = 0, to; j < 8; j++) to = g * (j % 2 * 8 + j / 2), mov(f, slice(all[i], to, to + g), slice(grown[i], g * j, g * j + g));
    mov(f, elem(all[i], 12 * g), elem(t[i], 7 * g));
    mov(f, third[i], slice(t[i], 6 * g, 7 * g));
  }
  level(f, slice(all[0], 0, 8 * g), slice(all[1], 0, 8 * g), third[0], third[1], slice(all[0], 8 * g, 12 * g + 1),
      slice(all[1], 8 * g, 12 * g + 1), 1);
  for (int i = 0; i < 2; i++) add(f, elem(z, i), elem(all[i], 12 * g), elem(all[i], 12 * g));
  sub(f, elem(z, 1), elem(z, 1), zero); /* carries; with both powers doubled, affine gives y and not 2y */
  mul(f, met, met, elem(z, 1));
  fastp_affine(f, slice(all[0], 0, 12 * g), slice(all[1], 0, 12 * g), z, 1);
  fastp_emit(f.p, END, 0, 0, 0, 0);
}

/* minus_row returns the row of heads for count signs, the first in the top bit of added and 1 for plus. */
static int minus_row(int added, int count) {
  int number = 0;
  for (int i = 0; i < count; i++) number |= (~added >> (count - 1 - i) & 1) << i;
  return number;
}

/* write_entries makes n entries from number first on. Bit v of an entry's number is set if T[v] is added. Bits 5 to 3
 * name U, and bits 2 to 0 name ±V, of which eight holds all. */
static void write_entries(frame f, int first, int n) {
  const curve *c = f.p->c;
  int g = side(c);
  vec eight = {16, 8};
  for (int i = 0; i < 2; i++)
    for (int at = 0; at < n; at += 8) {
      int table = (first + at) / ENTRIES, high = (first + at) / 8 % 8, u = minus_row(high, 3);
      for (int low = 0; low < 8 && (!at || !high); low++) {
        vec v = elem(heads(c, i), g * (8 + minus_row(low & 4 ? low : ~low, 2)) + table);
        if (i && !(low & 4)) sub(f, elem(eight, low), zero, v);
        else mov(f, elem(eight, low), v);
      }
      mov(f, slice(part(c, SUM_X + i, n), at, at + 8), elem(heads(c, i), g * u + table));
      mov(f, slice(part(c, NEXT_X + i, n), at, at + 8), eight);
    }
  row(f, n);
}

/* A band has two pieces of columns, since seven teeth of a piece have to fit a number. */
enum { PIECE_BYTES = 6 };
static void write_batch(extra *e, program *p) {
  const curve *c = p->c;
  const uint64_t *n = c->constants + SLOT * N;
  int k = band(c), size = c->size, rest = k / 8 - PIECE_BYTES;
  e->start[OPEN] = p->length;
  frame f = begin(p);
  mov(f, off, zero);
  mov(f, met, one);
  mov(f, slice(result, 2, 4), one);
  fastp_emit(p, END, 0, 0, 0, 0);
  e->start[HEADS] = p->length;
  write_heads(f);
  for (int j = 0, left = ENTRIES * side(c); left > 0; j++, left -= k) {
    e->start[TABLES + j] = p->length;
    write_entries(f, k * j, left < k ? left : k);
  }
  e->start[SIGNS] = p->length;
  word_op(p, WADD, 0, T0, T0, T1);
  fastp_emit(p, STORE, size, 0, SLOT * T0, 0);
  fastp_emit(p, END, 0, 0, 0, 0);
  e->start[PIECES] = p->length;
  fastp_emit(p, DIGITS, 8 * PIECE_BYTES, 0, SLOT * T0, 6 << 8);
  fastp_emit(p, DIGITS, 8 * rest, 8 * PIECE_BYTES, SLOT * T1, 6 << 8);
  fastp_emit(p, END, 0, 0, 0, 0);
  e->start[ROW] = p->length;
  row(f, k);
  e->start[CLOSE] = p->length;
  fastp_get(f, T0, off);
  fastp_get(f, T1, met);
  fastp_emit(p, END, 0, 0, 0, 0);
  e->start[JOIN] = p->length;
  add(f, part(c, NEXT_X, k), part(c, SUM_Y, k), part(c, SUM_Y, k));
  f.next = part(c, CHAIN, 0).at;
  fastp_join(f, result, part(c, SUM_X, k), part(c, NEXT_X, k), 1, 1);
  fastp_emit(p, END, 0, 0, 0, 0);

  uint64_t t[9], power[9];
  memset(e->spare, 0, sizeof e->spare);
  for (int i = 0; i < 16; i++) { /* number v has R = [2^(41v)]G and h = 0 */
    hex(t, i < 2 ? parameters[c->bits == 521][3 + i] : spare[c->bits == 521][i - 2]);
    fastp_store(e->spare + SPARE_BYTES * (i / 2) + size * (2 + i % 2), t, size, ~(uint64_t)0);
    e->spare[SPARE_BYTES * (i / 2) + 5 * size - 1 - 41 * (i / 2) / 8] = (uint8_t)(1 << 41 * (i / 2) % 8);
  }
  fastp_power_of_two(power, WEIGHT_BANDS * k, n); /* for WEIGH */
  fastp_sub(t, n, power);
  fastp_add(e->weigh[0], t, c->constants + SLOT * ONE);
  fastp_power_of_two(e->weigh[1], 128 * c->words - 1, n);
  fastp_power_of_two(power, places(c), n);
  fastp_add(t, n, c->constants + SLOT * ONE);
  shift_right(t, 1);
  fastp_add(t, t, n);
  fastp_sub(t, t, power);
  fastp_reduce(e->end, t, n); /* (1 − 2·2^places)/2 */
  memset(e->offset, 0, 72);
  e->offset[size / 8] = (uint64_t)1 << size % 8 * 8; /* 2k − n has the bits of k + (2^places − 1 − n)/2 as signs */
  fastp_sub(e->offset, e->offset, n);
  shift_right(e->offset, 1);
}

/* columns_once is for the comb of a point seen once. */
static int columns_once(const curve *c) { return (c->bits + 5) / 6; }

/* write_share writes what point j of count does in bases. */
static void write_share(program *p, int count, int j) {
  frame f = {p, stash.at + stash.n};
  vec x = slice(stash, 0, 8), n = slice(stash, 8, 16), z = slice(stash, 16, 24), h = slice(stash, 24, 32);
  for (int v = 6 / count * j; v < 6 / count * (j + 1); v++) {
    if (v % (6 / count)) fastp_twice(f, columns_once(p->c) - (v == 1));
    fastp_keep(f, x, n, z, h, once_place[v]);
    if (v == 0) {
      fastp_twice(f, 1);
      fastp_keep(f, x, n, z, h, 6);
      fastp_keep(f, x, n, z, h, 7); /* not used, but moved */
    }
  }
  fastp_emit(p, END, 0, 0, 0, 0);
}

/* first_share is the program of the first of count points. */
static int first_share(int count) { return SHARES + count - 1 - (count == 2); }

int fastp_extend(const fastp_curve *storage, fastp_extra *to) {
  const curve *c = usable(storage);
  extra *e = (extra *)to;
  e->stamp = 0;
  if (!c) return 1;
  memset(e->start, 0, sizeof e->start);
  program q = {c, e->store, 0, 0, 0}, *p = &q;
  shape once = c->shapes[ONCE];
  int once_offset = once.offset;

  e->start[MULTIPLY] = p->length;
  frame f = begin(p);
  scalar(p, T0, 0);
  word_op(p, WMUL, c->words, T0, HALF, N);
  multiple(f, &once, T0, 0, 1, 0);
  fastp_emit(p, STORE, c->size, 0, SLOT * T0, 0);
  fastp_emit(p, STORE, c->size, c->size, SLOT * T1, 0);
  fastp_emit(p, END, 1, 0, 0, 0);

  e->start[BASES] = p->length;
  f.next = plane.at + plane.n; /* the places of new_comb, so that write_once finds the points */
  vec over = take(&f, 2), runs = take(&f, 32);
  mov(f, runs, stash);
  once_from(f, slice(runs, 0, 8), slice(runs, 8, 16), slice(runs, 16, 24), slice(runs, 24, 32), over);
  fastp_emit(p, END, 0, 0, 0, 0);

  e->start[HALVES] = p->length;
  once.offset = ZERO; /* T1 has the signs themselves */
  e->start[HALVES_SUM] = fastp_sum(p, &c->shapes[ALONE], T2, T1, result, 1, &once);
  fastp_get(f, T3, elem(result, 2));
  fastp_emit(p, END, 0, 0, 0, 0);

  e->start[EQUAL] = p->length;
  vec xn = slice(second, 0, 2);
  fastp_set(f, elem(xn, 0), T0);
  fastp_set(f, elem(xn, 1), T1);
  add(f, elem(xn, 1), elem(xn, 1), elem(xn, 1));
  mul(f, xn, xn, slice(result, 2, 4));
  sub(f, xn, xn, slice(result, 0, 2));
  all_zero(f, xn);
  fastp_get(f, T3, elem(xn, 0));
  fastp_get(f, T2, elem(result, 2));
  fastp_emit(p, END, 0, 0, 0, 0);
  write_eight(e, p);
  e->start[RANGE] = p->length;
  write_range(p);
  e->start[WEIGH] = p->length;
  write_weigh(p);
  write_batch(e, p);
  for (int i = 0; i < 4; i++) e->start[LIFT + i] = p->length, write_lift(p, lifted[i]);
  for (int count = 2; count <= 6; count++)
    for (int j = 0; j < count && 6 % count == 0; j++) e->start[first_share(count) + j] = p->length, write_share(p, count, j);
  memcpy(e->ahead, c->constants + SLOT * once_offset, 72);
  e->stamp = c->stamp;
  return 0;
}

/* extended returns the curve if it is usable and e was made for it. */
static const curve *extended(const fastp_curve *storage, const fastp_extra *e) {
  const curve *c = usable(storage);
  return c && ((const extra *)e)->stamp == c->stamp ? c : 0;
}

static int run_extra(const curve *c, const fastp_extra *from, int program, memory *m, const uint8_t *in, uint8_t *out) {
  const extra *e = (const extra *)from;
  return execute(c, e->store + e->start[program], m, m->tables, in, 0, out);
}

static void set_point(const curve *c, memory *m, int slot, const uint8_t *point) {
  fastp_set_bytes(SLOT_AT(m, slot), point, c->size);
  fastp_set_bytes(SLOT_AT(m, slot + 1), point + c->size, c->size);
}

static void set_generator(const curve *c, memory *m, int slot) {
  hex(SLOT_AT(m, slot), parameters[c->bits == 521][3]);
  hex(SLOT_AT(m, slot + 1), parameters[c->bits == 521][4]);
}

static uint64_t under(const uint64_t *x, const uint64_t *m) {
  uint64_t t[9];
  return fastp_sub(t, x, m);
}

/* A comparison of the sum with the point in T0 and T1 has three outcomes. */
enum { SAME, DIFFERENT, UNKNOWN };
static int equal_to(const curve *c, const fastp_extra *e, memory *m) {
  run_extra(c, e, EQUAL, m, 0, 0);
  if (is_zero(SLOT_AT(m, T2))) return UNKNOWN;
  if (is_zero(SLOT_AT(m, T3))) return SAME;
  return DIFFERENT;
}

int fastp_check_point(const fastp_curve *storage, fastp_work *w, const uint8_t *point) {
  const curve *c = usable(storage);
  if (!c) return 1;
  memory *m = memory_of(c, w);
  set_point(c, m, T0, point);
  if (enter(c, m, 0, 0)) return 1;
  return 0;
}

int fastp_multiply(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, uint8_t *product, const uint8_t *d,
    const uint8_t *point, const uint8_t *seed) {
  drain();
  const curve *c = extended(storage, e);
  if (!c) return 1;
  memory *m = memory_of(c, w);
  set_point(c, m, T0, point);
  if (!seed || enter(c, m, seed, 0)) {
    clear(c, m);
    memset(product, 0, 2 * (size_t)c->size);
    return 1;
  }
  run(c, ONCE_COMB, m, 0, 0, 0, 0); /* whatever the method of fastp_ecdh */
  fastp_write_once(c, m->w, m->tables, c->made);
  return run_extra(c, e, MULTIPLY, m, d, product);
}

int fastp_public_keys8(const fastp_curve *storage, const fastp_extra *from, fastp_work *w, uint8_t *points, const uint8_t *d) {
  drain();
  const curve *c = extended(storage, from);
  if (!c) return 1;
  const extra *e = (const extra *)from;
  memory *m = memory_of(c, w);
  return execute(c, e->store + e->start[EIGHT_KEYS], m, c->store + c->base[SECRET], d, 0, points);
}

int fastp_sign8(const fastp_curve *storage, const fastp_extra *from, fastp_work *w, uint8_t *signatures, const uint8_t *d,
    const uint8_t *k, const uint8_t *digests, size_t length) {
  drain();
  const curve *c = extended(storage, from);
  if (!c) return 1;
  if (length > 65) {
    memset(signatures, 0, 16 * (size_t)c->size);
    return 1;
  }
  const extra *e = (const extra *)from;
  memory *m = memory_of(c, w);
  uint64_t n = length < (size_t)c->size ? length : (size_t)c->size, op[25];
  for (int i = 0; i < 8; i++) {
    uint64_t to = (uint64_t)(FIELD_AT + (parked.at + 32 + i) * field_of(c)->unit);
    op[3 * i] = LOAD | n << 8 | (SLOT * T2) << 16 | (uint64_t)length * (uint64_t)i << 48;
    op[3 * i + 1] = REDUCE | (SLOT * T2) << 16 | (uint64_t)(SLOT * T2) << 32 | (uint64_t)(SLOT * N) << 48;
    op[3 * i + 2] = SET | 1 << 8 | to << 16 | (uint64_t)(SLOT * T2) << 32;
  }
  op[24] = END;
  execute(c, op, m, 0, digests, 0, 0);
  drain();
  return execute(c, e->store + e->start[EIGHT_SIGNATURES], m, c->store + c->base[SECRET], d, k, signatures);
}

/* Sixteen roots and batches are long enough to run in 512 bits on Emerald and Granite Rapids. Older cores lose the gain
 * to their clock. */
static uint64_t widened(const curve *c) { return c->constants[CPU] & (FASTP_MIXED | FASTP_SHORT) ? WIDE : 0; }

/* lift completes n points by program number which, and repeats them to fill its places. */
static int lift(const curve *c, const fastp_extra *e, memory *m, int which, uint8_t *points, const uint8_t *compressed, int n) {
  uint8_t in[16 * 72] = {0}, out[16 * 132] = {0};
  for (int i = 0; i < lifted[which]; i++) {
    const uint8_t *from = compressed + (c->size + 1) * (i % n);
    fastp_set_bytes(SLOT_AT(m, T0), from + 1, c->size);
    if (!under(SLOT_AT(m, T0), SLOT_AT(m, P))) return 1;
    memcpy(in + pitch(c) * i, from, (size_t)c->size + 1);
  }
  memcpy(SLOT_AT(m, T3), c->b, 72);
  if (which == 3) m->w[PACE] |= widened(c);
  if (run_extra(c, e, LIFT + which, m, in, out)) return 1;
  memcpy(points, out, 2 * (size_t)(c->size * n));
  return 0;
}

/* sixteen takes up to 16 points. In lanes, two or three points take four places, and five to seven take eight. */
static int sixteen(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, uint8_t *points,
    const uint8_t *compressed, size_t count) {
  const curve *c = extended(storage, e);
  if (!c) return 1;
  size_t size = (size_t)c->size, lanes = field_of(c)->unit == 1;
  for (size_t i = 0, n; i < count; i += n) {
    size_t left = count - i;
    int which = (left >= (lanes ? 2 : 4)) + (left >= (lanes ? 5 : 8)) + (left >= 16);
    n = left < (size_t)lifted[which] ? left : (size_t)lifted[which];
    if (lift(c, e, memory_of(c, w), which, points + 2 * size * i, compressed + (size + 1) * i, (int)n)) return 1;
  }
  return 0;
}

static size_t size_of(const fastp_curve *storage, const fastp_extra *e) {
  const curve *c = extended(storage, e);
  return c ? (size_t)c->size : 0;
}

int fastp_decompress(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, uint8_t *points,
    const uint8_t *compressed, size_t count) {
  size_t size = size_of(storage, e);
  if (!size) return 1;
  for (size_t i = 0; i < count; i += 16)
    if (sixteen(storage, e, w, points + 2 * size * i, compressed + (size + 1) * i, count - i < 16 ? count - i : 16)) {
      memset(points, 0, 2 * size * count);
      return 1;
    }
  return 0;
}

/* The table of ONCE can be made of 2, 3 or 6 points B[j], each with its share of the six teeth: B[j], [2^columns]B[j] and
 * so on. The start is 2·B[0]. share keeps the teeth of a point, or fails if it is not on the curve; bases writes the table. */
static int share(const curve *c, const fastp_extra *e, memory *m, const uint8_t *point, int program) {
  set_point(c, m, T0, point);
  if (enter(c, m, 0, 0)) return 1;
  run_extra(c, e, program, m, 0, 0);
  return 0;
}

static void bases(const curve *c, const fastp_extra *e, memory *m) {
  run_extra(c, e, BASES, m, 0, 0);
  fastp_write_once(c, m->w, m->tables, c->made);
}

int fastp_multiples(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, uint8_t *multiples,
    const uint8_t *point, int count) {
  const curve *c = extended(storage, e);
  if (!c || count < 2 || 6 % count) return 1;
  size_t size = 2 * (size_t)c->size;
  memmove(multiples, point, size);
  for (int j = 1; j < count; j++) {
    uint8_t power[66] = {0}, seed[32] = {0};
    int k = j * (6 / count) * columns_once(c);
    power[c->size - 1 - k / 8] = (uint8_t)(1 << k % 8);
    if (fastp_multiply(storage, e, w, multiples + size * (size_t)j, power, multiples, seed)) {
      memset(multiples, 0, size * (size_t)count);
      return 1;
    }
  }
  return 0;
}

int fastp_verify_multiples(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, const uint8_t *multiples,
    int count, const uint8_t *digest, size_t length, const uint8_t *signature) {
  const curve *c = extended(storage, e);
  if (!c || count < 2 || 6 % count) return 1;
  memory *m = memory_of(c, w);
  for (int j = 0; j < count; j++)
    if (share(c, e, m, multiples + 2 * c->size * j, first_share(count) + j)) return 1;
  bases(c, e, m);
  if (scalars(c, m, digest, length, signature)) return 1;
  fastp_add(SLOT_AT(m, T1), SLOT_AT(m, T1), ((const extra *)e)->ahead);
  run_extra(c, e, HALVES, m, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  run_extra(c, e, HALVES_SUM, m, 0, 0);
  return is_zero(SLOT_AT(m, T3)) ? fastp_verify(storage, w, multiples, digest, length, signature) : compare(c, m);
}

/* Numbers with a sign are held modulo 2^576. */
static int negative(const uint64_t *x) { return (int)(x[8] >> 63); }
static void negate(uint64_t *x) {
  static const uint64_t nothing[9];
  fastp_sub(x, nothing, x);
}
static int length_of(const uint64_t *x) {
  int i = 8;
  while (i > 0 && !x[i]) i--;
  return x[i] ? 64 * i + 64 - __builtin_clzll(x[i]) : 0;
}
/* bits_at returns the 64 bits of x from place k < 512 on: shorten reads the top 63 bits of at most 522. */
static uint64_t bits_at(const uint64_t *x, int k) {
  return x[k / 64] >> k % 64 | x[k / 64 + 1] << 1 << (63 - k % 64);
}
static void set_bit(uint64_t *x, int k) { x[k / 64] |= (uint64_t)1 << k % 64; }
/* combine sets z = a·x − b·y. */
static void combine(uint64_t *z, uint64_t a, const uint64_t *x, uint64_t b, const uint64_t *y) {
  u128 plus = 0, minus = 0, borrow = 0;
  for (int i = 0; i < 9; i++, plus >>= 64, minus >>= 64, borrow = borrow >> 64 & 1) {
    plus += (u128)a * x[i];
    minus += (u128)b * y[i];
    z[i] = (uint64_t)(borrow = (u128)(uint64_t)plus - (uint64_t)minus - borrow);
  }
}

/* shorten looks for a short pair u ≡ v·k modulo n, with 0 ≤ u < 2^h, by Euclid's algorithm from the pairs (n, 0) and
 * (k, 1). Quotients come from the top words (Lehmer) and may be wrong. The caller checks the result, (u[1], v[1]). */
static void shorten(uint64_t u[2][9], uint64_t v[2][9], int h) {
  uint64_t(*pair[2])[9] = {u, v}, next[2][9];
  for (int turns = 0; turns < 400; turns++) {
    for (int i = 0, swap = (int)under(u[0], u[1]); i < 2 && swap; i++) {
      memcpy(next[0], pair[i][0], 72);
      memcpy(pair[i][0], pair[i][1], 72);
      memcpy(pair[i][1], next[0], 72);
    }
    if (length_of(u[1]) <= h) break;
    int k = length_of(u[0]) - 63;
    uint64_t a = bits_at(u[0], k), b = bits_at(u[1], k), least = (uint64_t)1 << (h - k > 32 ? h - k : 32);
    uint64_t s[2] = {1, 0}, t[2] = {0, 1};
    for (int i = 0, j = k + 62 - length_of(u[1]); i < 2 && b < least; i++) { /* a long quotient: take off 2^j·u[1] */
      memcpy(next[0], pair[i][1], 72);
      for (int left = j; left > 0; left -= 63) combine(next[0], (uint64_t)1 << (left < 63 ? left : 63), next[0], 0, next[0]);
      fastp_sub(pair[i][0], pair[i][0], next[0]);
    }
    while (b >= least) { /* a = ±(s[0]·u[0] − t[0]·u[1]) and b = ±(s[1]·u[0] − t[1]·u[1]), at the top */
      uint64_t q = a / b, r = a - q * b, s1 = s[0] + q * s[1], t1 = t[0] + q * t[1];
      a = b, b = r, s[0] = s[1], s[1] = s1, t[0] = t[1], t[1] = t1;
    }
    for (int i = 0; i < 2; i++) {
      for (int j = 0; j < 2; j++) combine(next[j], s[j], pair[i][0], t[j], pair[i][1]);
      memcpy(pair[i], next, sizeof next);
    }
    for (int j = 0; j < 2; j++)
      if (negative(u[j])) negate(u[j]), negate(v[j]);
  }
}

static int odd(const uint64_t *x) { return (int)(x[0] & 1); }
static void shift_left(uint64_t *z, const uint64_t *x, int k) {
  for (int i = 0, w = k / 64; i < 9; i++) z[i] = (i < w ? 0 : x[i - w] << k % 64) | (i <= w ? 0 : x[i - w - 1] >> 1 >> (63 - k % 64));
}

/* opposite sets x, below n, to −x modulo n. */
static void opposite(const curve *c, uint64_t *x) {
  uint64_t t[9];
  fastp_sub(t, c->constants + SLOT * N, x);
  fastp_reduce(x, t, c->constants + SLOT * N);
}

/* signs sets a, below 2^h in size, to ⌊(a + 2^h)/2⌋. Its bits are the signs in a sum Σ ±2^i over i < h, which is a if that
 * is odd and else a + 1. */
static void signs(uint64_t *a, const uint64_t *power) {
  fastp_add(a, a, power);
  shift_right(a, 1);
}

/* short_pair takes the pair a, b that shorten has found for k. It returns 3 unless a ≡ b·k modulo n, both are below 2^h in
 * size, and one is odd; then b is not zero, since a would be an odd multiple of n. Else it sets g, which holds k1, to half
 * the scalar of G and both to the signs for the teeth of A and R, and returns the number of the scalar that has grown
 * (see half_size). It uses up k. */
static int short_pair(const curve *c, uint64_t *g, uint64_t *both, const uint64_t *a, const uint64_t *b, uint64_t *k) {
  const uint64_t *n = c->constants + SLOT * N;
  int columns = columns_once(c), h = 3 * columns;
  uint64_t minus[9], size[9], off[9], power[9] = {0}, begun[9] = {0};
  set_bit(power, h);
  if (!under(a, power)) return 3;
  fastp_sub(minus, c->constants + SLOT * ZERO, b);
  memcpy(size, b, 72);
  if (negative(b)) memcpy(size, minus, 72), opposite(c, k), opposite(c, g);
  if (!under(size, power)) return 3;
  fastp_mul(size, c->constants + SLOT * RR, n, c->words); /* |b|·2^(64·words) */
  fastp_mul(k, size, n, c->words);
  fastp_sub(off, k, a);
  if (!is_zero(off)) return 3;
  int grown = odd(a) ? odd(b) ? 2 : 1 : odd(b) ? 0 : 3;
  if (grown == 3) return 3;

  fastp_mul(g, size, n, c->words);
  if (grown == 2) {
    fastp_add(size, n, c->constants + SLOT * ONE);
    shift_right(size, 1);
    fastp_add(g, g, size);
  }
  fastp_reduce(g, g, n);
  set_bit(begun, columns + 1); /* what the start comes to */
  fastp_sub(k, a, begun);
  signs(k, power);
  signs(minus, power);
  shift_left(size, minus, h);
  fastp_add(both, k, size);
  return grown;
}

/* half_size compares [2·k1]G + [2·k2]A with R, by scalars of half the size. For u ≡ v·2·k2 the two are equal if and only if
 * [v·2·k1]G + [u]A − [v]R is the point at infinity, since n is prime and 0 < |v| < n. The teeth of A and R take odd
 * scalars. So 1 is added to u if it is even, else to −v if that is even, else to the scalar of G, and the sum has to be
 * the point whose scalar has grown. It returns DIFFERENT too if A or R is not on the curve. */
static int half_size(const curve *c, const fastp_extra *e, memory *m, const uint8_t *A, const uint8_t *R, const uint64_t *k1,
    const uint64_t *k2) {
  uint64_t u[2][9], v[2][9] = {{0}, {1}}, k[9];
  if (share(c, e, m, A, SHARES) || share(c, e, m, R, SHARES + 1)) return DIFFERENT;
  bases(c, e, m);
  fastp_add(k, k2, k2);
  fastp_reduce(k, k, SLOT_AT(m, N));
  memcpy(u[0], SLOT_AT(m, N), 72);
  memcpy(u[1], k, 72);
  shorten(u, v, 3 * columns_once(c));
  memcpy(SLOT_AT(m, T2), k1, 72);
  int grown = short_pair(c, SLOT_AT(m, T2), SLOT_AT(m, T1), u[1], v[1], k);
  if (grown == 3) return UNKNOWN;
  run_extra(c, e, HALVES, m, 0, 0);
  fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
  run_extra(c, e, HALVES_SUM, m, 0, 0);
  if (grown == 2) set_generator(c, m, T0);
  else set_point(c, m, T0, grown ? R : A);
  return equal_to(c, e, m);
}

int fastp_verify_even(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, const uint8_t *point,
    const uint8_t *digest, size_t length, const uint8_t *signature) {
  const curve *c = extended(storage, e);
  if (!c) return 1;
  memory *m = memory_of(c, w);
  uint64_t k1[9], k2[9];
  uint8_t R[132], even[67] = {2};
  if (scalars(c, m, digest, length, signature)) return 1;
  memcpy(k1, SLOT_AT(m, T2), 72);
  memcpy(k2, SLOT_AT(m, T1), 72);
  memcpy(even + 1, signature, (size_t)c->size);
  if (!lift(c, e, m, 0, R, even, 1) && half_size(c, e, m, point, R, k1, k2) == SAME) return 0;
  return fastp_verify(storage, w, point, digest, length, signature);
}

/* halved reads a number below n, and multiplies it by by/2^(64·words). */
static int halved(const curve *c, uint64_t *k, const uint8_t *bytes, const uint64_t *by) {
  fastp_set_bytes(k, bytes, c->size);
  if (!under(k, c->constants + SLOT * N)) return 1;
  fastp_mul(k, by, c->constants + SLOT * N, c->words);
  return 0;
}

int fastp_check_claim(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, const uint8_t *claim) {
  const curve *c = extended(storage, e);
  if (!c) return 1;
  memory *m = memory_of(c, w);
  const uint8_t *A = claim, *R = claim + 2 * c->size;
  uint64_t k1[9], k2[9];
  if (halved(c, k1, claim + 4 * c->size, SLOT_AT(m, HALF)) || halved(c, k2, claim + 5 * c->size, SLOT_AT(m, HALF))) return 1;
  opposite(c, k2);
  int outcome = half_size(c, e, m, A, R, k1, k2);
  if (outcome != UNKNOWN) return outcome;
  /* The complete path. Both points are on the curve. For h = 0, G takes the place of A. */
  const uint64_t *u1 = k1, *u2 = k2;
  if (is_zero(k2)) u1 = k2, u2 = k1, set_generator(c, m, T0);
  else set_point(c, m, T0, A);
  comb_of(c, m, &c->shapes[ONCE], m->tables, 0);
  memcpy(SLOT_AT(m, T1), u2, 72);
  memcpy(SLOT_AT(m, T2), u1, 72);
  if (is_zero(SLOT_AT(m, T1)) || apart(c, m)) return 1;
  set_point(c, m, T0, R);
  if (equal_to(c, e, m) != SAME) return 1;
  return 0;
}

/* A batch checks [Σ w·s]G − Σ [w·h]A − Σ [w]R = O. It is a comb with one column for each bit, whose teeth are G, the keys
 * (each once) and the R, seven to a table; each table makes a row. A weight is Σ ±2^i over the places of the two lowest
 * bands, with the random bits as its first 128 signs, so that different bits give different weights modulo n. Spare
 * claims fill the last table of R, and their R with the scalar 0 that of the keys. The sum of the columns starts at 2G,
 * as that of a kept comb, so that it meets a column only through a relation among the points. The scalar of G is such
 * that it has to end at G. */
enum { GROUP = 83, MOST = 2 * (GROUP + 1) };
typedef struct ALIAS { uint64_t tables[MOST / 7 * ENTRIES * 22], half[GROUP + 1][9], key[GROUP + 1][2][9]; } room;
/* An entry has at most 22 words (tests/public_test.c), and tables are made three or four at a time. */
typedef char room_size[sizeof(room) <= sizeof(fastp_room) && MOST / 7 % 3 == 0 && MOST / 7 % 4 == 0 ? 1 : -1];

/* spread copies count numbers from place at of the claims, or of the spare claims if at is negative: from place ~at. */
static void spread(const curve *c, const fastp_extra *e, uint8_t *to, const uint8_t *claims, int at, int count) {
  const uint8_t *from = at < 0 ? ((const extra *)e)->spare + ~at : claims + at;
  for (int i = 0; i < count; i++)
    for (int k = 0; k < c->size; k++) to[APART * i + k] = from[c->size * i + k];
}
static int spare_at(int v, int offset) { return ~(SPARE_BYTES * v + offset); }

static int same_key(uint64_t a[2][9], memory *m) {
  uint64_t d = 0;
  for (int i = 0; i < 9; i++) d |= (a[0][i] ^ SLOT_AT(m, T0)[i]) | (a[1][i] ^ SLOT_AT(m, T1)[i]);
  return !d;
}

/* tables makes count tables, at most side(c), from number i on. */
static void tables(const curve *c, const fastp_extra *e, memory *m, room *r, const uint8_t *claims, const int *point, int i,
    int count) {
  uint8_t teeth[4 * 7 * 2 * APART] = {0};
  for (int j = 0; j < 7 * side(c); j++)
    spread(c, e, teeth + 2 * APART * j, claims, j < 7 * count ? point[7 * i + j] : spare_at(j % 7 + 1, 2 * c->size), 2);
  memcpy(SLOT_AT(m, T3), c->b, 72);
  run_extra(c, e, HEADS, m, teeth, 0);
  for (int j = 0, at = 0, n; at < ENTRIES * count; j++, at += n) {
    n = ENTRIES * side(c) - at < band(c) ? ENTRIES * side(c) - at : band(c);
    run_extra(c, e, TABLES + j, m, 0, 0);
    field_of(c)->table(m->w, part(c, SUM_X, n), part(c, SUM_Y, n), r->tables, ENTRIES * i + at, 0, 0);
  }
}

/* columns reads row i in the band from byte low on. */
static void columns(const curve *c, const fastp_extra *e, memory *m, room *r, uint8_t sign_bytes[][APART], int i, int low) {
  int bytes = band(c) / 8, rest = bytes - PIECE_BYTES;
  uint8_t piece[2][7 * PIECE_BYTES];
  for (int v = 0; v < 7; v++) {
    const uint8_t *end = sign_bytes[7 * i + v] + c->size - low;
    memcpy(piece[0] + PIECE_BYTES * (6 - v), end - PIECE_BYTES, PIECE_BYTES);
    memcpy(piece[1] + rest * (6 - v), end - bytes, (size_t)rest);
  }
  fastp_set_bytes(SLOT_AT(m, T0), piece[0], 7 * PIECE_BYTES), fastp_set_bytes(SLOT_AT(m, T1), piece[1], 7 * rest);
  run_extra(c, e, PIECES, m, 0, 0);
  field_of(c)->pick(m->w, part(c, i ? NEXT_X : SUM_X, band(c)), part(c, i ? NEXT_Y : SUM_Y, band(c)),
      r->tables + i * ENTRIES * field_of(c)->entry, ENTRIES, 0);
}

int fastp_group(const curve *c, const fastp_extra *from, fastp_work *w, fastp_room *space, const uint8_t *claims,
    const uint8_t *random, int count) {
  const extra *e = (const extra *)from;
  memory *m = memory_of(c, w);
  room *r = (room *)space;
  uint8_t sign_bytes[MOST][APART] = {{0}}, claim[6 * APART] = {0}; /* the signs of each tooth, big-endian */
  int point[MOST], key_of[GROUP], size = c->size, keys = 1;
  uint64_t wide = ~m->w[PACE] & widened(c);
  point[0] = spare_at(0, 2 * size);
  for (int i = 0; i < count; i++) {
    int j = 1;
    spread(c, from, claim, claims, 6 * size * i, 6);
    if (run_extra(c, from, RANGE, m, claim, 0)) return DIFFERENT;
    while (j < keys && !same_key(r->key[j], m)) j++;
    if (j == keys) {
      point[keys++] = 6 * size * i;
      memcpy(r->key[j][0], SLOT_AT(m, T0), 72), memcpy(r->key[j][1], SLOT_AT(m, T1), 72);
    }
    key_of[i] = j;
  }
  /* half[j] gathers half the scalar of key j, and T2 minus that of G. The weight is −u, so that R has the random bits as
   * signs. */
  int rows = (keys + 6) / 7, all = rows + (count + 6) / 7;
  memset(r->half, 0, sizeof r->half);
  memset(SLOT_AT(m, T2), 0, 72);
  memcpy(SLOT_AT(m, T3), e->weigh[0], 72), memcpy(SLOT_AT(m, BY), e->weigh[1], 72);
  uint8_t zeros[16];
  for (int k = 0; k < 16; k++) zeros[k] = e->spare[5 * size + k]; /* an h; spare claims need no random bytes */
  for (int i = 0; i < 7 * (all - rows); i++) {
    int j = i < count ? key_of[i] : 0, v = i % 7 + 1;
    spread(c, from, claim, claims, i < count ? 6 * size * i : spare_at(v, 0), 6);
    memcpy(SLOT_AT(m, T1), r->half[j], 72);
    execute(c, e->store + e->start[WEIGH], m, 0, claim, i < count ? random + 16 * i : zeros, 0);
    memcpy(r->half[j], SLOT_AT(m, T1), 72);
    point[7 * rows + i] = i < count ? 6 * size * i + 2 * size : spare_at(v, 2 * size);
    if (i < count) memcpy(sign_bytes[7 * rows + i] + size - 16, random + 16 * i, 16);
  }
  fastp_sub(SLOT_AT(m, T0), SLOT_AT(m, N), SLOT_AT(m, T2));
  fastp_add(SLOT_AT(m, T0), SLOT_AT(m, T0), e->end);
  fastp_reduce(r->half[0], SLOT_AT(m, T0), SLOT_AT(m, N));
  memcpy(SLOT_AT(m, T1), e->offset, 72);
  for (int j = 0; j < 7 * rows; j++) {
    if (j >= keys) point[j] = spare_at(j % 7 + 1, 2 * size);
    memcpy(SLOT_AT(m, T0), r->half[j], 72);
    run_extra(c, from, SIGNS, m, 0, sign_bytes[j]);
  }

  m->w[PACE] |= wide; /* but not for JOIN, which has four lanes to fill */
  run_extra(c, from, OPEN, m, 0, 0);
  for (int i = 0; i < all; i += side(c)) tables(c, from, m, r, claims, point, i, all - i < side(c) ? all - i : side(c));
  const shape *kept = &c->shapes[PUBLIC];
  m->w[DIGITS_AT] = 0;
  field_of(c)->pick(m->w, elem(result, 0), elem(result, 1), c->store + c->base[PUBLIC] + kept->at[kept->count], 1, 0);
  for (int low = size - band(c) / 8; low >= 0; low -= band(c) / 8) {
    for (int i = 0; i < (8 * low < WEIGHT_BANDS * band(c) ? all : rows); i++) {
      columns(c, from, m, r, sign_bytes, i, low);
      if (i) run_extra(c, from, ROW, m, 0, 0);
    }
    m->w[PACE] ^= wide;
    run_extra(c, from, JOIN, m, 0, 0);
    m->w[PACE] ^= wide;
  }
  run_extra(c, from, CLOSE, m, 0, 0);
  if (!is_zero(SLOT_AT(m, T0))) return DIFFERENT;
  if (is_zero(SLOT_AT(m, T1))) return UNKNOWN;
  set_generator(c, m, T0);
  return equal_to(c, from, m);
}

/* some checks up to GROUP claims. */
static int some(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, fastp_room *r, const uint8_t *claims,
    const uint8_t *random, int count) {
  const curve *c = (const curve *)storage;
  int outcome = fastp_group(c, e, w, r, claims, random, count);
  for (int i = 0; i < count && outcome == UNKNOWN; i++)
    if (fastp_check_claim(storage, e, w, claims + 6 * c->size * i)) return 1;
  return outcome == DIFFERENT;
}

int fastp_check_claims(const fastp_curve *storage, const fastp_extra *e, fastp_work *w, fastp_room *r, const uint8_t *claims,
    const uint8_t *random, size_t count) {
  size_t size = size_of(storage, e);
  if (!size) return 1;
  for (size_t n; count > 0; claims += 6 * size * n, random += 16 * n, count -= n) {
    n = count / ((count + GROUP - 1) / GROUP);
    if (some(storage, e, w, r, claims, random, (int)n)) return 1;
  }
  return 0;
}
