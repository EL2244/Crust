// The statements that signatures prove: degree-7 AES constraints (FAEST v3 specification,
// section 7), the two FAEST one-way functions, NAEST's two relations, and our variant.

// ---- AES in the clear, recording the witness ----

#define MAX_WITNESS 320
typedef struct {
  u8 w[MAX_WITNESS];
  int len;
  int fault;  // Tests only: flip bit number fault - 1, and continue from the wrong value.
} witness;

static void record(witness *t, u8 *p, int n) {
  int f = t->fault - 1 - 8 * t->len;
  if (f >= 0 && f < 8 * n) p[f / 8] ^= 1 << f % 8;
  memcpy(t->w + t->len, p, n), t->len += n;
}

INLINE int shifted(int i) { return (i + 4 * (i % 4)) % 16; }     // the byte that ShiftRows moves to i
INLINE int unshifted(int i) { return (i + 12 * (i % 4)) % 16; }  // where ShiftRows moves byte i
INLINE int below(int i, int n) { return i / 4 * 4 + (i + n) % 4; }  // n rows down in the same column

static void run_schedule(witness *t, const u8 key[16], u8 rk[176]) {
  memcpy(rk, key, 16);
  FOR(r, 10) {
    u8 *k = rk + 16 * r;
    FOR(i, 4) k[16 + i] = k[i] ^ SBOX[k[12 + (i + 1) % 4]] ^ (i ? 0 : RCON[r]);
    if (t) record(t, k + 16, 4);
    FOR(i, 12) k[20 + i] = k[4 + i] ^ k[16 + i];
  }
}
static void run_aes(witness *t, const u8 rk[176], const u8 in[16], u8 s[16]) {
  u8 b[16];
  FOR(i, 16) s[i] = in[i] ^ rk[i];
  FOR(r, 10) {
    FOR(i, 16) b[i] = SBOX[s[shifted(i)]];
    if (r % 2 && r < 9) record(t, b, 16);
    FOR(i, 16) s[i] = rk[16 * r + 16 + i] ^
        (r == 9 ? b[i] : xtime(b[i] ^ b[below(i, 1)]) ^ b[below(i, 1)] ^ b[below(i, 2)] ^ b[below(i, 3)]);
  }
}

// ---- The same computation on commitments ----
// A committed bit w is the field element v + w * delta. Each constraint is a polynomial in delta
// whose leading coefficient is zero if it holds. Constraints are hashed as they arise (ZKHash).
// Those of degree 2 come first, and raise_degree then lifts them all to degree 7.

typedef struct { block b[8]; } byte;
typedef struct {
  const block *next;  // the witness bits not yet used
  const factor *key;  // the hash's two evaluation points
  block delta, delta6, h0, h1;
  int count;
} checker;

INLINE void require_zero(checker *c, block x) {
  c->h0 = add(scale(c->key, c->h0), x), c->h1 = add(scale(c->key + 1, c->h1), x), c->count++;
}
static void raise_degree(checker *c) {
  block d2 = mul(c->delta, c->delta), d5 = mul(mul(d2, d2), c->delta);
  c->h0 = mul(c->h0, d5), c->h1 = mul(c->h1, d5), c->delta6 = mul(d5, c->delta);
}
INLINE byte sum(byte x, byte y) { UNROLL(i, 8) x.b[i] = add(x.b[i], y.b[i]); return x; }
INLINE byte known(const checker *c, u8 v) { byte x; UNROLL(i, 8) x.b[i] = when(v >> i & 1, c->delta); return x; }
static void take_public(checker *c, byte *x, const u8 *v, int n) { FOR(i, n) x[i] = known(c, v[i]); }
static void take_hidden(checker *c, byte *x, int n) { memcpy(x, c->next, n * sizeof *x), c->next += 8 * n; }

INLINE byte linear(const u8 *columns, const block *in, int n) {
  byte x;
  UNROLL(i, 8) { x.b[i] = ZERO; UNROLL(j, n) if (columns[j] >> i & 1) x.b[i] = add(x.b[i], in[j]); }
  return x;
}
static const u8 SQUARE[8] = {0x01, 0x04, 0x10, 0x40, 0x1b, 0x6c, 0xab, 0x9a},
                DOUBLE[8] = {0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b},
                UNDO_AFFINE[8] = {0x4a, 0x94, 0x29, 0x52, 0xa4, 0x49, 0x92, 0x25},
                // The S-box's linear layer, as coefficients of z, z^2, ..., z^128.
                AFFINE[8] = {0x05, 0x09, 0xf9, 0x25, 0xf4, 0x01, 0xb5, 0x8f};
static factor ZETA[8];
static void relations_init(void) {
  FOR(j, 8) { block z = ZERO; FOR(i, 8) z = add(z, when(AFFINE[j] >> i & 1, BETA[i])); factor_init(ZETA + j, z); }
}
INLINE block value(byte x) { return combine(x.b); }
INLINE void conjugates(block *out, byte x, int n) { FOR(j, n) out[j] = value(x), x = linear(SQUARE, x.b, 8); }

INLINE byte undo_affine(const checker *c, byte x) { return sum(linear(UNDO_AFFINE, x.b, 8), known(c, 0x05)); }

// The S-box without its constant 0x63. Conjugate j of 1/x is the product of the other conjugates of x.
static block sbox_forward(byte x) {
  block a[8], all[4], but_one[4];
  conjugates(a, x, 8);
  UNROLL(j, 4) {
    all[j] = mul(a[2 * j], a[2 * j + 1]);
    but_one[j] = add(scale(ZETA + 2 * j, a[2 * j + 1]), scale(ZETA + 2 * j + 1, a[2 * j]));
  }
  UNROLL(j, 2) {
    but_one[j] = add(mul(but_one[2 * j], all[2 * j + 1]), mul(but_one[2 * j + 1], all[2 * j]));
    all[j] = mul(all[2 * j], all[2 * j + 1]);
  }
  return add(mul(but_one[0], all[1]), mul(but_one[1], all[0]));
}
static block sbox_backward(const checker *c, byte out) {
  block a[7];
  conjugates(a, linear(SQUARE, undo_affine(c, out).b, 8), 7);
  return mul(mul(mul(a[0], a[1]), mul(a[2], a[3])), mul(mul(a[4], a[5]), a[6]));
}
static void check_sbox(checker *c, byte in, byte out) {  // of degree 2, for the key schedule
  block x[2], y[2];
  conjugates(x, in, 2), conjugates(y, undo_affine(c, out), 2);
  require_zero(c, add(mul(x[1], y[0]), mul(x[0], c->delta)));
  require_zero(c, add(mul(x[0], y[1]), mul(y[0], c->delta)));
}
static void check_schedule(checker *c, const byte key[16], byte rk[176]) {
  memcpy(rk, key, 16 * sizeof *key);
  FOR(r, 10) {
    byte *k = rk + 16 * r;
    take_hidden(c, k + 16, 4);
    FOR(i, 4) check_sbox(c, k[12 + (i + 1) % 4], sum(sum(k[16 + i], k[i]), known(c, i ? 0 : RCON[r])));
    FOR(i, 12) k[20 + i] = sum(k[4 + i], k[16 + i]);
  }
}
// The witness holds every second state. One round forward must meet one round backward.
// The round keys, input and output may each be hidden or public.
static void check_aes(checker *c, const byte rk[176], const byte in[16], const byte out[16]) {
  byte s[16], b[16];
  FOR(i, 16) s[i] = sum(in[i], rk[i]);
  for (int r = 0; r < 10; r += 2) {
    block m[16];
    FOR(i, 16) m[i] = sbox_forward(s[shifted(i)]);
    if (r < 8) take_hidden(c, b, 16);
    else FOR(i, 16) b[i] = sum(out[i], rk[160 + i]);
    FOR(i, 16) {  // MixColumns fixes the constant 0x63.
      block x = mul(value(sum(rk[16 * r + 16 + i], known(c, 0x63))), c->delta6);
      x = add(x, times_beta(add(m[i], m[below(i, 1)])));
      FOR(n, 3) x = add(x, m[below(i, n + 1)]);
      require_zero(c, add(x, sbox_backward(c, b[unshifted(i)])));
    }
    if (r < 8) FOR(i, 16) {
      byte d = sum(b[i], b[below(i, 1)]);
      s[i] = sum(linear(DOUBLE, d.b, 8), rk[16 * r + 32 + i]);
      FOR(n, 3) s[i] = sum(s[i], b[below(i, n + 1)]);
    }
  }
}

// ---- Relations ----
// f(k, x) is AES_k(x), or AES_x(k) + k in the Even-Mansour (EM) form.
// "run" takes the secret and the public key's random part, if it has one. It computes the rest
// of the key and the witness. "check" evaluates the constraints.

typedef struct {
  const char *name;
  int em, witness_len, key_len;
  void (*run)(int em, witness *, const u8 *secret, u8 *key);
  void (*check)(int em, checker *, const u8 *key);
} relation;

// FAEST: the secret is k, whose two low bits are not both set, and the public key is (x, f(k, x)).
static void run_faest(int em, witness *t, const u8 *secret, u8 *key) {
  u8 k[16], rk[176];
  memcpy(k, secret, 16), record(t, k, 16);
  run_schedule(em ? NULL : t, em ? key : k, rk);
  run_aes(t, rk, em ? k : key, key + 16);
  if (em) FOR(i, 16) key[16 + i] ^= k[i];
}
static void check_faest(int em, checker *c, const u8 *key) {
  byte k[16], x[16], y[16], rk[176];
  take_hidden(c, k, 16), take_public(c, y, key + 16, 16);
  require_zero(c, mul(k[0].b[0], k[0].b[1]));
  if (em) {
    u8 clear[176];
    run_schedule(NULL, key, clear), take_public(c, rk, clear, 176);
    FOR(i, 16) y[i] = sum(y[i], k[i]);
  } else {
    take_public(c, x, key, 16), check_schedule(c, k, rk);
  }
  raise_degree(c), check_aes(c, rk, em ? k : x, y);
}

// nazirk's NAEST (https://delvingbitcoin.org/t/3139) has X = f(k, X0) in every wallet. The constants, the
// EM forms and the use of FAEST's restriction on k are our choices.
static const u8 X0[16] = {0}, OFFSET[16] = {1};

static void run_f(int em, witness *t, const u8 k[16], const u8 x[16], u8 y[16]) {
  u8 rk[176];
  run_schedule(em ? NULL : t, em ? x : k, rk), run_aes(t, rk, em ? k : x, y);
  if (em) FOR(i, 16) y[i] ^= k[i];
}
// Checking y = f(k, x) for a public x takes one step before raise_degree and one after.
typedef struct { byte rk[176], in[16]; const block *states; } call;
static void begin_f(int em, checker *c, call *f, const byte k[16], const u8 x[16]) {
  u8 clear[176];
  if (em) run_schedule(NULL, x, clear), take_public(c, f->rk, clear, 176), memcpy(f->in, k, sizeof f->in);
  else check_schedule(c, k, f->rk), take_public(c, f->in, x, 16);
  f->states = c->next, c->next += 512;
}
static void finish_f(int em, checker *c, const call *f, const byte y[16]) {
  const block *next = c->next;
  byte out[16];
  FOR(i, 16) out[i] = em ? sum(y[i], f->in[i]) : y[i];
  c->next = f->states, check_aes(c, f->rk, f->in, out), c->next = next;
}

// NAEST with two calls: the secret is k, and the address key is (x, f(X, x)).
static void run_naest2(int em, witness *t, const u8 *secret, u8 *key) {
  u8 k[16], X[16];
  memcpy(k, secret, 16), record(t, k, 16);
  run_f(em, t, k, X0, X), record(t, X, 16), run_f(em, t, X, key, key + 16);
}
static void check_naest2(int em, checker *c, const u8 *key) {
  byte k[16], X[16], y[16];
  call inner, outer;
  take_hidden(c, k, 16), begin_f(em, c, &inner, k, X0);
  take_hidden(c, X, 16), begin_f(em, c, &outer, X, key);
  require_zero(c, mul(k[0].b[0], k[0].b[1])), raise_degree(c);
  take_public(c, y, key + 16, 16), finish_f(em, c, &inner, X), finish_f(em, c, &outer, y);
}

// NAEST with three calls: the secret is (k, J), and the address key is (AES_J(X), AES_J(X + OFFSET)).
static void run_naest3(int em, witness *t, const u8 *secret, u8 *key) {
  u8 k[16], J[16], X[16], rJ[176];
  memcpy(k, secret, 16), record(t, k, 16);
  memcpy(J, secret + 16, 16), record(t, J, 16);
  run_schedule(t, J, rJ), run_f(em, t, k, X0, X), record(t, X, 16);
  run_aes(t, rJ, X, key);
  FOR(i, 16) X[i] ^= OFFSET[i];
  run_aes(t, rJ, X, key + 16);
}
static void check_naest3(int em, checker *c, const u8 *key) {
  byte k[16], J[16], X[16], y[32], rJ[176];
  call inner;
  take_hidden(c, k, 16), take_hidden(c, J, 16);
  check_schedule(c, J, rJ), begin_f(em, c, &inner, k, X0), take_hidden(c, X, 16);
  require_zero(c, mul(k[0].b[0], k[0].b[1])), raise_degree(c);
  take_public(c, y, key, 32), finish_f(em, c, &inner, X), check_aes(c, rJ, X, y);
  FOR(i, 16) X[i] = sum(X[i], known(c, OFFSET[i]));
  check_aes(c, rJ, X, y + 16);
}

// Our variant (Appendix K): X = AES_k(salt(X)), where salt(X) is the first 20 bits of X, padded with zeros.
// The address key is (r_1, r_2, h_1, h_2, y_1, y_2), with y_b = f(J, r_b) + h_b * X.
// The secret is (k, J, salt(X)), and the two low bits of k and of J are zero.
static int salt_bits = 20;  // Tests lower this.
INLINE u64 salt(const void *X) { return load64(X) & ((1 << salt_bits) - 1); }

// Tries pseudorandom pairs of k and salt until one fits, and returns how many it tried.
static u32 variant_keygen(const u8 seed[32], u8 secret[48]) {
  aes8 prg, a;
  block k[8], s[8], X[8], iv = load(seed + 16);
  FOR(n, 8) k[n] = load(seed);
  aes8_keys(&prg, k);
  for (u32 i = 0;; i += 8) {
    UNROLL(n, 8) k[n] = counter(iv, 0, i + n), s[n] = counter(iv, 1, i + n);
    aes8_encrypt(&prg, k), aes8_encrypt(&prg, s);
    UNROLL(n, 8) k[n] = add(k[n], make(load64(k + n) & 3, 0)), X[n] = s[n] = make(salt(s + n), 0);
    aes8_keys(&a, k), aes8_encrypt(&a, X);
    FOR(n, 8) if (salt(X + n) == salt(s + n)) return store(secret, k[n]), store(secret + 32, s[n]), i + n + 1;
  }
}
// As in FAEST, the witness must begin with k (Chapter 17).
static void run_variant(int em, witness *t, const u8 *secret, u8 *key) {
  u8 k[16], J[16], X[16], rJ[176], y[16];
  memcpy(k, secret, 16), record(t, k, 16);
  memcpy(J, secret + 16, 16), record(t, J, 16);
  if (!em) run_schedule(t, J, rJ);
  run_f(0, t, k, secret + 32, X), record(t, X, 16);
  FOR(b, 2) {
    if (em) run_f(1, t, J, key + 16 * b, y);
    else run_aes(t, rJ, key + 16 * b, y);
    store(key + 64 + 16 * b, add(load(y), mul(load(key + 32 + 16 * b), load(X))));
  }
}
static void add_product(byte y[16], block h, const byte X[16]) {  // y += h * X, four bits of X at a time
  FOR(g, 32) {
    block column[4], subset[16] = {ZERO};
    FOR(j, 4) {
      column[j] = h, h = mul(h, make(2, 0));
      FOR(n, 1 << j) subset[(1 << j) + n] = add(subset[n], X[g / 2].b[g % 2 * 4 + j]);
    }
    FOR(i, 16) UNROLL(o, 8) {
      int n = 0;
      UNROLL(j, 4) n |= bit(column + j, 8 * i + o) << j;
      y[i].b[o] = add(y[i].b[o], subset[n]);
    }
  }
}
static void check_variant(int em, checker *c, const u8 *key) {
  byte k[16], J[16], X[16], r[16], y[16], rJ[176];
  call f;
  take_hidden(c, k, 16), take_hidden(c, J, 16);
  FOR(i, 2) require_zero(c, mul(k[0].b[i], c->delta)), require_zero(c, mul(J[0].b[i], c->delta));
  if (!em) check_schedule(c, J, rJ);
  begin_f(0, c, &f, k, (u8[16]){0}), take_hidden(c, X, 16);
  FOR(i, salt_bits) f.in[i / 8].b[i % 8] = X[i / 8].b[i % 8];  // The salt adds no witness bits or constraints.
  raise_degree(c), finish_f(0, c, &f, X);
  FOR(b, 2) {
    take_public(c, y, key + 64 + 16 * b, 16), add_product(y, load(key + 32 + 16 * b), X);
    if (em) begin_f(1, c, &f, J, key + 16 * b), finish_f(1, c, &f, y);
    else take_public(c, r, key + 16 * b, 16), check_aes(c, rJ, r, y);
  }
}

enum { RELATION_COUNT = 8 };
static const relation RELATIONS[RELATION_COUNT] = {
    {"aes", 0, 120, 32, run_faest, check_faest},
    {"em", 1, 80, 32, run_faest, check_faest},
    {"variant-aes", 0, 320, 96, run_variant, check_variant},
    {"variant-em", 1, 280, 96, run_variant, check_variant},
    {"naest2-aes", 0, 240, 32, run_naest2, check_naest2},
    {"naest2-em", 1, 160, 32, run_naest2, check_naest2},
    {"naest3-aes", 0, 320, 32, run_naest3, check_naest3},
    {"naest3-em", 1, 280, 32, run_naest3, check_naest3}};
