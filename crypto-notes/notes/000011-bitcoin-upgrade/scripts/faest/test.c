// Tests for FAEST, NAEST and our variant of it. The two builds must print the same output.
//   python3 crt.py 11 7 17 8 13 10 19 3 17 12 16 1 16 16 8 16
//   gcc -O3 -maes -mpclmul -mavx2 -mbmi -mbmi2 test.c -lcrypto -o test_optimized
//   gcc -O3 -DPORTABLE test.c -lcrypto -o test_portable
// With an argument n, the long loops try only every n-th case.
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/aes.h>
#include <openssl/evp.h>
#include "voleith.h"

// ---- A slow, literal VOLE commitment, on OpenSSL's AES and SHAKE and bit-serial arithmetic ----

static void ref_aes(const u8 *key, const void *in, u8 *out) { AES_KEY k; AES_set_encrypt_key(key, 128, &k), AES_encrypt(in, out, &k); }
static void ref_hash(u8 *out, int len, u8 domain, const void *in, size_t n) {
  EVP_MD_CTX *c = EVP_MD_CTX_new();
  EVP_DigestInit(c, EVP_shake128()), EVP_DigestUpdate(c, in, n), EVP_DigestUpdate(c, &domain, 1);
  EVP_DigestFinalXOF(c, out, len), EVP_MD_CTX_free(c);
}
static void ref_prg(u8 *out, int blocks, const u8 *seed, const u8 *iv, u32 tweak) {
  FOR(i, blocks) { u32 x[4]; memcpy(x, iv, 16), x[0] += i, x[3] += tweak, ref_aes(seed, x, out + 16 * i); }
}
static void ref_muladd(u8 *out, const u8 *a, int a_bits, const u8 *b, int len, int modulus) {
  u8 t[48];
  memcpy(t, b, len);
  FOR(i, a_bits) {
    int carry = 0;
    FOR(j, len) out[j] ^= bit(a, i) * t[j], carry |= t[j] << 1, t[j] = carry, carry >>= 8;
    if (carry) t[0] ^= modulus, t[1] ^= modulus >> 8;
  }
}
static void compare_with_reference(scheme *s) {
  u8 sig[MAX_SIGNATURE] = {0}, iv[16], key[48], com[32], expected[32], digests[MAX_TAU][32];
  u8 *tree = calloc(2 * s->leaves, 16), *coms = malloc(96 << s->depth), *seen = calloc(2 * s->leaves, 1);
  tree[0] = 7, vole_commit(s, load(tree), sig, (u8[32]){0}, NULL, com);
  ref_hash(iv, 16, H4, (u8[48]){0}, 48), ref_hash(key, 48, H0, iv, 16);
  FOR(n, s->leaves - 1) ref_prg(tree + 16 * (2 * n + 1), 2, tree + 16 * n, iv, n);
  FOR(i, s->tau) {
    u8 x[64], r[sizeof(column)], u[sizeof(column)] = {0}, v[21][sizeof(column)] = {0};
    FOR(j, 1 << depth_of(s, i)) {
      u8 *leaf = tree + 16 * (leaf_node(s, i, j) - 1);
      assert(!seen[leaf_node(s, i, j)]++);
      ref_prg(x, 4, leaf, iv, i + s->leaves - 1);
      if (!s->rel->em) ref_muladd(x + 16, x, 128, key, 48, 0x100d);
      memcpy(coms + j * s->com_len, s->rel->em ? x : x + 16, s->com_len);
      ref_prg(r, s->blocks, s->rel->em ? leaf : x, iv, i + (1u << 31));
      FOR(b, 16 * s->blocks) { u[b] ^= r[b]; FOR(d, depth_of(s, i)) v[d][b] ^= (j >> d & 1) * r[b]; }
    }
    assert(!memcmp(u, s->u[i], 16 * s->blocks));
    FOR(d, depth_of(s, i)) assert(!memcmp(v[d], s->v[first_column(s, i) + d], 16 * s->blocks));
    ref_hash(digests[i], 32, H1, coms, s->com_len << depth_of(s, i));
  }
  ref_hash(expected, 32, H1, digests, 32 * s->tau);
  assert(!memcmp(com, expected, 32));
  u32 hashes[MAX_GATES];
  hash_gates(s, ZERO, hashes);
  FOR(e, s->gates) {
    u8 in[36] = {0};
    memcpy(in, iv, 16), memcpy(in + 16, &e, 4);
    FOR(j, 128) FOR(b, 16) in[20 + b] ^= bit(&s->gate[e].g, j) * ((u8 *)s->v[j])[b];
    ref_hash(expected, 4, H5, in, 36), assert(!memcmp(hashes + e, expected, 4));
  }
  free(tree), free(coms), free(seen);
}

static void ref_f(int em, const u8 *k, const u8 *x, u8 *y) {
  ref_aes(em ? x : k, em ? k : x, y);
  if (em) FOR(i, 16) y[i] ^= k[i];
}
static const u8 *X_of(const witness *w) { return w->w + w->len - 144; }  // in the three-call relations

// Whether the secrets in "w" yield "key", computed without primitives.h.
static int ref_relation(const relation *rel, const witness *w, const u8 *key) {
  u8 X[16], y[32];
  const u8 *k = w->w, *J = w->w + 16;
  if (rel->run == run_variant) {
    u8 s[16] = {0};
    FOR(i, salt_bits) s[i / 8] |= X_of(w)[i / 8] & 1 << i % 8;
    ref_aes(k, s, X);
    FOR(b, 2) ref_f(rel->em, J, key + 16 * b, y + 16 * b), ref_muladd(y + 16 * b, X, 128, key + 32 + 16 * b, 16, 0x87);
    return !((k[0] | J[0]) & 3) && !memcmp(X, X_of(w), 16) && !memcmp(y, key + 64, 32);
  }
  ref_f(rel->em, k, rel->run == run_faest ? key : X0, X);
  if ((k[0] & 3) == 3) return 0;
  if (rel->run == run_faest) return !memcmp(X, key + 16, 16);
  if (rel->run == run_naest2) return ref_f(rel->em, X, key, y), !memcmp(y, key + 16, 16);
  FOR(b, 2) { ref_aes(J, X, y + 16 * b); FOR(i, 16) X[i] ^= OFFSET[i]; }
  return !memcmp(y, key, 32);
}

// ---- Tests ----

static int step = 1;
#define SOME(i, n) for (int i = 0; i < (int)(n); i += step)
#define TRIED(n) (((n) + step - 1) / step)

static u8 sig[MAX_SIGNATURE], secret[48], key[96], text[32], rho[16];
static const span msg = {text, 32};
static int valid(scheme *s, const u8 *k) {  // on a copy of the exact size, so that sanitizers see any overrun
  u8 *copy = memcpy(malloc(s->size), sig, s->size);
  int ok = verify(s, copy, k, msg);
  return free(copy), ok;
}
static int malformed(scheme *s, const u8 *k) { u8 unused[16]; return !recompute_challenge(s, sig, k, msg, unused); }
static int accepted(scheme *s, const witness *w, const u8 *k) {
  HASH(rho, 16, 102, {rho, 16}), sign(s, sig, w, k, msg, rho, 0);
  return valid(s, k);
}
static void hex(const char *label, const u8 *p, int n) { printf("%s", label); FOR(i, n) printf("%02x", p[i]); puts(""); }

// Signatures by FAEST's reference code, version 3.0.3: three for each of 128s, 128f, EM-128s and EM-128f.
// Each vector holds k, x, rho, the first 8 bytes of SHAKE128(signature), and the message.
static void known_answers(void) {
  int sets[][4] = {{0, 11, 7, 102}, {0, 17, 8, 108}, {1, 11, 7, 103}, {1, 17, 8, 105}};
  const char *vectors[12] = {
      "0809aae8f50f04cfca3a71b048af6bdb 81caca50411b716ecf8af7a7affa2275 00000000000000000000000000000000 e17f1e7a0b020e80",
      "082e9fb68a9ef74c208590261d90931e e9718190e6dab5576be406f2e0215ea9 79f3b3ae0f043f635865cb90103ae056 07cff42dbeb3a047 61626331323873",
      "425b8e7ae8c26ae2363e51c5673190e0 3d7e54abc2ed1d2a41eb4d94357bed4f 7ae6adc1fcb5126daafc7678e18be5f6 b6b9bf33430eee2d "
      "38aa60b1b7dc67870a22dadd9c3d22addce0d0c41086fff0f40df8968b0cb21cf3",
      "8625b78e659a9412dbaf3db2ba0be944 663c6afcd64c78bdc2aaea1466c72ccb 00000000000000000000000000000000 87f7981c6641c605",
      "4dc63c8411b6622606914490e7808e29 fd9ceec6f1d5b92f7dc14e73a9b1724c ef0a7d5e82692917f87325da56976a3c 6f6d6f3f6b261cc2 61626331323866",
      "0d8210d2e239c3e16e2fedbbafe009a1 d63298f2a6c15bb90721670007cbc638 9b9abd94f4bb97e991a574a929e6c99d 590c69cff3828b42 "
      "49b1af88a6e339f9029d264bb12b944be058c04a6e1b95f44b82d8295ecf9a969d",
      "555aff0c8890b790eb47b3d5b5dff484 794dd5ff4657703be9d7b2a31d7cb2c8 00000000000000000000000000000000 3ef7c452af75f45b",
      "35fa650bbf4daf1323bda64302ce3370 e802bb5786ba7052ca1cc7b18c5f33d9 dfdb88bc6c6670b204b6de9af3912768 357aa3b528258fd9 616263454d2d31323873",
      "fadc1a65e49ad1b2c17ae92bd4f1f906 8c2bca89301e7ca9f4c02334ee3f337f 2ce15f8366a4c6f0b9b742ddbd156a95 862bd3191412f886 "
      "953664b0277d578d35c894f4707e44174574aa3b002b13b448e397eaeba5598096",
      "257b3b7f89c37cd4c19267389333671d 4b6cf0b2efd952911950caf2c57d3b0d 00000000000000000000000000000000 3465bf716523015a",
      "88d2ec64b86e7e304e1726656d9f01f8 47e85afdc82646a33117e67f4dec6b20 95b8deba5b95e378091b614703434095 fdd9c16e89718ca6 616263454d2d31323866",
      "c2844edefc338d7424ec4830a581c099 3979184252c90eb1747bb139589a8148 521c8337ff9ac76a2942f121565c743e c510bb3d9d588b6c "
      "c0cb93cb770fd8d8fb1014de98ce31b51315d4010a886295eb72cfbab8d22b7332"};
  FOR(n, 12) {
    int *p = sets[n / 3], len = 0, used;
    scheme *s = scheme_new(RELATIONS + p[0], p[1], p[2], p[3]);
    u8 v[96], digest[8];
    witness w = {0};
    shake h = {0};
    for (const char *at = vectors[n]; sscanf(at, " %2hhx%n", v + len, &used) == 1; at += used) len++;
    span m = {v + 56, len - 56};
    memcpy(key, v + 16, 16), s->rel->run(s->rel->em, &w, v, key), sign(s, sig, &w, key, m, v + 32, 0);
    absorb(&h, sig, s->size), squeeze(&h, digest, 8);
    assert(!memcmp(digest, v + 48, 8) && verify(s, sig, key, m));
    scheme_free(s);
  }
  puts("All 12 known answers from FAEST's reference code match.");
}

static void honest_signatures(void) {
  // The first four sizes are those of the specification's Table 3.2, and the other two are nazirk's estimates for NAEST.
  int sets[][5] = {{0, 11, 7, 102, 4066}, {0, 17, 8, 108, 5170}, {1, 11, 7, 103, 3466}, {1, 17, 8, 105, 4170},
                   {2, 11, 7, 102}, {2, 17, 8, 108}, {3, 11, 7, 103}, {3, 17, 8, 105},
                   {1, 13, 10, 100}, {0, 19, 3, 105}, {1, 17, 12, 105}, {1, 16, 1, 110}, {1, 16, 16, 110}, {1, 8, 16, 110},
                   {4, 11, 7, 102}, {4, 17, 8, 108, 7210}, {5, 11, 7, 103}, {5, 17, 8, 105},
                   {6, 11, 7, 102}, {6, 17, 8, 108, 8570}, {7, 11, 7, 103}, {7, 17, 8, 105}};
  FOR(n, sizeof sets / sizeof *sets) {
    int *p = sets[n];
    scheme *s = scheme_new(RELATIONS + p[0], p[1], p[2], p[3]);
    witness w;
    u8 digest[8] = {0};
    assert(!p[4] || s->size == p[4]);
    compare_with_reference(s);
    SOME(i, 50) {
      test_key(s->rel, i, secret, key, &w);
      assert(ref_relation(s->rel, &w, key) && accepted(s, &w, key));
      HASH(digest, 8, 0, {digest, 8}, {sig, s->size});
    }
    FOR(i, 14) sig[s->chall_at + i] ^= 1, assert(!valid(s, key)), sig[s->chall_at + i] ^= 1;  // mostly too many nodes
    FOR(m, MASKS) for (int e = s->gates; e % 8; e++)  // padding bits, set before they are hashed
      s->fault = 8 * (s->gates_at + m * s->gate_bytes) + e + 1, assert(!accepted(s, &w, key) && malformed(s, key));
    printf("%-11s (%d, %2d, %d): %d gates, %d bytes; %d", s->rel->name, p[1], p[2], p[3], s->gates, s->size, TRIED(50));
    hex(" keys sign and verify, digest ", digest, 8), scheme_free(s);
  }
}

static factor points[2];
static void primitives(void) {
  static leaf_key leaf;
  FOR(i, sizeof points) ((u8 *)points)[i] = i * 2654435761u >> 24;  // Tables do not depend on what their memory held.
  FOR(i, sizeof leaf) ((u8 *)&leaf)[i] = i * 2654435761u >> 24;
  FOR(i, 100) {
    u8 x[112];
    block c[3];
    HASH(x, 112, 0, {&i, 4}), memcpy(c, x + 64, 48), leaf_hash_init(&leaf, x + 16), leaf_hash(&leaf, load(x), c);
    ref_muladd(x + 64, x, 128, x + 16, 48, 0x100d), assert(!memcmp(c, x + 64, 48));
  }
  FOR(i, 10000) {
    u8 x[32], p[16] = {0};
    HASH(x, 32, 0, {&i, 4}), ref_muladd(p, x, 128, x + 16, 16, 0x87), factor_init(points, load(x));
    assert(equal(load(p), mul(load(x), load(x + 16))) && equal(load(p), scale(points, load(x + 16))));
    if (i < 100) store(x + 16, invert(load(x))), memset(p, 0, 16), ref_muladd(p, x, 128, x + 16, 16, 0x87), assert(equal(load(p), ONE));
  }
  FOR(i, 128) {
    u8 x[16] = {0};
    x[i / 8] = 1 << i % 8, assert(!equal(load(x), ZERO) && equal(mul(load(x), invert(load(x))), ONE));
  }
  u8 ones[16], out[32];  // Counters wrap within their 32-bit words.
  memset(ones, 255, 16);
  FOR(i, 32) {
    u32 x[4] = {(1u << i) - 1, -1, -1, (1u << (31 - i)) - 1};
    assert(equal(counter(load(ones), 1u << (31 - i), 1u << i), load(x)));
  }
  FOR(len, 3 * RATE) {  // every length, with shorter inputs in the later lanes
    u8 data[LANES][5 * RATE], *in[LANES], digests[LANES][32];
    size_t lens[LANES];
    FOR(l, LANES) { FOR(i, sizeof *data) data[l][i] = i * i + l + len; in[l] = data[l], lens[l] = len / (l + 1); }
    HASH(digests[0], 32, H1, {data[0], len / 3}, {data[0] + len / 3, len - len / 3});
    ref_hash(out, 32, H1, data[0], len), assert(!memcmp(out, digests[0], 32));
    hash_lanes(digests, H1, in, lens, LANES);
    FOR(l, LANES) ref_hash(out, 32, H1, data[l], lens[l]), assert(!memcmp(out, digests[l], 32));
  }
  puts("Products, inverses and hashes match OpenSSL's or a bit-serial computation. Counters wrap within their words.");
}

static void sbox_constraints(void) {
  FOR(a, 256) FOR(out, 256) {
    checker c = {.key = points, .delta = ONE};
    byte x = known(&c, a), y = known(&c, out);
    check_sbox(&c, x, y);
    assert(equal(c.h0, ZERO) == (out == SBOX[a]));
    assert(equal(sbox_forward(x), value(known(&c, out ^ 0x63))) == (out == SBOX[a]));
    assert(equal(sbox_backward(&c, y), value(x)) == (out == SBOX[a]));
  }
  puts("All three S-box encodings accept exactly the 256 correct pairs.");
}

// A signer who commits to one wrong correction bit passes only if the challenge leaves it unused.
static void wrong_corrections(void) {
  scheme *s = scheme_new(RELATIONS + 1, 19, 3, 120);
  witness w;
  opening o;
  int caught = 0;
  test_key(s->rel, 1, secret, key, &w);
  SOME(i, 8 * s->u_at) {
    s->fault = i + 1;
    int ok = accepted(s, &w, key), e = (i - 8 * s->gates_at) % (8 * s->gate_bytes);
    opening_size(s, sig + s->chall_at, &o);
    assert(ok == (i < 8 * s->gates_at ? !o.index[1 + i / 8 / w.len] : e < s->gates && !dot(&s->gate[e].g, sig + s->chall_at)));
    caught += !ok;
  }
  s->fault = 0;

  // These signatures break one rule each: an unused node slot is not zero, the challenge's grinding bits
  // are not zero, or they are zero in the signature but not in the hash.
  assert(accepted(s, &w, key) && opening_size(s, sig + s->chall_at, &o) < s->t_open);
  for (int at = s->nodes_at + 16 * opening_size(s, sig + s->chall_at, &o); at < s->chall_at; at++)
    sig[at] = 1 << at % 8, assert(!valid(s, key) && malformed(s, key)), sig[at] = 0;
  for (s->top = 7; s->top; s->top--) assert(!accepted(s, &w, key) && malformed(s, key));
  s->start = 0xfedcba98, assert(accepted(s, &w, key));  // The verifier accepts any counter.
  s->start = 0;
  FOR(i, 20) {  // The search stops at its limit.
    u8 in[56] = {i};
    u64 chall[2];
    u32 limit = grind(s, in, s->rows, -LANES, chall, &o) / LANES * LANES;
    assert(grind(s, in, s->rows, limit, chall, &o) == limit);
  }
  int lucky = 0;
  scheme_free(s), s = scheme_new(RELATIONS + 1, 19, 3, 140);  // room for any opening
  FOR(i, 40) HASH(rho, 16, 102, {&i, 4}), assert(sign(s, sig, &w, key, msg, rho, 1) == 1), lucky += valid(s, key);
  assert(lucky > 0 && lucky < 15);
  printf("Wrong correction bits: all %d that the challenge used were rejected (of %d).\n", caught, TRIED(8 * s->u_at));
  printf("Unused slots or grinding bits that are not zero: rejected. Without grinding, %d of 40 signatures pass.\n", lucky);
  scheme_free(s);
}

// Challenges with few bits set give short openings. After any other opening, the first unused slot is still checked.
static void short_openings(void) {
  scheme *s = scheme_new(RELATIONS + 1, 11, 7, 103);
  u8 *chall = sig + s->chall_at, r[6];
  opening o;
  FOR(i, 20000) {
    HASH(r, 6, 103, {&i, 4}), memset(chall, 0, 16), memset(sig + s->nodes_at, 0, 16 * s->t_open);
    FOR(j, r[0] % 4) chall[r[1 + j] % 121 / 8] |= 1 << r[1 + j] % 121 % 8;
    if (r[4] % 2) FOR(j, 11) chall[(11 * j + r[5] % 11) / 8] |= 1 << (11 * j + r[5] % 11) % 8;
    int used = opening_size(s, chall, &o);
    if (used < s->t_open) sig[s->nodes_at + 16 * used] = 1, assert(malformed(s, key));
  }
  scheme_free(s);
}

// Makes a witness and key from a secret and a fault. For our variant it varies k until X starts with
// the salt, so that a wrong salt cannot be the reason for a rejection.
static void rerun(const relation *rel, witness *w, int fault, const u8 *from, u8 *to) {
  u8 copy[48];
  memcpy(copy, from, 48), memcpy(to, key, 96);
  do *w = (witness){.fault = fault}, rel->run(rel->em, w, copy, to), HASH(copy + 8, 8, 0, {copy, 16});
  while (rel->run == run_variant && salt(X_of(w)) != salt(copy + 32));
}

static void dishonest_signatures(const relation *rel) {
  scheme *s = scheme_new(rel, 19, 3, 120);  // a small tree, for speed; it is still a 128-bit set
  witness w, bad;
  u8 other[96], wrong[48];
  salt_bits = 6;  // to keep rerun fast
  test_key(rel, 1, secret, key, &w);
  checker c = {.next = s->rows, .key = points, .count = 8 * w.len};
  rel->check(rel->em, &c, key);
  printf("%s: %d witness bits, %d constraints\n", rel->name, 8 * w.len, c.count);

  // Corrupt one witness bit, and recompute everything after it, including the public key. Only
  // the constraints at that point can then fail, so a missing one would let a false statement pass.
  int rejected = 0;
  SOME(i, 8 * w.len) {
    rerun(rel, &bad, i + 1, secret, other);
    int holds = ref_relation(rel, &bad, other);
    if (rel->run != run_variant) assert(!memcmp(bad.w, w.w, i / 8) && (bad.w[i / 8] ^ w.w[i / 8]) == 1 << i % 8);
    assert(accepted(s, &bad, other) == holds);
    rejected += !holds;
    // Also flip that bit alone.
    bad = w, bad.w[i / 8] ^= 1 << i % 8;
    assert(!accepted(s, &bad, key));
  }
  printf("  propagated faults: all %d false statements rejected, all %d true ones accepted\n", rejected, TRIED(8 * w.len) - rejected);
  puts("  lone witness flips: all rejected");

  SOME(i, 8 * rel->key_len) memcpy(other, key, 96), other[i / 8] ^= 1 << i % 8, assert(!accepted(s, &w, other));
  FOR(low, 4) {
    memcpy(wrong, secret, 48), wrong[0] |= low, rerun(rel, &bad, 0, wrong, other);
    assert(accepted(s, &bad, other) == (rel->key_len == 32 ? low != 3 : low == 0));
    if (rel->run != run_variant) continue;
    memcpy(wrong, secret, 48), wrong[16] |= low, rerun(rel, &bad, 0, wrong, other);
    assert(accepted(s, &bad, other) == (low == 0));
  }
  puts("  proofs for an altered public key, or with forbidden low bits of a secret: rejected");

  if (rel->run != run_faest) {  // A viewer tries to sign with a guessed k.
    int tail = rel->run == run_naest2 ? w.len / 2 : 144;
    SOME(i, 100) {
      memcpy(wrong, secret, 48), HASH(wrong, 16, 0, {&i, 4}), wrong[0] &= ~3, bad = (witness){0};
      rel->run(rel->em, &bad, wrong, other);
      memcpy(bad.w + w.len - tail, w.w + w.len - tail, tail);
      assert(!accepted(s, &bad, key));
    }
    memcpy(other, key, 96), memcpy(wrong, secret, 48), *(rel->run == run_naest3 ? wrong + 16 : other) ^= 1;
    bad = (witness){0}, rel->run(rel->em, &bad, wrong, other);
    assert(accepted(s, &bad, other) && !verify(s, sig, key, msg));
    puts("  proofs from a viewer's values and a wrong k, or for another address of the wallet: rejected");
  }

  assert(accepted(s, &w, key));
  SOME(i, 256) text[i / 8] ^= 1 << i % 8, assert(!valid(s, key)), text[i / 8] ^= 1 << i % 8;
  SOME(i, s->size) sig[i] ^= 1 << i % 8, assert(!valid(s, key)), sig[i] ^= 1 << i % 8;
  assert(verify(s, sig, key, msg));
  puts("  a change to any message bit or any signature byte: rejected");
  scheme_free(s), salt_bits = 20;
}

static void variant_checks(const relation *rel) {
  scheme *s = scheme_new(rel, 19, 3, 120);
  u8 seed[32], in[60] = "xpub/address", out[80], other[96], second[48];
  witness w = {0}, w2;
  salt_bits = 8;  // This seed's first candidate is valid, and variant.py finds the same key.
  assert(variant_keygen((u8[32]){50}, secret) == 1 && !memcmp(secret, "\xa0\x59\x5b\xcb", 4)), salt_bits = 20;
  FOR(i, 32) seed[i] = i, in[28 + i] = 32 + i;
  u32 tries = variant_keygen(seed, secret);
  ref_aes(secret, secret + 32, in + 12), ref_hash(out, 80, 0, in, 60);  // (J, r, h) = H(X, z)
  memcpy(secret + 16, out, 16), secret[16] &= ~3, memcpy(key, out + 16, 64), rel->run(rel->em, &w, secret, key);
  assert(accepted(s, &w, key));
  printf("%s with seed = 00..1f and z = 20..3f: %u tries\n", rel->name, tries);
  hex("  X ", X_of(&w), 16), hex("  y ", key + 64, 32);

  FOR(i, 129) {  // The AES input differs from salt(X) in bit i alone. The last pass changes nothing.
    if (i % step && i != salt_bits - 1 && i != salt_bits && i != 128) continue;
    AES_KEY k;
    u8 X[16];
    memcpy(second, secret, 48), memcpy(other, key, 96), w2 = (witness){0};
    for (u32 n = 0;; n++) {
      u32 guess = n % (1 << salt_bits);
      if (!guess) second[1]++, AES_set_encrypt_key(second, 128, &k);
      store(second + 32, make(guess, 0));
      if (i < 128) second[32 + i / 8] ^= 1 << i % 8;
      if (AES_encrypt(second + 32, X, &k), salt(X) == guess) break;
    }
    rel->run(rel->em, &w2, second, other), assert(accepted(s, &w2, other) == (i == 128));
  }
  puts("  an AES input that differs from salt(X) in any one bit: rejected");

  // Soundness for a key of the attacker's choice needs the whole key, and the form, inside mu.
  scheme *sibling = scheme_new(RELATIONS + 5 - (rel - RELATIONS), 19, 3, 120);
  hash_message(s, out, key, msg), hash_message(sibling, out + 32, key, msg), assert(memcmp(out, out + 32, 32));
  FOR(i, 96) key[i] ^= 1, hash_message(s, out + 32, key, msg), key[i] ^= 1, assert(memcmp(out, out + 32, 32));
  puts("  the message hash covers every byte of the address key, and the form"), scheme_free(sibling);

  // The proof's planting step. It also shows why a recipient must recompute h.
  test_key(rel, 2, second, other, &w2);
  FOR(b, 2) {
    ref_f(rel->em, secret + 16, key + 16 * b, out), ref_f(rel->em, second + 16, key + 16 * b, out + 16);
    store(key + 32 + 16 * b, mul(add(load(out), load(out + 16)), invert(add(load(X_of(&w)), load(X_of(&w2))))));
  }
  memcpy(other, key, 96), w.len = w2.len = 0, rel->run(rel->em, &w, secret, key), rel->run(rel->em, &w2, second, other);
  assert(accepted(s, &w, key) && accepted(s, &w2, key));
  puts("  with h chosen rather than hashed, two wallets can sign for one key");
  scheme_free(s);
}

int main(int argc, char **argv) {
  if (argc > 1) step = atoi(argv[1]), printf("The long loops try one case in %d.\n", step);
  if (step < 1) return 1;
  primitives_init(), relations_init();
  primitives(), known_answers(), honest_signatures(), sbox_constraints(), wrong_corrections(), short_openings();
  FOR(i, RELATION_COUNT) dishonest_signatures(RELATIONS + i);
  FOR(i, 2) variant_checks(RELATIONS + 2 + i);
}
