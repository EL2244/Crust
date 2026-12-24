/* A target for libFuzzer at one set (-DSET). The generated C and the shell on it are compiled in, with coverage and sanitizers. The binary, the
   shell on it and forge.c are loaded from the folder WORK. C and binary have to give the same reveals and reply, and the shells and OpenSSL the same
   key, signature or verdict.
   An input is: what, 32 coins, the lengths of key, signature, changes (in fours) and context in two bytes each, and these strings; the rest is the message. */
#define _GNU_SOURCE
#include "../lib.c"
#include "ml_dsa.h"
#include <dlfcn.h>
#include <openssl/evp.h>
#include <sanitizer/asan_interface.h>
#include <stdio.h>
#include <sys/mman.h>
#define JOIN(a, b, c) a##b##c
#define NAME(a, b, c) JOIN(a, b, c)
#define F(x) NAME(mldsa, SET, _##x)
#define TEXT(x) #x
#define STR(x) TEXT(x)
enum { PK = NAME(MLDSA, SET, _PK), SK = NAME(MLDSA, SET, _SK), SIG = NAME(MLDSA, SET, _SIG), K = (PK - 32) / 320, ZB = SET == 44 ? 18 : 20,
       L = SET == 44 ? 4 : SET == 65 ? 5 : 7, HINT = CT + 32 * ZB * L, LOW = SK - 416 * K, BETA = SET == 44 ? 78 : SET == 65 ? 196 : 120, ROOM = 1 << 16 };
/* what: the call, and marks. SEED: key and signature are made from the coins. MU and RAW: the message is mu or M'. FORGED: t1 = 0, see forge.c. */
enum { KEYGEN = 0, SIGN = 1, CALL = 3, SEED = 4, MU = 8, RAW = 16, QUICK = 32, DET = 64, FORGED = 128 };
typedef struct { const uint8_t *p; size_t n; } str;
typedef struct { void (*call)(int, uint8_t *const *, const uint64_t *); void (*got)(uint64_t *); } entries;
typedef struct { __typeof__(F(keygen_from_seed)) *keygen; __typeof__(F(sign)) *sign; __typeof__(F(sign_mu)) *sign_mu; __typeof__(F(verify)) *verify;
                 void (*coins)(const uint8_t *); } shell;
void coins_set(const uint8_t *);
static entries E[2] = {{lib_call, lib_got}};
static shell H[2] = {{F(keygen_from_seed), F(sign), F(sign_mu), F(verify), coins_set}};
static void (*forge)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, uint8_t *, uint64_t);
static EVP_SIGNATURE *alg;
static uint8_t *pages;
static unsigned long seen[8];      /* keys, signatures, empty replies, accepted, refused; keys, signatures and verdicts compared with OpenSSL */
static void must(int ok, const char *what) { if (!ok) { fprintf(stderr, "differ: %s\n", what); abort(); } }
static void counts(void) { fprintf(stderr, "calls: %lu keys, %lu signatures, %lu empty, %lu accepted, %lu refused; with OpenSSL %lu keys, %lu signings, %lu verdicts\n",
                                   seen[0], seen[1], seen[2], seen[3], seen[4], seen[5], seen[6], seen[7]); }
static void *load(const char *file, const char *name) { char p[4096]; snprintf(p, sizeof p, "%s/%s", getenv("WORK"), file);
  void *f = dlsym(dlopen(p, RTLD_NOW | RTLD_LOCAL), name); must(f != 0, p); return f; }
int LLVMFuzzerInitialize(int *argc, char ***argv) { (void)argc; (void)argv;
  const char *e = STR(SET) "/bin.so", *s = "shell-bin.so";
  E[1] = (entries){load(e, "lib_call"), load(e, "lib_got")};
  H[1] = (shell){load(s, STR(F(keygen_from_seed))), load(s, STR(F(sign))), load(s, STR(F(sign_mu))), load(s, STR(F(verify))), load(s, "coins_set")};
  if (getenv("ALONE")) { E[1] = E[0]; H[1] = H[0]; }      /* for controls: only OpenSSL stands against the C */
  forge = load("fuzz/forge-" STR(SET) ".so", "forge");
  must((alg = EVP_SIGNATURE_fetch(0, "ML-DSA-" STR(SET), 0)) != 0, "OpenSSL without ML-DSA");
  pages = mmap(0, 10 * ROOM, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); atexit(counts); return 0; }
/* A read-only copy that ends at a page without access, so that code without sanitizers is caught when it writes to an input or reads past its end. */
static str place(int slot, const uint8_t *p, size_t n) { uint8_t *at = pages + 2 * slot * ROOM;
  mprotect(at, ROOM, PROT_READ | PROT_WRITE); ASAN_UNPOISON_MEMORY_REGION(at, ROOM); if (n) memcpy(at + ROOM - n, p, n);
  mprotect(at, ROOM, PROT_READ); ASAN_POISON_MEMORY_REGION(at, ROOM - n); return (str){at + ROOM - n, n}; }
/* One entry in the binary, whose events g holds, and then in the C. */
static void call(int both, int entry, str a, str b, str c, str d, uint64_t g[7]) {
  uint8_t *const p[] = {(uint8_t *)a.p, (uint8_t *)b.p, (uint8_t *)c.p, (uint8_t *)d.p}; const uint64_t len[] = {a.n, b.n, c.n, d.n}; uint64_t x[7];
  E[1].call(entry, p, len); E[1].got(g); must(g[0] == 1, "replies");
  if (both && E[0].call != E[1].call) { E[0].call(entry, p, len); E[0].got(x); must(x[0] == 1, "replies");
    for (int j = 1; j < 7; j += 2) must(x[j + 1] == g[j + 1] && (!g[j + 1] || !memcmp((void *)x[j], (void *)g[j], g[j + 1])), "events"); } }
static EVP_PKEY *import(const char *name, str k, int part) { EVP_PKEY *r = 0; EVP_PKEY_CTX *c = EVP_PKEY_CTX_new_from_name(0, "ML-DSA-" STR(SET), 0);
  OSSL_PARAM p[] = {OSSL_PARAM_construct_octet_string(name, (void *)k.p, k.n), OSSL_PARAM_END};
  if (EVP_PKEY_fromdata_init(c) <= 0 || EVP_PKEY_fromdata(c, &r, part, p) <= 0) r = 0;
  EVP_PKEY_CTX_free(c); return r; }
/* Signs into out, or verifies sig. */
static size_t openssl(EVP_PKEY *k, int what, str ctx, str m, str coins, str sig, uint8_t *out) { static int zero = 0, one = 1; OSSL_PARAM p[3], *q = p; size_t n = SIG;
  *q++ = what & MU ? OSSL_PARAM_construct_int("mu", &one) : what & RAW ? OSSL_PARAM_construct_int("message-encoding", &zero) :
         OSSL_PARAM_construct_octet_string("context-string", (void *)ctx.p, ctx.n);
  if (out) *q++ = OSSL_PARAM_construct_octet_string("test-entropy", (void *)coins.p, 32);
  *q = OSSL_PARAM_construct_end(); EVP_PKEY_CTX *c = EVP_PKEY_CTX_new_from_pkey(0, k, 0);
  if (out ? EVP_PKEY_sign_message_init(c, alg, p) <= 0 || EVP_PKEY_sign(c, out, &n, m.p, m.n) <= 0 :
            EVP_PKEY_verify_message_init(c, alg, p) <= 0 || EVP_PKEY_verify(c, sig.p, sig.n, m.p, m.n) != 1) n = 0;
  EVP_PKEY_CTX_free(c); return n; }
static void field(uint8_t *s, unsigned bits, unsigned i, uint32_t v) { for (unsigned j = 0, at = i * bits; j < bits; j++, at++) s[at / 8] = (uint8_t)((s[at / 8] & ~(1u << at % 8)) | (v >> j & 1) << at % 8); }
/* Changes of a key or signature of the right length: kind, place in two bytes, value. */
static void change(str c, uint8_t *key, size_t n, uint8_t *sig) { for (const uint8_t *x = c.p; x + 4 <= c.p + c.n; x += 4) { unsigned at = x[1] | x[2] << 8, v = x[3], k = x[0] % 7;
  if (k == 0) key[at % n] = (uint8_t)v;
  else if (!sig) { if (k == 1) key[128 + at % (LOW - 128)] = (uint8_t)v; else field(key + LOW, 13, at % (256 * K), k & 1 ? v : 8191 - v); }      /* s, t0 */
  else if (k == 1) sig[at % SIG] = (uint8_t)v;
  else if (k == 2) sig[HINT + at % (SIG - HINT)] = (uint8_t)v;
  else if (k == 6) { at = HINT + at % (SIG - HINT - 1); sig[at] = (uint8_t)(sig[at + 1] + v % 3 - 1); }      /* a hint or count next to its neighbour */
  else if (k == 3) for (unsigned i = 0; i < 256 * L; i++) field(sig + CT, ZB, i, (1u << (ZB - 1)) - (i == at ? v : 0));      /* z = 0 but for one entry */
  else { if (v & 1) v = BETA - 4 + v / 2 % 8; field(sig + CT, ZB, at % (256 * L), k == 4 ? v : (1u << ZB) - 1 - v); } } }      /* z near its bounds */
/* Beside libFuzzer's own mutations: one or two random changes in place of the old ones, often on a forged signature, or another call with a context or message of another length. */
size_t LLVMFuzzerMutate(uint8_t *, size_t, size_t);
size_t LLVMFuzzerCustomMutator(uint8_t *d, size_t n, size_t max, unsigned seed) {
  unsigned how = (unsigned)rand_r(&seed) % 8, r = (unsigned)rand_r(&seed), i = how < 3 ? 2 : how; size_t at = 41, len[5];
  if (how > 4 || n < 41) return LLVMFuzzerMutate(d, n, max);
  for (unsigned j = 0; j < 4; j++) at += len[j] = (size_t)(d[33 + 2 * j] | d[34 + 2 * j] << 8) * (j == 2 ? 4 : 1);
  size_t new = i == 2 ? 4 + (r & 4) : i == 3 ? (r & 1 ? 254 : 0) + (r >> 1 & 3) : r % 140;
  if (at > n || n + new > max) return LLVMFuzzerMutate(d, n, max);
  len[4] = n - at; for (unsigned j = i; j < 4; j++) at -= len[j];
  memmove(d + at + new, d + at + len[i], n - at - len[i]);
  for (size_t j = 0; j < new; j++) d[at + j] = (uint8_t)(rand_r(&seed) >> 7);
  if (i < 4) { d[33 + 2 * i] = (uint8_t)(i == 2 ? new / 4 : new); d[34 + 2 * i] = (uint8_t)(new >> 8); }
  if (i > 2) d[0] = (uint8_t)(r >> 12); else if (r & 8) d[0] = (uint8_t)((d[0] & RAW) | CALL | SEED | FORGED);
  return n - len[i] + new; }

int LLVMFuzzerTestOneInput(const uint8_t *d, size_t n) {
  if (n < 41 || n > ROOM - 512) return -1;
  static uint8_t key[ROOM], sig[ROOM], M[ROOM], pk[PK], out[SIG], sec[SK], zeros[SIG]; int what = d[0], verify = (what & CALL) > SIGN; str part[4]; uint64_t g[7];
  const uint8_t *at = d + 41, *end = d + n;
  for (int i = 0; i < 4; i++) { size_t k = (size_t)(d[33 + 2 * i] | d[34 + 2 * i] << 8) * (i == 2 ? 4 : 1); if (k > (size_t)(end - at)) k = (size_t)(end - at); part[i] = (str){at, k}; at += k; }
  if (verify) what &= ~MU;
  str none = place(4, 0, 0), seed = place(3, d + 1, 32), ctx = place(0, part[3].p, part[3].n), m = place(1, at, (size_t)(end - at));
  if ((what & CALL) == KEYGEN) { call(1, 0, none, none, none, seed, g); must(g[2] == PK && g[4] == SK, "no key"); seen[0]++;
    for (int i = 0; i < 2; i++) must(!H[i].keygen(pk, sec, seed.p) && !memcmp(pk, (void *)g[1], PK) && !memcmp(sec, (void *)g[3], SK), "key of a shell");
    EVP_PKEY *k = import("seed", seed, EVP_PKEY_KEYPAIR); size_t a, b; seen[5]++;
    must(k && EVP_PKEY_get_octet_string_param(k, "pub", pk, PK, &a) && EVP_PKEY_get_octet_string_param(k, "priv", sec, SK, &b) &&
         !memcmp(pk, (void *)g[1], PK) && !memcmp(sec, (void *)g[3], SK), "key of OpenSSL");
    EVP_PKEY_free(k); return 0; }
  int pure = !(what & (MU | RAW)), formed = !pure || ctx.n < 256, refused = SET == 87 && !pure && !m.n; size_t len = pure ? 2 + ctx.n + m.n : m.n, kn = part[0].n, sn = part[1].n;
  if (pure) { M[0] = 0; M[1] = (uint8_t)ctx.n; memcpy(M + 2, ctx.p, ctx.n); }
  memcpy(M + len - m.n, m.p, m.n); memcpy(key, part[0].p, kn); memcpy(sig, part[1].p, sn);
  if (what & SEED) { call(0, 0, none, none, none, seed, g); memcpy(pk, (void *)g[1], PK); memcpy(key, (void *)g[3], kn = SK);
    if (verify) { call(0, 3, none, (str){M, len}, (str){key, SK}, seed, g); memcpy(sig, (void *)g[1], sn = g[2]); memcpy(key, pk, kn = PK); } }
  if (kn == (verify ? PK : SK) && (!verify || sn == SIG)) change(part[2], key, kn, verify ? sig : 0);
  if (verify && what & FORGED && kn == PK && sn == SIG) { memset(key + 32, 0, PK - 32); forge(key, PK, M, len, sig, SIG); }
  str k = place(2, key, kn), x = verify ? place(3, sig, sn) : what & DET ? place(3, zeros, 32) : seed; int ok = 0;
  EVP_PKEY *theirs = import(verify ? "pub" : "priv", k, verify ? EVP_PKEY_PUBLIC_KEY : EVP_PKEY_KEYPAIR);
  if (verify) {
    if (formed) { call(1, 5, k, place(4, M, len), x, none, g); must(g[2] == 1 && *(uint8_t *)g[1] < 2, "verdict"); ok = *(uint8_t *)g[1]; }
    must(ok || !(what & SEED) || part[2].n || !formed || refused, "honest signature refused"); seen[4 - ok]++;
    for (int i = 0; i < 2 && pure && kn == PK; i++) must(H[i].verify(x.p, sn, m.p, m.n, ctx.p, ctx.n, k.p) == ok - 1, "verdict of a shell");
    if (!refused) { must(ok == (theirs && openssl(theirs, what, ctx, m, none, x, 0)), "verdict of OpenSSL"); seen[7]++; }
  } else {
    if (formed) { str s = place(4, M, len); call(1, 1 + !!(what & MU) + 2 * !!(what & QUICK), (str){s.p + len, 0}, s, k, x, g);
      must((g[2] == SIG || !g[2]) && !g[4], "length of the reply"); ok = g[2] == SIG; }
    memcpy(sig, ok ? (void *)g[1] : zeros, SIG); seen[2 - ok]++;
    for (int i = 0; i < 2 && kn == SK && (pure || (what & MU && m.n == 64)); i++) { unsigned flags = !!(what & DET) + 2 * (!(what & QUICK) ^ i);
      if (!(what & DET) && formed) H[i].coins(x.p);
      must((pure ? H[i].sign(out, m.p, m.n, ctx.p, ctx.n, k.p, flags) : H[i].sign_mu(out, m.p, k.p, flags)) == ok - 1 && !memcmp(out, sig, SIG), "signature of a shell"); }
    /* OpenSSL refuses some keys that FIPS 204 signs with, and has no bound on attempts */
    int honest = what & SEED && !part[2].n, fits = formed && !refused && (!(what & MU) || m.n == 64);
    must(!honest || (theirs && ok == fits), "honest key");
    if (theirs && (ok || (honest && !refused))) { must(openssl(theirs, what, ctx, m, x, none, out) == (size_t)ok * SIG && (!ok || !memcmp(out, sig, SIG)), "signature of OpenSSL"); seen[6]++; }
  }
  EVP_PKEY_free(theirs); return 0; }
