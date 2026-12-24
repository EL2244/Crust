// The standard variant's signer and circuit against OpenSSL's ML-DSA-87 (OpenSSL 3.5 or later).
// Build with -DREAL -DSTOCK -DSJN=0 -DNXL=18.
#include "driver.h"
#include <openssl/core_names.h>
#include <openssl/params.h>
using namespace sk;

const int SKB = 4896;
struct Encoded { u8 pk[PKB], sk[SKB]; };

// FIPS 204 skEncode and pkEncode, under the matrix seed now loaded.
static void encode(Encoded& e, const Key& k) {
  pkenc(e.pk, k);
  memcpy(e.sk, RHO, 32);
  memcpy(e.sk + 32, k.K, 32);
  xof(256, e.pk, PKB, e.sk + 64, 64);
  static i32 x[2048];
  for (int i = 0; i < 1792; i++) x[i] = 2 - k.s1[0][i];
  pkb(e.sk + 128, x, 1792, 3);
  for (int i = 0; i < 2048; i++) x[i] = 2 - k.s2[0][i];
  pkb(e.sk + 800, x, 2048, 3);
  for (int i = 0; i < 2048; i++) x[i] = 4096 - k.t0[0][i];
  pkb(e.sk + 1568, x, 2048, 13);
}

static EVP_PKEY* import_key(const char* name, const u8* bytes, size_t n, int selection) {
  OSSL_PARAM p[2] = {OSSL_PARAM_construct_octet_string(name, (void*)bytes, n), OSSL_PARAM_END};
  EVP_PKEY_CTX* c = EVP_PKEY_CTX_new_from_name(0, "ML-DSA-87", 0);
  EVP_PKEY* k = 0;
  if (!c || EVP_PKEY_fromdata_init(c) <= 0 || EVP_PKEY_fromdata(c, &k, selection, p) <= 0) k = 0;
  EVP_PKEY_CTX_free(c);
  if (!k) throw Err{"OpenSSL refuses a key"};
  return k;
}

static void export_key(EVP_PKEY* k, Encoded& e) {
  size_t n;
  EVP_PKEY_get_octet_string_param(k, OSSL_PKEY_PARAM_PUB_KEY, e.pk, PKB, &n);
  EVP_PKEY_get_octet_string_param(k, OSSL_PKEY_PARAM_PRIV_KEY, e.sk, SKB, &n);
}

// Signs (rnd given) or verifies (rnd null) a 32-byte message under our context string.
static bool openssl(EVP_PKEY* k, const u8* msg, u8* sig, const u8* rnd) {
  OSSL_PARAM p[3] = {
      OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, (void*)CTX, 16),
      OSSL_PARAM_END, OSSL_PARAM_END};
  if (rnd)
    p[1] = OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_TEST_ENTROPY, (void*)rnd, 32);
  EVP_PKEY_CTX* c = EVP_PKEY_CTX_new_from_pkey(0, k, 0);
  EVP_SIGNATURE* alg = EVP_SIGNATURE_fetch(0, "ML-DSA-87", 0);
  size_t n = SGB;
  bool ok = rnd ? EVP_PKEY_sign_message_init(c, alg, p) > 0 && EVP_PKEY_sign(c, sig, &n, msg, 32) > 0
                : EVP_PKEY_verify_message_init(c, alg, p) > 0 &&
                      EVP_PKEY_verify(c, sig, SGB, msg, 32) > 0;
  EVP_SIGNATURE_free(alg);
  EVP_PKEY_CTX_free(c);
  return ok;
}

static void bytes(u8* o, const char* tag, int i) {
  F x = hashF(tag, i);  // below 2^254, as the Kec step asks of a message
  memcpy(o, &x, 32);
}

// Number of the 1,920 constraints Kc1 and Kc2 that the cells of one Kec step violate at a random eta.
static int violated(const Kc& c) {
  static F e[256], x[6][NR], z[2][NR], rows[1920];
  vpow(e, hashF("eta", c.fin[0]), 256);
  for (int j = 0; j < 2; j++) lanes16(c.z[j], e, z[j]);
  kectab(x, [&](int col, const F* w, F* y) { lanesb(c.pf[col], w, y); }, z[0], z[1], e, fu(c.ph));
  for (int l = 0; l < 5; l++) memcpy(LV + (K0 + l) * LS, x[l], sizeof x[l]);
  efw(rows, LV);
  memset(LV + K0 * LS, 0, 5 * LS * sizeof(F));  // the prover expects these lanes clear
  int n = 0;
  for (auto& r : rows) n += r != F0;
  return n;
}

static O* prove_kec(Kc& c) {
  kload(c);
  Sw& p = S_(S_KEC);
  wv<WKec>(p).ph = fu(c.ph);
  p.pa = c.pf[4];
  p.pb = p.pa + NR;
  return go(0, p, 0, 0);
}

int main() try {
  ::init();
  printf("OpenSSL %s\n", OpenSSL_version(OPENSSL_VERSION_STRING));
  static Key k;
  static Encoded ours, theirs;
  static Sc cells;
  u8 shared[32], xi[32], msg[32], rnd[32], a[SGB], b[SGB];
  memcpy(shared, RHO, 32);

  // OpenSSL's own keys, each with its own matrix.
  int keys = 0, secrets = 0, same = 0, linear = 0, kec = 0, caught = 0, n = 40;
  for (int i = 0; i < n; i++) {
    Fr frame;
    bytes(xi, "seed", i), bytes(msg, "message", i), bytes(rnd, "rnd", i);
    EVP_PKEY* key = import_key(OSSL_PKEY_PARAM_ML_DSA_SEED, xi, 32, EVP_PKEY_KEYPAIR);
    export_key(key, theirs);
    ml::init(shared);
    keygen(k, xi);
    encode(ours, k);  // K, s1 and s2 do not depend on the matrix
    secrets += !memcmp(ours.sk + 32, theirs.sk + 32, 32) &&
               !memcmp(ours.sk + 128, theirs.sk + 128, 1440);
    ml::init(theirs.pk);
    keygen(k, xi);
    encode(ours, k);
    keys += !memcmp(&ours, &theirs, sizeof ours);
    openssl(key, msg, a, rnd);
    ssign(b, k, msg, rnd);
    same += !memcmp(a, b, SGB);
    if (!leaves(cells, theirs.pk, msg, a)) {
      linear += violated(cells.a) + violated(cells.b) == 0;
      kec += !Decide(*prove_kec(cells.a)) && !Decide(*prove_kec(cells.b));
      cells.b.pf[0][37 * i] ^= 1ULL << (i + 3);  // control: one state bit flipped
      caught += violated(cells.b) > 0;
    }
    EVP_PKEY_free(key);
  }
  printf("OpenSSL's keys from %d seeds\n", n);
  printf("  our K, s1 and s2 under the shared matrix seed agree      %d\n", secrets);
  printf("  our whole key under their matrix seed agrees             %d\n", keys);
  printf("  our signature on the same randomness has the same bytes  %d\n", same);
  printf("  their signature satisfies Kc1 and Kc2                    %d\n", linear);
  printf("  both Kec steps on their signature prove and verify       %d\n", kec);
  printf("  control: a flipped state bit violates Kc1 or Kc2         %d\n", caught);

  // Our keys, under the shared matrix seed.
  ml::init(shared);
  int accepted = 0, refused = 0, proved = 0, m = 102, full = 40;
  for (int i = 0; i < m; i++) {
    Fr frame;
    Acct account = acct(100 + i % 6);
    Ak* ak = (Ak*)account.k;
    encode(ours, ak->k[0]);
    F word = hashF("word", i);
    msgb(msg, word, ak->p.ak);
    bytes(rnd, "rnd", 1000 + i);
    EVP_PKEY* pub = import_key(OSSL_PKEY_PARAM_PUB_KEY, ours.pk, PKB, EVP_PKEY_PUBLIC_KEY);
    ssign(a, ak->k[0], msg, rnd);
    accepted += openssl(pub, msg, a, 0);
    a[64 + 40 * i] ^= 1;
    refused += !openssl(pub, msg, a, 0);
    EVP_PKEY_free(pub);
    if (i >= full) continue;
    // OpenSSL signs with our key, and the three steps prove its signature.
    EVP_PKEY* priv = import_key(OSSL_PKEY_PARAM_PRIV_KEY, ours.sk, SKB, EVP_PKEY_KEYPAIR);
    bytes(rnd, "rnd", 2000 + i);
    static WSig w;
    if (openssl(priv, msg, b, rnd) && !wit3(cells, w, PA_, PB_, ours.pk, word, b, ak->p, 0)) {
      O *first = prove_kec(cells.a), *second = prove_kec(cells.b);
      Sw& p = S_(S_SIG);
      wv<WSig>(p) = w;
      p.pa = PA_;
      p.pb = PB_;
      O* alg = go(0, p, first, second);
      proved += !Decide(*alg) && HD(*alg)[AO_MSG] == word && HD(*alg)[AO_AK] == ak->p.ak;
    }
    EVP_PKEY_free(priv);
  }
  printf("Our keys, under the shared matrix seed\n");
  printf("  OpenSSL accepts our signature                            %d of %d\n", accepted, m);
  printf("  control: it refuses the same with one bit flipped        %d of %d\n", refused, m);
  printf("  Kec, Kec and Alg prove OpenSSL's signature under our key %d of %d\n", proved, full);
  return 0;
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
