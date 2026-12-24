/* wolfSSL 5.9.4's FrodoKEM as operations for solo, kb and after. They are the salted sets.
 * Key objects are made once, and a counter is the random source. Keys and working memory are aligned to
 * 64 bytes, on which its vector code runs fastest. */
#include <wolfssl/options.h>
#include <wolfssl/wolfcrypt/memory.h>
#include <wolfssl/wolfcrypt/wc_frodokem.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const struct {
    const char *name;
    int type, seeds, coins;
} SETS[6] = {
#define SET(n, g) {"FrodoKEM-" #n "-" #g, WC_FRODOKEM_##n##_##g, WC_FRODOKEM_##n##_MAKEKEY_RAND_SZ, WC_FRODOKEM_##n##_ENC_RAND_SZ}
    SET(640, AES), SET(640, SHAKE), SET(976, AES), SET(976, SHAKE), SET(1344, AES), SET(1344, SHAKE),
};
enum { OPS = 5 };
static const char *NAMES[OPS] = {"keygen", "encaps", "decaps", "import+encaps", "load+decaps"};
static struct {
    _Alignas(64) FrodoKemKey key;
} private[6], public[6], spare[6];
static word32 pk_len[6], sk_len[6], ct_len[6], ss_len[6];
static uint8_t pk[6][22000], sk[6][44000], ct[7][22000], ss[2][32];
static char names[6 * OPS][48];

static void ok(int status) {
    if (status) abort();
}

static void *aligned(size_t n) { return aligned_alloc(64, (n + 63) / 64 * 64); }

static const uint8_t *counter(void) {
    static uint8_t out[128];
    static uint64_t c;
    for (size_t i = 0; i < sizeof out; i++) out[i] = (c += 0x9e3779b97f4a7c15ull) >> 56;
    return out;
}

/* The file that ours.so leaves in the folder: private key, ciphertext, secret. */
static void agrees_with_ours(int s) {
    static uint8_t file[66000];
    char path[48];
    sprintf(path, "%s.case", SETS[s].name);
    FILE *f = fopen(path, "rb");
    if (!f) return;
    ok(fread(file, 1, sizeof file, f) != sk_len[s] + ct_len[s] + ss_len[s]);
    fclose(f);
    ok(wc_FrodoKemKey_DecodePrivateKey(&spare[s].key, file, sk_len[s]));
    ok(wc_FrodoKemKey_Decapsulate(&spare[s].key, ss[0], file + sk_len[s], ct_len[s]));
    ok(memcmp(ss[0], file + sk_len[s] + ct_len[s], ss_len[s]));
}

void kb_setup(void) {
    ok(wolfSSL_SetAllocators(aligned, free, realloc));
    ok(wolfCrypt_Init());
    for (int s = 0; s < 6; s++) {
        ok(wc_FrodoKemKey_Init(&private[s].key, SETS[s].type, NULL, INVALID_DEVID));
        ok(wc_FrodoKemKey_Init(&public[s].key, SETS[s].type, NULL, INVALID_DEVID));
        ok(wc_FrodoKemKey_Init(&spare[s].key, SETS[s].type, NULL, INVALID_DEVID));
        ok(wc_FrodoKemKey_PublicKeySize(&private[s].key, &pk_len[s]));
        ok(wc_FrodoKemKey_PrivateKeySize(&private[s].key, &sk_len[s]));
        ok(wc_FrodoKemKey_CipherTextSize(&private[s].key, &ct_len[s]));
        ok(wc_FrodoKemKey_SharedSecretSize(&private[s].key, &ss_len[s]));
        ok(wc_FrodoKemKey_MakeKeyWithRandom(&private[s].key, counter(), SETS[s].seeds));
        ok(wc_FrodoKemKey_EncodePublicKey(&private[s].key, pk[s], pk_len[s]));
        ok(wc_FrodoKemKey_EncodePrivateKey(&private[s].key, sk[s], sk_len[s]));
        ok(wc_FrodoKemKey_DecodePublicKey(&public[s].key, pk[s], pk_len[s]));
        ok(wc_FrodoKemKey_EncapsulateWithRandom(&public[s].key, ct[s], ss[0], counter(), SETS[s].coins));
        ok(wc_FrodoKemKey_Decapsulate(&private[s].key, ss[1], ct[s], ct_len[s]));
        ok(memcmp(ss[0], ss[1], ss_len[s]));
        agrees_with_ours(s);
        for (int o = 0; o < OPS; o++) sprintf(names[OPS * s + o], "%s %s", SETS[s].name, NAMES[o]);
    }
}
int kb_n(void) { return 6 * OPS; }
const char *kb_name(int i) { return names[i]; }
void kb_op(int i) {
    int s = i / OPS, o = i % OPS;
    FrodoKemKey *key = o == 1 ? &public[s].key : o == 2 ? &private[s].key : &spare[s].key;
    if (o == 3) ok(wc_FrodoKemKey_DecodePublicKey(key, pk[s], pk_len[s]));
    if (o == 4) ok(wc_FrodoKemKey_DecodePrivateKey(key, sk[s], sk_len[s]));
    if (o == 0) ok(wc_FrodoKemKey_MakeKeyWithRandom(key, counter(), SETS[s].seeds));
    if (o == 1 || o == 3) ok(wc_FrodoKemKey_EncapsulateWithRandom(key, ct[6], ss[0], counter(), SETS[s].coins));
    if (o == 2 || o == 4) ok(wc_FrodoKemKey_Decapsulate(key, ss[0], ct[s], ct_len[s]));
}
