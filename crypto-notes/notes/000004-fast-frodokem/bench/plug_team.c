/* The FrodoKEM team's code (PQCrypto-LWEKE, folder FrodoKEM) as operations for solo, kb and after: the FrodoKEM
 * (salted) sets. build.sh appends AES or SHAKE to the names. Key generation and encapsulation include the
 * system's random source. Encapsulation and decapsulation start from encoded keys. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SIX(X) X(640, AES) X(640, SHAKE) X(976, AES) X(976, SHAKE) X(1344, AES) X(1344, SHAKE)
#define DECLARE(n, g)                                                    \
    int crypto_kem_keypair_Frodo##n##g(uint8_t *pk, uint8_t *sk);        \
    int crypto_kem_enc_Frodo##n##g(uint8_t *ct, uint8_t *ss, const uint8_t *pk); \
    int crypto_kem_dec_Frodo##n##g(uint8_t *ss, const uint8_t *ct, const uint8_t *sk);
SIX(DECLARE)
static const struct {
    const char *name;
    int (*keypair)(uint8_t *, uint8_t *);
    int (*enc)(uint8_t *, uint8_t *, const uint8_t *);
    int (*dec)(uint8_t *, const uint8_t *, const uint8_t *);
} SETS[6] = {
#define ROW(n, g) {"FrodoKEM-" #n "-" #g, crypto_kem_keypair_Frodo##n##g, crypto_kem_enc_Frodo##n##g, crypto_kem_dec_Frodo##n##g},
    SIX(ROW)
};
static const size_t KEY[3] = {19888, 31296, 43088}, TEXT[3] = {9752, 15792, 21696}, SECRET[3] = {16, 24, 32};
static const char *OPS[3] = {"keygen", "import+encaps", "decaps"};
static uint8_t pk[7][22000], sk[7][44000], ct[7][22000], ss[2][32];
static char names[18][48];

/* The file that ours.so leaves in the folder: private key, ciphertext, secret. */
static void agrees_with_ours(int s) {
    static uint8_t file[66000];
    char path[48];
    sprintf(path, "%s.case", SETS[s].name);
    FILE *f = fopen(path, "rb");
    if (!f) return;
    size_t key = KEY[s / 2], text = TEXT[s / 2], secret = SECRET[s / 2];
    if (fread(file, 1, sizeof file, f) != key + text + secret) abort();
    fclose(f);
    SETS[s].dec(ss[0], file + key, file);
    if (memcmp(ss[0], file + key + text, secret)) abort();
}

void kb_setup(void) {
    for (int s = 0; s < 6; s++) {
        SETS[s].keypair(pk[s], sk[s]);
        SETS[s].enc(ct[s], ss[0], pk[s]);
        SETS[s].dec(ss[1], ct[s], sk[s]);
        if (memcmp(ss[0], ss[1], SECRET[s / 2])) abort();
        agrees_with_ours(s);
        for (int o = 0; o < 3; o++) sprintf(names[3 * s + o], "%s %s", SETS[s].name, OPS[o]);
    }
}
int kb_n(void) { return 18; }
const char *kb_name(int i) { return names[i]; }
void kb_op(int i) {
    int s = i / 3;
    if (i % 3 == 0) SETS[s].keypair(pk[6], sk[6]);
    if (i % 3 == 1) SETS[s].enc(ct[6], ss[0], pk[s]);
    if (i % 3 == 2) SETS[s].dec(ss[0], ct[s], sk[s]);
}
