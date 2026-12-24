/* liboqs's FrodoKEM-* as operations for solo, kb and after: the FrodoKEM (salted) sets in 0.16, the eFrodoKEM
 * sets in 0.15. Encapsulation and decapsulation start from encoded keys. */
#include <oqs/oqs.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *SETS[6] = {"FrodoKEM-640-AES",   "FrodoKEM-640-SHAKE", "FrodoKEM-976-AES",
                              "FrodoKEM-976-SHAKE", "FrodoKEM-1344-AES",  "FrodoKEM-1344-SHAKE"};
static const char *OPS[3] = {"keygen", "import+encaps", "decaps"};
static OQS_KEM *kem[6];
static uint8_t pk[7][22000], sk[7][44000], ct[7][22000], ss[2][32];
static char names[18][48];

static void counter(uint8_t *out, size_t n) {
    static uint64_t c;
    while (n--) *out++ = (c += 0x9e3779b97f4a7c15ull) >> 56;
}

/* The file that ours.so leaves in the folder: private key, ciphertext, secret. */
static void agrees_with_ours(int s) {
    static uint8_t file[66000];
    char path[48];
    sprintf(path, "%s.case", SETS[s]);
    FILE *f = OQS_VERSION_MINOR < 16 ? NULL : fopen(path, "rb");
    if (!f) return;
    size_t key = kem[s]->length_secret_key, text = kem[s]->length_ciphertext, secret = kem[s]->length_shared_secret;
    if (fread(file, 1, sizeof file, f) != key + text + secret) abort();
    fclose(f);
    OQS_KEM_decaps(kem[s], ss[0], file + key, file);
    if (memcmp(ss[0], file + key + text, secret)) abort();
}

void kb_setup(void) {
    OQS_init();
    OQS_randombytes_custom_algorithm(counter);
    for (int s = 0; s < 6; s++) {
        kem[s] = OQS_KEM_new(SETS[s]);
        OQS_KEM_keypair(kem[s], pk[s], sk[s]);
        OQS_KEM_encaps(kem[s], ct[s], ss[0], pk[s]);
        OQS_KEM_decaps(kem[s], ss[1], ct[s], sk[s]);
        if (memcmp(ss[0], ss[1], kem[s]->length_shared_secret)) abort();
        agrees_with_ours(s);
        for (int o = 0; o < 3; o++) sprintf(names[3 * s + o], "%s %s", SETS[s], OPS[o]);
    }
}
int kb_n(void) { return 18; }
const char *kb_name(int i) { return names[i]; }
void kb_op(int i) {
    int s = i / 3;
    if (i % 3 == 0) OQS_KEM_keypair(kem[s], pk[6], sk[6]);
    if (i % 3 == 1) OQS_KEM_encaps(kem[s], ct[6], ss[0], pk[s]);
    if (i % 3 == 2) OQS_KEM_decaps(kem[s], ss[0], ct[s], sk[s]);
}
