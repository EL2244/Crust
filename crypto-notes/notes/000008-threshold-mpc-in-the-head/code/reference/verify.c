/* Runs the verifier of a team's reference code on three files.
 * Usage: verify PUBLIC_KEY MESSAGE SIGNATURE
 * Exit status: 0 if it accepts, 1 if it rejects, 2 if a file cannot be used.
 * For SDitH, compile with -DSDITH_SET=<name of the parameter table>. */
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    unsigned char *data;
    unsigned long long length;
} bytes;

#ifdef SDITH_SET
#include "sdith_signature.h"

static int accepts(bytes pk, bytes msg, bytes sig) {
    if (pk.length != sdith_public_key_bytes(&SDITH_SET)) {
        exit(2);
    }
    if (sig.length != sdith_signature_bytes(&SDITH_SET)) {
        return 0;
    }
    uint8_t *scratch = malloc(sdith_verify_tmp_bytes(&SDITH_SET));
    if (scratch == NULL) {
        exit(2);
    }
    return sdith_verify(&SDITH_SET, sig.data, msg.data, msg.length, pk.data, scratch);
}
#else
#include "api.h"

/* The MQOM library asks for this symbol. A verifier draws no coins. */
int randombytes(unsigned char *out, unsigned long long length) {
    (void)out;
    (void)length;
    abort();
}

static int accepts(bytes pk, bytes msg, bytes sig) {
    if (pk.length != (unsigned long long)CRYPTO_PUBLICKEYBYTES) {
        exit(2);
    }
    return crypto_sign_verify(sig.data, sig.length, msg.data, msg.length, pk.data) == 0;
}
#endif

static bytes read_file(const char *path) {
    FILE *file = fopen(path, "rb");
    if (file == NULL || fseek(file, 0, SEEK_END) != 0) {
        exit(2);
    }
    long size = ftell(file);
    if (size < 0) {
        exit(2);
    }
    unsigned char *data = malloc((size_t)size + 1);
    rewind(file);
    if (data == NULL || fread(data, 1, (size_t)size, file) != (size_t)size) {
        exit(2);
    }
    fclose(file);
    return (bytes){data, (unsigned long long)size};
}

int main(int argc, char **argv) {
    if (argc != 4) {
        return 2;
    }
    return accepts(read_file(argv[1]), read_file(argv[2]), read_file(argv[3])) ? 0 : 1;
}
