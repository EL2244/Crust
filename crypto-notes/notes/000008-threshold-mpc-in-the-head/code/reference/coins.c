/* Makes the reference code of MQOM a library whose coins the caller supplies. */
#include <stdlib.h>
#include <string.h>

static _Thread_local const unsigned char *next;
static _Thread_local size_t left;

void set_coins(const unsigned char *coins, size_t length) {
    next = coins;
    left = length;
}

size_t coins_left(void) {
    return left;
}

int randombytes(unsigned char *out, unsigned long long length) {
    if (length > left) {
        abort();
    }
    memcpy(out, next, length);
    next += length;
    left -= length;
    return 0;
}
