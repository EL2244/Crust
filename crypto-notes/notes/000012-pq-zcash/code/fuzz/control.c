// Parsers with planted faults, which the fuzzer must find.
#include <string.h>
static int reads(const unsigned char *p, unsigned long n) {
    return n > 4 && !memcmp(p, "pq", 2) && p[2] == 7 ? p[p[3]] : 0;
}
static int shifts(const unsigned char *p, unsigned long n) { return n > 1 && p[0] == 7 ? 1 >> p[1] : 0; }
int main(void) {
    const unsigned char *honest = (const unsigned char *)"honest input";
    return reads(honest, 12) + shifts(honest, 12);
}
