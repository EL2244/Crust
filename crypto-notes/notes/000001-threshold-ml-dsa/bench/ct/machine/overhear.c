/* Linked into the calling program with --wrap=checks, appends each call of its tests that gets a secret to the file HEARD/PID. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
typedef uint8_t u8;
typedef uint64_t u64;
void __real_checks(int, const void *, void *, u8 *, u64, u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64);
void __wrap_checks(int e, const void *io, void *work, u8 *pub, u64 pn, u8 *sec, u64 sn, const u8 *a, u64 an, const u8 *b, u64 bn,
                   const u8 *c, u64 cn, const u8 *d, u64 dn) {
    static int seen[16];
    if (cn && seen[e]++ < 3) {
        char name[600];
        u64 head[] = {e, pn, an, bn, cn, dn};
        snprintf(name, sizeof name, "%s/%d", getenv("HEARD"), getpid());
        FILE *f = fopen(name, "a");
        fwrite(head, 8, 6, f), fwrite(pub, 1, pn, f), fwrite(a, 1, an, f), fwrite(b, 1, bn, f), fwrite(c, 1, cn, f), fwrite(d, 1, dn, f), fclose(f);
    }
    __real_checks(e, io, work, pub, pn, sec, sn, a, an, b, bn, c, cn, d, dn);
}
