// Image. Input: 0 and d, or 1, m and a key. Count: 0, or 1 if the key fails its test.
#include "mlkem.h"
static kem_work w;
void _start(void) {
    u32 m[8], k[8];
    copy(m, HOST + 4, 32);
    if (!*HOST)
        kem_key(&w, m), port_send(w.io, KEM_BYTES);
    else if (copy(w.io, HOST + 36, KEM_BYTES), kem_bad_key(&w))
        COUNT(1);
    else
        kem_encaps(&w, m, k), port_send(w.io, KEM_BYTES), port_send(k, 32);
    MARK(99);
}
