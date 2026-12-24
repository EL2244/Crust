// Image. Input: a word n, the private key, opt_rand and n bytes of M'. With n = 0 it sends the public key.
// The signer hashes a prefix and then 32 bytes, so M' is cut there.
#define LANE
#include "slh.c"
void _start(void) {
    static struct all room;
    static u32 tail[8];
    const u8 *sk = HOST + 4, *opt = sk + 4 * N, *m = opt + N;
    u32 n = *(const u32 *)HOST;
    u8 pk[2 * N];
    x = &room.w, h = &room.h;
    if (!n)
        public_key(sk, pk), port_send(pk, 2 * N);
    else {
        struct job q = {sk, sk + 3 * N, opt, m, n - 32, tail};
        copy(tail, m + n - 32, 32), COUNT(sign(&q));
    }
    MARK(99);
}
