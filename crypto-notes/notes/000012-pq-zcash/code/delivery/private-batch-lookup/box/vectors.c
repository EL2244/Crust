// RFC 9861: TurboSHAKE128("", D = 0x1F) starts 1e415f1c5983aff2; BLAKE3("") starts af1349b9f5f9a1a6 (unkeyed call of
// the same compression)
#include "files.h"
int main() {
    v8 a[25] = {0};
    a[0] += 0x1F;
    a[20] += 128ULL << 56;
    kp(a);
    u64 x = a[0][0];
    for (int i = 0; i < 8; i++) printf("%02x", (int)(x >> 8 * i & 255));
    puts("");
    u32 iv[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19}, o[8];
    b3c(o, iv, (u8 *)iv, 0, 0, 11);
    for (int i = 0; i < 8; i++) printf("%02x", ((u8 *)o)[i]);
    puts("");
}
