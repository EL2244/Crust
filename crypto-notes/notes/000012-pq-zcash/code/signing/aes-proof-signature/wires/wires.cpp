// Prints the public key and the 496 wires that the reference code computes for the key 00 01 .. 1f, in hexadecimal.
#include "relation.h"

int main() {
    fields();
    Rel S = relS();
    u8 z[32], pk[32] = {};
    for (int i = 0; i < 32; i++) z[i] = i;
    Bytes v(S.nw);
    S.wit(z, pk, &v[0], 1);
    printf("pk    ");
    for (u8 b : pk) printf("%02x", b);
    printf("\nwires ");
    for (u8 b : v) printf("%02x", b);
    puts("");
}
