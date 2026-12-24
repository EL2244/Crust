// tables.cpp PID OUT : writes the group proof's tables for the network PID (hex), as its parameter digest covers them
#include "prover.cpp"
int main(int argc, char **a) {
    u8 pid[32];
    if (argc != 3 || strlen(a[1]) != 64 || strspn(a[1], "0123456789abcdefABCDEF") != 64) return fputs("usage: tables PID OUT, with 64 hex digits in PID\n", stderr), 2;
    for (int i = 0; i < 32; i++) sscanf(a[1] + 2 * i, "%2hhx", pid + i);
    pay_init(pid);
    std::vector<u32> o;
    size_t n = ser(o);
    FILE *f = fopen(a[2], "wb");
    if (!f || fwrite(o.data(), 1, n, f) != n || fclose(f)) return perror(a[2]), 1;
}
