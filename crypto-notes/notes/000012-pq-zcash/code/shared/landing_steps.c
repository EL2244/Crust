// Calls the wide hash routines for x86-64 through pointers. BEHIND=4 enters them behind the pad. Built by landing_steps.sh.
typedef void routine(void *, void *, void *, void *, void *);
routine gx_l, gx_n, gx_s, gx_t, gx_g, gx_m, gx_x, gx_k, kx_a, kx_b, kx_d, kx_e;
static routine *volatile calls[] = {gx_l, gx_n, gx_s, gx_t, gx_g, gx_m, gx_x, gx_k, kx_a, kx_b, kx_d, kx_e};
static long memory[5][1024] __attribute__((aligned(64)));

int main(void) {
    memory[2][3] = 8; // the byte that ends the rounds of Keccak
    for (int i = 0; i < 12; i++)
        ((routine *)((char *)calls[i] + BEHIND))(memory[0], memory[1], memory[2], memory[3], memory[4]);
    return 0;
}
