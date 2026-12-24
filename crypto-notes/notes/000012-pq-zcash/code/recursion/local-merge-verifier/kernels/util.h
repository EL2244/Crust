// Test randomness (SplitMix64), memory and a clock.
static u64 seed = 1;
static u64 random_word(void) {
    u64 z = seed += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
static void *room(size_t bytes) { // touched once, so that page faults are not timed
    void *p = aligned_alloc(64, (bytes + 63) / 64 * 64);
    return memset(p, 1, bytes);
}
static void *random_room(size_t bytes) {
    u64 *p = room(bytes);
    for (size_t i = 0; i < bytes / 8; i++) p[i] = random_word();
    return p;
}
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static int timing; // print rates (argument "times") or checks
static void rate(const char *name, double seconds, double count, const char *what) {
    if (timing) printf("%-18s %8.3f  ns per %s\n", name, 1e9 * seconds / count, what);
}
static volatile int failed; // also keeps timed work from being optimized away
static void check(const char *what, int ok) {
    failed |= !ok;
    if (!timing) printf("%s: %s\n", what, ok ? "yes" : "NO");
}
