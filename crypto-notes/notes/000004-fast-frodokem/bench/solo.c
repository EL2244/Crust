/* solo LIBRARY 'OPERATION'   150 ms of warm-up, then 200 ms of calls in blocks of 2 ms: medians over the blocks.
 *                            The time of a block is the median over its parts of 50 us or one call, so that
 *                            interrupts count only in calls too long to miss them.
 * solo LIBRARY               lists the operations
 * solo calibrate             lowers idle.best to what this core shows (clock.h)
 * kcyc is from the counter (nan without one), kest is time multiplied by the clock read after the block.
 * With GATE, a block counts only between two idle readings; exit 3 if under a third of them count. */
#include "clock.h"
#include <math.h>

static int calibrate(void) {
    double best = 1e18;
    FILE *f = fopen("idle.best", "r");
    if (f && fscanf(f, "%lf", &best) != 1) best = 1e18;
    if (f) fclose(f);
    /* The least threshold that a tenth of the tries pass, by bisection. */
    double low = 0, high = 20;
    gate = 1;
    for (int step = 0; step < 14; step++) {
        int passed = 0;
        idle_best = (low + high) / 2 / 1.1;
        for (int i = 0; i < 500; i++) passed += idle();
        *(passed >= 50 ? &high : &low) = (low + high) / 2;
    }
    if (high < best && (f = fopen("idle.best", "w"))) {
        fprintf(f, "%f\n", high);
        fclose(f);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "calibrate")) {
        unsetenv("GATE");
        clock_init();
        return calibrate();
    }
    if (argc != 2 && argc != 3) return 2;
    library l = load(argv[1]);
    if (argc == 2) {
        for (int i = 0; i < l.n; i++) puts(l.name(i));
        return 0;
    }
    clock_init();
    int op = find(&l, argv[2]), calls = 0, n = 0, kept = 0;
    uint64_t start = ticks();
    for (; ticks() - start < 150e3 * ticks_per_us; calls++) l.op(op);
    int part = calls / 3000 + 1, parts = calls / 75 / part + 1;
    static double each[64], us[999], kcyc[999], kest[999], ghz[999];
    for (start = ticks(); (ticks() - start < 200e3 * ticks_per_us || n < 9) && n < 999; n++) {
        int ok = idle();
        uint64_t c = cycles();
        for (int p = 0; p < parts; p++) {
            uint64_t t = ticks();
            for (int j = 0; j < part; j++) l.op(op);
            each[p] = (ticks() - t) / ticks_per_us / part;
        }
        kcyc[kept] = (cycles() - c) / 1e3 / parts / part;
        ghz[kept] = core_ghz();
        us[kept] = quantile(each, parts, 0.5);
        kest[kept] = us[kept] * ghz[kept];
        kept += idle() && ok;
    }
    if (3 * kept < n) return 3;
    printf("solo %s %s us %.3f kcyc %.4f kest %.4f GHz %.2f kept %d/%d\n", l.label, argv[2], quantile(us, kept, 0.5),
           counter < 0 ? NAN : quantile(kcyc, kept, 0.5), quantile(kest, kept, 0.5), quantile(ghz, kept, 0.5), kept, n);
}
