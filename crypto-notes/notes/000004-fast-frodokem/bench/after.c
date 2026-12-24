/* after LIBRARY 'OPERATION': the clock of the scalar code that follows calls. Medians of 41.
 *   after1    one call, after 10 ms of scalar code
 *   after10ms 10 ms of calls
 * GHz lists the clock before, and in eight slices of about half a millisecond after. lost is the time
 * that the slices take more than at the clock before. GATE and exit 3 are as in kb.c. */
#include "clock.h"

enum { SAMPLES = 41, SLICE = 1700, SLICES = 8 };

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    library l = load(argv[1]);
    int op = find(&l, argv[2]);
    clock_init();
    for (int burst = 0; burst < 2; burst++) {
        static double us[SAMPLES], lost[SAMPLES], ghz[SLICES + 1][SAMPLES];
        int kept = 0, tried = 0;
        for (; kept < SAMPLES; tried++) {
            if (tried == 3 * SAMPLES) return 3;
            chain(18 * SLICE);
            double before = chain(2 * SLICE) / 2;
            int ok = idle();
            uint64_t t = ticks();
            while (burst && ticks() - t < 10e3 * ticks_per_us) l.op(op);
            t = ticks();
            l.op(op);
            us[kept] = (ticks() - t) / ticks_per_us;
            ghz[0][kept] = SLICE / before;
            lost[kept] = 0;
            for (int s = 1; s <= SLICES; s++) {
                double spent = chain(SLICE);
                ghz[s][kept] = SLICE / spent;
                lost[kept] += spent - before;
            }
            kept += idle() && ok;
        }
        printf("%s %s %s us %.3f lost %.3f kept %d/%d GHz", burst ? "after10ms" : "after1", l.label, argv[2],
               quantile(us, SAMPLES, 0.5), quantile(lost, SAMPLES, 0.5), kept, tried);
        for (int s = 0; s <= SLICES; s++) printf(" %.2f", quantile(ghz[s], SAMPLES, 0.5));
        puts("");
    }
}
