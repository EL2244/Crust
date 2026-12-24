// layers n rounds split full reps [k]: J=512*2^n calls; k>0 runs k negative tests
#include "harness.h"
#include <sys/resource.h>
int main(int c, char **v) {
    NE = atoi(v[1]);
    NR = atoi(v[2]);
    SP = atoi(v[3]);
    FULL = atoi(v[4]);
    int reps = atoi(v[5]), neg = c > 6 ? atoi(v[6]) : 0;
    f_init();
    k_init();
    size_t J = (size_t)512 << NE;
    int no = FULL ? 25 : 4;
    double na = (double)J * 1600 * NR;
    cx = mk();
    double best[12], bt = 1e18, sum = 0;
    for (int i = 0; i < 12; i++) best[i] = 1e18;
    for (int r = 0; r < reps; r++) {
        memset(tm, 0, sizeof tm);
        IN[5] = rn();
        double t00 = now();
        prove();
        double tt = now() - t00;
        sum += tt;
        if (tt < bt) {
            bt = tt;
            memcpy(best, tm, sizeof tm);
        }
    }
    int ok = chk();
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    if (neg)
        printf("J=2^%d NR=%d SP=%d FULL=%d ok=%d proof %d el, V %ld calls\n", NE + 9, NR, SP, FULL, ok, NP, VC);
    else
        printf(
            "J=2^%d NR=%d SP=%d FULL=%d ok=%d best %.1f ms mean %.1f | us/call best %.3f mean %.3f ns/AND %.4f | small ms %.1f/%.1f/%.1f/%.1f | ns/512: wit %.1f skip %.1f fold %.1f tail %.1f small %.1f | proof %d el, V %.2f ms %ld calls, peak memory %ld MB\n",
            NE + 9, NR, SP, FULL, ok, bt, sum / reps, bt * 1e3 / J, sum / reps * 1e3 / J,
            bt * 1e6 / J / (1600 * (NR - 1) + (FULL ? 1600 : 320)), best[5], best[6], best[7], best[8],
            best[0] * 1e6 * 512 / na, (best[1] + best[4]) * 1e6 * 512 / na, best[2] * 1e6 * 512 / na,
            best[3] * 1e6 * 512 / na, (best[5] + best[6] + best[7] + best[8]) * 1e6 * 512 / na, NP, vt_, VC,
            ru.ru_maxrss >> 10);
    if (NLT && !neg) lay();
    if (neg) {
        int acc = 0, n = 0;
        for (int k = 0; k < neg; k++) {
            int i = rn() % NP;
            F o = PF[i];
            PF[i] = fx(o, uf((u128)1 << (rn() % 128)));
            acc += verify() == 1;
            n++;
            PF[i] = o;
        }
        printf("proof flips accepted %d/%d\n", acc, n);
        acc = n = 0;
        for (int k = 0; k < neg / 4; k++) {
            size_t i = 8 + rn() % (J * no - 8);
            u64 b = 1ULL << (rn() & 63);
            OUT[i] ^= b;
            acc += verify() == 1;
            n++;
            OUT[i] ^= b;
            i = 8 + rn() % (J * 21 - 8);
            IN[i] ^= b;
            acc += verify() == 1;
            n++;
            IN[i] ^= b;
        }
        printf("statement flips accepted %d/%d\n", acc, n);
        acc = n = 0;
        int hist[2] = {0};
        for (int k = 0; k < neg / 4; k++) {
            FL = rn() % NR;
            FG = rn() % (J / 8);
            int nn = rn() & 7, la = rn() % 25, z = rn() & 63;
            memset(FMK, 0, sizeof FMK);
            FBIT = 1 << nn;
            ((u8 *)(FMK + la))[z] = FBIT;
            FO = (FG * 25 + la) * 64 + z;
            prove();
            u64 S[25] = {0};
            memcpy(S, IN + (FG * 8 + nn) * 21, 168);
            kp(S, NR);
            int ch = 0;
            for (int i = 0; i < no; i++) ch |= S[i] != OUT[FG * 8 * no + 8 * i + nn];
            int r = verify();
            if (ch) {
                acc += r == 1;
                n++;
                hist[r == 0 ? (FL == 0) : (-r - 1 == FL - 1)]++;
            }
        }
        FL = -1;
        printf("mid-layer faults accepted %d/%d (caught exactly one layer below: %d)\n", acc, n, hist[1]);
        acc = n = 0;
        for (CH_S = 1; CH_S < 5; CH_S++)
            for (CH_L = 0; CH_L < NR; CH_L += 3) {
                prove();
                acc += verify() == 1;
                n++;
            }
        printf("stage lies accepted %d/%d\n", acc, n);
        CH_L = -1;
        prove();
        printf("honest again %d\n", verify());
    }
}
