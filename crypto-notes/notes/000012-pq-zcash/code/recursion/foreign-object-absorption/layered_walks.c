/*
 * Heuristic search for the open problem "How good can a walk be?".
 *
 * For random shapes of in-regular layered walks with ternary 96-byte calls, this program
 * estimates how many bits an attacker must guess (the value of a cover). The attacker may
 * guess several cores in each layer and keep the nodes between them. Smaller bits mean a
 * stronger attack, so the printed bits are an upper bound on the security of that shape
 * against these covers.
 *
 * Each shape has a ternary tree without data above the walk, then R repetitions of a short
 * pattern of layers, then a short ternary tail whose last layer holds data. One or two
 * disjoint walks share the graph and the budget. For each shape the program prints the bits
 * per call, the shape, the number of calls and the bits.
 *
 * Build: cc -O2 -o layered_walks layered_walks.c -lm
 * Usage: layered_walks N K q seed trials mode
 *   N       number of nodes in the graph
 *   K       budget of the cover, in data slots
 *   q       number of calls of the verifier
 *   seed    seed for rand()
 *   trials  number of shapes to print
 *   mode    0: data fills whole slots; 1: a quarter slot of data may also sit beside the slots
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

#define CORE_COUNTS 20 /* size of the grid of core counts tried in each layer */
#define MAX_SPAN 19    /* most layers from one layer of cores to the next */
#define MAX_LAYERS 300

/* The layered graph: layer i has width[i] nodes, each with outDegree[i] children in layer i+1
   and dataSlots[i] slots of data. */
int layerCount;
double width[MAX_LAYERS];
double outDegree[MAX_LAYERS];
double dataSlots[MAX_LAYERS];

/* Best cover from layer i down, when coreCount[i][g] cores are guessed in layer i:
   cost is bits plus price times slots, keptSlots the expected slots kept,
   and guessBits the bits guessed. */
static double cost[MAX_LAYERS][CORE_COUNTS];
static double keptSlots[MAX_LAYERS][CORE_COUNTS];
static double guessBits[MAX_LAYERS][CORE_COUNTS];
static double coreCount[MAX_LAYERS][CORE_COUNTS];

/* Returns the smaller of two numbers. */
double min_d(double a, double b) {
    if (a < b) {
        return a;
    }
    return b;
}

/* Finds, by dynamic programming from the last layer up, the cover of one walk that minimizes
   bits + price * slots, where the price is the multiplier raised by up to 12% with depth.
   Returns the bits that the walk must guess, and sets *slots to the expected data slots kept. */
double bestCover(double multiplier, double *slots) {
    for (int i = layerCount - 1; i >= 0; i--) {
        double logWidth = log2(width[i]);
        double price = multiplier * (1 + 0.12 * i / layerCount);
        for (int g = 0; g < CORE_COUNTS; g++) {
            /* Guess 'cores' nodes of layer i, spaced logarithmically from 1 to the width. */
            double cores = floor(exp2(logWidth * g / (CORE_COUNTS - 1)) + 1e-9);
            coreCount[i][g] = cores;
            double coreSlots = dataSlots[i] * cores;
            double coreBits = log2(width[i] / cores);

            /* Option: keep every descendant of the cores, with no further guess. */
            double routes = 1;
            double belowSlots = 0;
            for (int x = i + 1; x < layerCount; x++) {
                routes *= outDegree[x - 1];
                belowSlots += dataSlots[x] * min_d(width[x], cores * routes);
            }
            double best = price * belowSlots;
            double bestSlots = belowSlots;
            double bestBits = 0;

            /* Option: guess the next cores in layer j, and keep data between the two layers of cores. */
            for (int j = i + 1; j < layerCount && j <= i + MAX_SPAN; j++) {
                double belowCoreSlots[MAX_SPAN];
                double bottomShare[MAX_SPAN];
                double pairSlots = 0;
                int dataLayers = 0;
                double routesDown = 1;
                double routesSpan = 1;
                for (int x = i; x < j; x++) {
                    routesSpan *= outDegree[x];
                }
                for (int x = i + 1; x < j; x++) {
                    routesDown *= outDegree[x - 1];
                    if (dataSlots[x] > 0) {
                        double routesUp = routesSpan / routesDown;
                        double ancestors = min_d(width[x], width[x] * routesUp / width[j]);
                        belowCoreSlots[dataLayers] = dataSlots[x] * min_d(width[x], cores * routesDown);
                        bottomShare[dataLayers] = routesUp / width[j];
                        dataLayers++;
                        pairSlots +=
                            dataSlots[x] * (min_d(routesDown, ancestors) +
                                            ancestors * min_d(1, (cores - 1) * routesDown / width[x] * 1.0001));
                    }
                }
                for (int h = 0; h < CORE_COUNTS; h++) {
                    double bottomCores = coreCount[j][h];
                    double sampled = 0;
                    double reachable = 0;
                    for (int y = 0; y < dataLayers; y++) {
                        sampled += belowCoreSlots[y] * min_d(1, (bottomCores - 1) * bottomShare[y] * 1.0001);
                        reachable += belowCoreSlots[y];
                    }
                    double spanSlots = min_d(sampled + pairSlots, reachable);
                    double value = price * spanSlots + cost[j][h];
                    if (value < best) {
                        best = value;
                        bestSlots = spanSlots + keptSlots[j][h];
                        bestBits = guessBits[j][h];
                    }
                }
            }
            cost[i][g] = best + coreBits + price * coreSlots;
            keptSlots[i][g] = bestSlots + coreSlots;
            guessBits[i][g] = bestBits + coreBits;
        }
    }
    *slots = keptSlots[0][CORE_COUNTS - 1];
    return guessBits[0][CORE_COUNTS - 1];
}

/* Bits guessed by a cover of 'walks' disjoint walks, each with the given budget of slots.
   Searches the price by bisection until the expected slots fall between 86% and 96% of the
   budget, and charges the Markov loss for exceeding the budget. */
double coverBits(double budget, int walks) {
    double best = 1e9;
    double lo = log(0.05 / budget);
    double hi = log(400 / budget);
    double slots;
    for (int it = 0; it < 14; it++) {
        double mid = (lo + hi) / 2;
        double bits = bestCover(exp(mid), &slots);
        if (slots < 0.96 * budget) {
            double value = walks * bits - log2(1 - slots / budget);
            if (value < best) {
                best = value;
            }
            if (slots < 0.86 * budget) {
                hi = mid;
            } else {
                break;
            }
        } else {
            lo = mid;
        }
    }
    return best;
}

int main(int argc, char **argv) {
    if (argc != 7) {
        fprintf(stderr, "usage: layered_walks N K q seed trials mode\n");
        return 1;
    }
    double nodes = atof(argv[1]);
    double budget = atof(argv[2]);
    int calls = atoi(argv[3]);
    srand(atoi(argv[4]));
    int trials = atoi(argv[5]);
    int mode = atoi(argv[6]);

    /* Node types of the repeated pattern:
       0: three children; 1: two children and one data slot; 2: one child and two data slots;
       3: two children and three data slots, in two calls; 4: three children and a quarter slot of data. */
    double typeChildren[5] = {3, 2, 1, 2, 3};
    double typeData[5] = {0, 1, 2, 3, .25};
    double typeCalls[5] = {1, 1, 1, 2, 1};
    /* Widths of pattern layers relative to the last one. */
    double ratios[] = {1, 2, 3, 4, 6, 9, .5, 1 / 3., 2 / 3., 1.5, 1 / 9., 2 / 9., 18, 12};
    /* One walk with probability 3/4, two with probability 1/4. */
    int walkChoices[4] = {1, 1, 1, 2};

    int printed = 0;
    long drawn = 0; /* since the last shape printed */
    while (printed < trials) {
        if (++drawn > 10000000) {
            fprintf(stderr, "no shape fits N and q\n");
            return 1;
        }

        /* Draw a pattern of layers. */
        int period = 1 + rand() % 5;
        int type[8];
        int walks = walkChoices[rand() % 4];
        double rel[8];
        for (int i = 0; i < period; i++) {
            if (i == period - 1) {
                type[i] = 1 + rand() % 3;
            } else if (rand() % 5) {
                type[i] = 0;
            } else {
                type[i] = 1 + rand() % 3;
            }
            if (mode == 1 && (type[i] == 0 || rand() % 3 == 0)) {
                type[i] = 4;
            }
            if (i == period - 1) {
                rel[i] = 1;
            } else {
                rel[i] = ratios[rand() % 14];
            }
        }

        /* Keep the pattern only if every layer is in-regular with an integer in-degree. */
        int valid = 1;
        double periodCalls = 0;
        double periodNodes = 0;
        for (int i = 0; i < period; i++) {
            double inDegree = typeChildren[type[i]] * rel[i] / rel[(i + 1) % period];
            if (inDegree < 1 - 1e-9 || fabs(inDegree - round(inDegree)) > 1e-6) {
                valid = 0;
            }
            periodCalls += typeCalls[type[i]];
            periodNodes += typeCalls[type[i]] * rel[i];
        }
        if (!valid) {
            continue;
        }

        /* Fit the number of periods, the base width and the height of the top tree
           to the calls per walk and the nodes per walk. */
        int tail = rand() % 3;
        int walkCalls = (calls - walks / 2) / walks;
        int height = 5;
        int periods;
        double base;
        double tailNodes = 0;
        for (int i = 0; i <= tail; i++) {
            tailNodes += pow(3, i) * rel[0];
        }
        for (int i = 0; i < 4; i++) {
            periods = (walkCalls - height - tail - 1) / periodCalls;
            if (periods < 0) {
                periods = 0;
            }
            base = nodes / walks / (periods * periodNodes + tailNodes + .5 * rel[0]);
            height = ceil(log(base * rel[0]) / log(3) - 1e-9);
            if (height < 0) {
                height = 0;
            }
        }
        if (periods < 1 || base < 30 || height + (double)periods * period + tail + 1 > 290) {
            continue;
        }

        /* Build the layers: the top tree, the repeated pattern, and the tail. */
        layerCount = 0;
        for (int i = 0; i < height; i++) {
            if (i) {
                width[layerCount] = base * rel[0] * pow(3, -(height - i));
            } else {
                width[layerCount] = 1;
            }
            if (width[layerCount] < 1) {
                width[layerCount] = 1;
            }
            outDegree[layerCount] = 3;
            dataSlots[layerCount] = 0;
            layerCount++;
        }
        for (int k = 0; k < periods; k++) {
            for (int i = 0; i < period; i++) {
                width[layerCount] = base * rel[i];
                outDegree[layerCount] = typeChildren[type[i]];
                dataSlots[layerCount] = typeData[type[i]] + (mode == 1 && type[i] < 4 ? .25 * typeCalls[type[i]] : 0);
                layerCount++;
            }
        }
        for (int i = 0; i <= tail; i++) {
            width[layerCount] = base * rel[0] * pow(3, i);
            outDegree[layerCount] = 3;
            if (i == tail) {
                dataSlots[layerCount] = 3;
            } else {
                dataSlots[layerCount] = 0;
            }
            layerCount++;
        }

        /* Count the verifier's calls, bound the attacker's bits, and print the shape. */
        double totalCalls = walks * (height + periods * periodCalls + tail + 1) + walks / 2;
        double bits = coverBits(budget / walks, walks);
        double bitsPerCall = bits / totalCalls;
        printf("%.3f N=%.0f t=%d tail=%d pat=", bitsPerCall, nodes, walks, tail);
        for (int i = 0; i < period; i++) {
            printf("%d/%.2f ", type[i], rel[i]);
        }
        printf("W=%.0f calls=%.0f bits<=%.1f\n", base, totalCalls, bits);
        fflush(stdout);
        printed++;
        drawn = 0;
    }
}
