// near_coins.cpp
//
// Build: g++ -O2 -std=c++17 near_coins.cpp -o near_coins
// Run:   ./near_coins p n k a
//
// Exhaustive check of Lemma 4 (unique decoding with slack) and Lemma 1 (one
// line) of "Folded Reed-Solomon proofs are sound when close tables lie on few
// lines" (Sections 3 and 4), for one row over a small prime field.
//
// Setting: prime field F_p, domain D = {0, ..., n-1}, Reed-Solomon code of
// polynomials of degree below k, agreement a, so b = n - a errors are allowed.
// A coin (challenge) y is "near" for a pair of words (W, W') if W + yW' agrees
// with some codeword on at least a points (i.e. has a survivor).
//
// Any pair with two near coins is, up to adding codewords and an affine change
// of coin, of the form W + yW' = e0 + y(e1 - e0) with wt(e0), wt(e1) <= b, so
// coins 0 and 1 are near and the "zero line" l_y = 0 holds their survivors.
// We enumerate all such pairs (e0 scaled to have leading nonzero entry 1) and:
//   * count the near coins y >= 2, and flag the pair as "off a line" if some
//     near coin has its close codeword off the zero line (Lemma 4 says this
//     cannot happen once there are more than G near coins);
//   * for slack j = 0..8, count the coins at which the zero line fits on at
//     least a points with more than j of them outside S(l, U') (the union of
//     supports), and report a violation when that count exceeds
//     c = 1 + floor((n - a)/(j + 1)) (Lemma 1).
//
// Output: number of pairs, pairs off a line, the most near coins among those,
// G = 3n/(2a - n - k + 1) as a real number, and the Lemma 1 violations.

#include <bits/stdc++.h>
using namespace std;

typedef vector<int> Vec;

// Slack values j = 0 .. kSlackCount-1 are tested against Lemma 1.
static const int kSlackCount = 9;

struct Params {
    int p, n, k, a;
    int b; // allowed errors, n - a
    int r; // syndrome length, n - k
};

// x^e mod p by repeated multiplication.
static int modPow(int x, int e, int p) {
    int result = 1;
    for (; e; e--) result = result * x % p;
    return result;
}

// Parity-check matrix of the Reed-Solomon code on {0..n-1}:
// H[x][i] = x^i / prod_{y != x} (x - y). A word has zero syndrome iff it is
// the evaluation of a polynomial of degree below k.
static vector<Vec> parityCheck(const Params &P) {
    vector<Vec> H(P.n, Vec(P.r));
    for (int x = 0; x < P.n; x++) {
        int d = 1;
        for (int y = 0; y < P.n; y++)
            if (y != x) d = d * ((x - y + P.p) % P.p) % P.p;
        d = modPow(d, P.p - 2, P.p);
        for (int i = 0; i < P.r; i++) H[x][i] = d * modPow(x, i, P.p) % P.p;
    }
    return H;
}

struct ErrorList {
    vector<Vec> errors;    // every error word of weight <= b
    vector<Vec> syndromes; // its syndrome under H
};

// Depth-first enumeration of error words of weight <= b, position by
// position, trying 0 first and then 1..p-1.
static void enumerateErrors(const Params &P, const vector<Vec> &H, Vec &e, int position, int weight, ErrorList &out) {
    if (position == P.n) {
        out.errors.push_back(e);
        Vec s(P.r);
        for (int x = 0; x < P.n; x++)
            for (int j = 0; j < P.r; j++) s[j] = (s[j] + e[x] * H[x][j]) % P.p;
        out.syndromes.push_back(s);
        return;
    }
    e[position] = 0;
    enumerateErrors(P, H, e, position + 1, weight, out);
    if (weight < P.b)
        for (int t = 1; t < P.p; t++) {
            e[position] = t;
            enumerateErrors(P, H, e, position + 1, weight + 1, out);
        }
    e[position] = 0;
}

// A syndrome read as a base-p number.
static long syndromeIndex(const Vec &s, int p) {
    long z = 0;
    for (int t : s) z = z * p + t;
    return z;
}

struct Results {
    long pairs = 0;            // pairs examined
    long offLine = 0;          // pairs with a near coin off the zero line
    int mostNearOffLine = 0;   // most near coins among those pairs
    int oneLineViolations = 0; // (pair, slack) with more than c lucky coins
};

// Analyze the pair e0 = errors[i], e1 = errors[j]; the word at coin y is
// (1 - y) e0 + y e1 = e0 + y(e1 - e0).
static void analyzePair(const Params &P, const ErrorList &L, const vector<bool> &nearSyndrome, size_t i, size_t j,
                        Vec &s, Results &res) {
    const Vec &e0 = L.errors[i];
    const Vec &e1 = L.errors[j];
    int nearCoins = 2; // coins 0 and 1 are near by construction
    int offLine = 0;
    int lucky[kSlackCount] = {0}; // lucky[q]: coins with > q fits outside S
    res.pairs++;

    // Points outside S(l, U') for the zero line: the union of supports.
    int unionSupport = 0;
    for (int x = 0; x < P.n; x++) unionSupport += e0[x] || e1[x];

    for (int y = 0; y < P.p; y++) {
        // Weight of the word at coin y = points where the zero line misses.
        int w = 0;
        for (int x = 0; x < P.n; x++) w += (e0[x] * (P.p + 1 - y) + e1[x] * y) % P.p != 0;
        if (w <= P.b)
            for (int q = 0; q < unionSupport - w && q < kSlackCount; q++) lucky[q]++;
        if (y < 2) continue;
        // Near coin: the word is within b of some codeword.
        for (int t = 0; t < P.r; t++) s[t] = (L.syndromes[i][t] * (P.p + 1 - y) + L.syndromes[j][t] * y) % P.p;
        if (nearSyndrome[syndromeIndex(s, P.p)]) {
            nearCoins++;
            if (w > P.b) offLine = 1; // close codeword is not on the zero line
        }
    }

    // Lemma 1: at most c = 1 + floor(b/(q+1)) coins, i.e. lucky*(q+1) <= q+1+b.
    for (int q = 0; q < kSlackCount; q++)
        if (lucky[q] * (q + 1) > q + 1 + P.b) res.oneLineViolations++;
    if (offLine) {
        res.offLine++;
        res.mostNearOffLine = max(res.mostNearOffLine, nearCoins);
    }
}

int main(int argc, char **argv) {
    if (argc != 5) return fputs("usage: near_coins p n k a\n", stderr), 2;
    Params P;
    P.p = atoi(argv[1]);
    P.n = atoi(argv[2]);
    P.k = atoi(argv[3]);
    P.a = atoi(argv[4]);
    if (P.k < 1 || P.a < P.k || P.n < P.a || P.p < P.n) return fputs("needs 0 < k <= a <= n <= p\n", stderr), 2;
    P.b = P.n - P.a;
    P.r = P.n - P.k;

    vector<Vec> H = parityCheck(P);

    ErrorList L;
    Vec e(P.n);
    enumerateErrors(P, H, e, 0, 0, L);

    // Table of syndromes of words within b of a codeword.
    long tableSize = 1;
    for (int j = 0; j < P.r; j++) tableSize *= P.p;
    vector<bool> nearSyndrome(tableSize);
    for (auto &s : L.syndromes) nearSyndrome[syndromeIndex(s, P.p)] = 1;

    Results res;
    Vec scratch(P.r);
    for (size_t i = 0; i < L.errors.size(); i++) {
        // Normalize by scaling: e0 is zero or has leading nonzero entry 1.
        int leading = 0;
        for (int t : L.errors[i])
            if (t) {
                leading = t;
                break;
            }
        if (leading > 1) continue;
        for (size_t j = 0; j < L.errors.size(); j++) analyzePair(P, L, nearSyndrome, i, j, scratch, res);
    }

    printf("p %d n %d k %d a %d: pairs %ld, off a line %ld, most near coins then %d, G %.2f; one-line violations %d\n",
           P.p, P.n, P.k, P.a, res.pairs, res.offLine, res.mostNearOffLine, 3.0 * P.n / (2 * P.a - P.n - P.k + 1),
           res.oneLineViolations);
    return 0;
}
