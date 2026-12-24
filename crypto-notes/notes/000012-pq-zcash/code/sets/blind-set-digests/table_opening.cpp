// g++ -O3 -march=native -fno-strict-aliasing table_opening.cpp -o table_opening && ./table_opening
// Opens table digests of 2^13 and 2^7 slots, counts the messages, and alters lists of 2^10 slots. Checks go to stdout,
// times to stderr.
#include "opening.h"

static void report(const List &l) {
    size_t n = l.slot.size();
    int lg = __builtin_ctzll(n);
    Vec y = table_digest(l);
    double best = 1e9;
    Times at = {};
    int ok = 0;
    for (int run = 0; run < 5; run++) {
        ok = open_list(l, y, n);
        double sum = took.columns + took.pass + took.table + took.windows + took.sums + took.values;
        if (sum < best) {
            best = sum;
            at = took;
        }
    }
    size_t bytes = counted.bytes_table + counted.bytes_values;
    printf(
        "2^%d slots: result %d; %d rounds; messages %zu + %zu bytes, %.1f calls at 14,000 bits; verifier's products in K %llu\n",
        lg, ok, counted.rounds, counted.bytes_table, counted.bytes_values, bytes * 8 / 14000.,
        (unsigned long long)counted.products);
    fprintf(
        stderr,
        "2^%d slots, prover in ms: columns %.0f, pass %.0f, tables %.0f, windows %.0f, power sums %.0f, values %.0f; total %.0f. Final verifier's pass %.0f\n",
        lg, at.columns, at.pass, at.table, at.windows, at.sums, at.values, best, counted.pass);
}

int main() {
    ntt_init(2 * LEN_H);
    Hash id = blake3("id", 2);
    table_setup(id);
    printf("digest %d bytes, string %.2f GB, slot %zu bits\n", (ROWS * 32 + 14 + 7) / 8,
           (double)COLUMNS * ROWS * 4 / 1e9, 8 * sizeof(Slot));
    printf("deferred claims: B %d bytes, h %d bytes\n", (2 + LOG_COL + 1) * 16, (1 + LOG_H) * 16 + 32);
    Xof r(id, 1);
    double a = now();
    vector<Slot> all = random_slots(r, CAP);
    fprintf(stderr, "polynomial values by Horner's rule: %.2f ms per element\n", (now() - a) / CAP);
    auto first = [&](size_t n) { return List{vector<Slot>(all.begin(), all.begin() + n), vector<i64>(n, 1)}; };
    report(first(CAP));
    report(first(128));

    const i64 n = 1024;
    List l = first(n);
    Vec y = table_digest(l);
    auto test = [&](const char *name, const List &m, const Vec &d, i64 size, bool values = true) {
        int plain = open_list(m, d, size, values);
        aim = bit(5) | bit(11);
        int solved = plain == 1 ? 1 : open_list(m, d, size, values);
        aim = 0;
        printf("%-52s %4d %4d\n", name, plain, solved);
    };
    auto minus = [&](const List &m) {
        Vec d = table_digest(m);
        for (int i = 0; i < ROWS; i++) d[i] = sub(y[i], d[i]);
        return d;
    };
    printf("%-52s %4s %4s\n", "lists of 2^10 slots", "as is", "end values solved");
    test("honest list (accept)", l, y, n);
    {
        List m = l;
        std::fill(m.mult.begin(), m.mult.end(), 0);
        test("empty list (accept)", m, table_digest(m), 0);
        m.mult[5] = CAP;
        test("2^13 copies of one element (accept)", m, table_digest(m), CAP);
    }
    {
        List odd = l, even = l;
        for (int i = 0; i < n; i++) {
            odd.mult[i] = i & 1;
            even.mult[i] = 1 - (i & 1);
        }
        test("quotient by a subset (accept)", odd, minus(even), n / 2);
        even.mult[1] = 2;
        Vec d = minus(even);
        odd.mult[1] = odd.mult[3] = 0;
        test("quotient not contained, a list of that size (reject)", odd, d, n / 2 - 2);
        odd.mult[1] = -1;
        odd.mult[3] = 1;
        test("the same, with multiplicity -1 (reject)", odd, d, n / 2 - 2);
    }
    for (int a : {3, 40}) {
        List m = l;
        std::swap(((u16 *)m.slot[0].word)[a], ((u16 *)m.slot[1].word)[a]);
        test(a < 16 ? "a window of x swapped between two slots (reject)"
                    : "a window of h(x) swapped between two slots (reject)",
             m, y, n);
        test("  control, values unchecked (accept)", m, y, n, false);
    }
    {
        List m = l;
        m.slot[0].word[20] ^= 1;
        test("one bit of h(x) altered (reject)", m, y, n);
    }
    {
        List m = l;
        m.slot[9] = all[n];
        test("one element replaced (reject)", m, y, n);
        m = l;
        m.mult[9] = 0;
        m.mult[10] = 2;
        test("one element dropped, another doubled (reject)", m, y, n);
    }
    cut = 1;
    test("messages one word short (reject)", l, y, n);
    cut = 0;

    printf("%-52s %4s %4s\n", "a forgery for each check", "as is", "check left out");
    auto forge = [&](int k, const char *name, const List &m, const Vec &d, i64 size) {
        aim = bit(k);
        int with = open_list(m, d, size);
        off = bit(k);
        int without = open_list(m, d, size);
        aim = off = 0;
        printf("%-52s %4d %4d\n", name, with, without);
    };
    {
        List m = l;
        m.slot[9] = all[n];
        for (int k = 1; k <= 5; k++) forge(k, "one element replaced", m, y, n);
    }
    {
        List m = l;
        std::swap(((u16 *)m.slot[0].word)[3], ((u16 *)m.slot[1].word)[3]);
        other_x = &l;
        for (int k = 6; k <= 12; k++) forge(k, "a window of x swapped between two slots", m, y, n);
    }
    {
        List m = l;
        m.mult[1] = -1;
        forge(20, "multiplicity -1", m, table_digest(m), n - 2);
    }
    forge(21, "another size", l, y, n - 1);
    {
        List m = l;
        std::fill(m.mult.begin(), m.mult.end(), 0);
        unreduced = true;
        forge(22, "q sent in place of 0", m, table_digest(m), 0);
        unreduced = false;
        cut = -1;
        forge(22, "a word after the messages", l, y, n);
        cut = 0;
    }
}
