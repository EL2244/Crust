// Usage: block_sizes N MEMO SIZE...
// Proves N distinct payments with memos of MEMO bytes, then checks and merges them one at a time.
// After each SIZE payments it makes a block proof (the "seal") and checks the block.
// The environment variable K sets the number of wallet processes.
#include "driver.h"
#include <set>
#include <sys/wait.h>
#include <unistd.h>

static Led *ledger; // made after init()
#define L (*ledger)
static Acct A;
static std::vector<Held> notes;
static bool failed;

static std::string file_name(int parent, int k) { return "pay." + std::to_string(parent) + "." + std::to_string(k); }

// Mints 2N notes, one in each block, among 3,600 values of other traffic.
static void fund(int n) {
    for (int i = 0; i < 2 * n; i++) {
        notes.push_back(minto(L, A, 700));
        L.filler(3600, i);
        if (auto e = blk(L, {})) throw Err{e};
    }
}

// Payment i spends notes 2i and 2i+1: 1,296 to the payee, 100 to the fee slot and 4 as the fixed fee.
static Bu prove_payment(int i, bool first) {
    Fr frame;
    Plan P = plan(L, {{notes[2 * i], 0}, {notes[2 * i + 1], 0}}, {{&A, 1296, 0}}, {&A}, 100, 50, 4);
    P.fill((L.h + GAP) / XG_ * XG_ - 1, 0);
    TSUM = 0;
    double t = now();
    O *stamp = close("close", P, acts("w", L, P, 0), A, 1);
    WIRE.clear();
    Bu u = stamped(P.u, stamp, {}, 0);
    rec(first ? "wallet wall time, first payment" : "wallet wall time, warm (test ledger's path search in)", now() - t);
    rec("wallet nodes + slim", TSUM + tSL);
    SLW.clear();
    return u;
}

// Wallet process k of K proves every K-th payment and writes them to a file.
static void wallet(int k, int K, int n, int parent) {
    rc_ += (u64)(k + 1) << 32;
    FILE *f = fopen(file_name(parent, k).c_str(), "wb");
    if (!f) _exit(1);
    try {
        for (int i = k; i < n; i += K) {
            Bu u = prove_payment(i, i == k);
            By bytes = u.ser();
            u64 size = bytes.size();
            fwrite(&size, 8, 1, f);
            fwrite(bytes.data(), 1, size, f);
        }
    } catch (Err &e) {
        printf("wallet %d FAILED %s\n", k, e.e);
    }
    fclose(f);
    if (k == 0) {
        printf("wallet process 0 of %d, retried %d\n", K, NRT);
        table();
    }
    fflush(0);
    _exit(0);
}

static std::vector<Bu> collect(int K, int parent) {
    std::vector<Bu> v;
    for (int k = 0; k < K; k++) {
        std::string name = file_name(parent, k);
        FILE *f = fopen(name.c_str(), "rb");
        if (!f) throw Err{"no file of payments"};
        u64 size;
        while (fread(&size, 8, 1, f) == 1) {
            By bytes(size);
            if (fread(bytes.data(), 1, size, f) != size) throw Err{"short file"};
            Bu u;
            if (auto e = bparse(bytes, 0, u)) throw Err{e};
            u.xn = -u.vbal;
            v.push_back(u);
        }
        fclose(f);
        unlink(name.c_str());
    }
    return v;
}

// Releases the aggregate of the first n payments, makes the block proof and checks the block.
static void make_block(const std::vector<Bu> &v, int n, O *aggregate, double merged, bool last) {
    Fr frame;
    double t = now();
    O *release = n > 1 ? one1("release before seal", S_ID, aggregate, 0, 1) : aggregate;
    double t_release = now() - t;

    std::vector<Bu> block(v.begin() + 1, v.begin() + n);
    std::vector<const Bu *> guests;
    for (auto &x : block) {
        x.strip();
        guests.push_back(&x);
    }
    t = now();
    Bu host = stamped(v[0], release, guests, 1, "seal");
    double t_seal = now() - t;
    t = now();
    size_t hand_on = n > 1 ? wire(*release).size() : v[0].proof.size();
    double t_slim = now() - t;
    block.push_back(host);

    size_t bytes = 0;
    for (auto &x : block) bytes += x.ser().size();
    double check = 1e9;
    const char *e = 0;
    for (int k = 0; k < 3; k++) {
        t = now();
        e = blk(L, block, 0);
        check = std::min(check, now() - t);
    }
    printf(
        "BLOCK n=%d: %s; bytes %zu (%.1f a payment; memo %d; without %.1f); seal %zu B; hand-on of the aggregate %zu B\n",
        n, e ? e : "accepted", bytes, (double)bytes / n, MEMO, (double)bytes / n - MEMO, host.proof.size(), hand_on);
    printf(
        "TIME n=%d: receive and merge %.2f s, release %.3f s, seal %.3f s, in all %.1f ms a payment; slim %.3f s; block check %.1f ms\n",
        n, merged, t_release, t_seal, (merged + t_release + t_seal) * 1e3 / n, t_slim, check * 1e3);
    fflush(0);
    failed |= !!e;
    if (last) {
        e = blk(L, block, 1);
        failed |= !!e;
        printf("appended: %s\n", e ? e : "accepted");
        e = blk(L, block, 0);
        failed |= !e;
        printf("control replay: %s\n", e ? e : "ACCEPTED");
    }
    WIRE.clear();
}

int main(int ac, char **av) {
    if (ac < 4 || atoi(av[1]) < 1 || atoi(av[2]) < 0) return fputs("usage: block_sizes N MEMO SIZE...\n", stderr), 2;
    int n = atoi(av[1]);
    MEMO = atoi(av[2]);
    std::set<int> sizes;
    for (int i = 3; i < ac; i++) sizes.insert(atoi(av[i]));
    int K = getenv("K") ? atoi(getenv("K")) : 1, parent = getpid();
    if (K < 1) return fputs("K is at least 1\n", stderr), 2;
    try {
        double t = now();
        init();
        printf("setup %.0f ms\n", (now() - t) * 1e3);
        ledger = new Led;
        A = acct(1);
        fund(n);
        fflush(0);
        for (int k = 0; k < K; k++)
            if (!fork()) wallet(k, K, n, parent);
        while (wait(0) > 0) {}
        std::vector<Bu> v = collect(K, parent);
        if ((int)v.size() != n) throw Err{"missing payments"};

        size_t total = 0, least = -1, most = 0;
        for (auto &u : v) {
            total += u.proof.size();
            least = std::min(least, u.proof.size());
            most = std::max(most, u.proof.size());
        }
        printf("hand-off proof bytes mean %zu min %zu max %zu; whole upload of payment 0: %zu\n", total / n, least,
               most, v[0].ser().size());

        ssetup();
        TRUST = 1; // a proof that is unchanged is not parsed again (wire.h)
        O *aggregate[2] = {nO(), nO()};
        double merged = 0;
        for (int i = 0; i < n; i++) {
            t = now();
            ADM = 1; // with the admission test that a relay runs on receipt
            if (auto e = L.block({v[i]}, -1)) throw Err{e};
            ADM = 0;
            rec("relay check of a payment", now() - t);
            if (i == 0) {
                memcpy(aggregate[0], LAST, sizeof(O));
            } else {
                Sw &p = S_(S_MERGE);
                wv<WGen>(p).x = L.anc;
                go("merge", p, aggregate[~i & 1], LAST, *aggregate[i & 1]);
            }
            merged += now() - t;
            WIRE.clear();
            SLW.clear();
            if (sizes.count(i + 1)) make_block(v, i + 1, aggregate[i & 1], merged, i + 1 == n);
        }
    } catch (Err &e) {
        printf("FAILED %s\n", e.e);
        failed = true;
    }
    printf("refusals retried %d\n", NRT);
    table();
    fflush(0);
    _exit(failed);
}
