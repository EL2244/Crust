// wallets SET N SEED FILE [PROCESSES]: a table of roots and N cells, in versions of one to three cells. The file holds
// the table, then each record and body. wallets SET test: false witnesses, one rule at a time. wallets SET false FILE:
// 64 cells, then six false ones for test_forgeries.c, each as its slot, record, body and the ports of its key proofs.
// All keys and randomness come from SEED, so these are test wallets only.
#include "cell.h"
#include <random>
#include <sys/wait.h>
#include <fcntl.h>
#include <unistd.h>
static std::mt19937_64 g;
template <class T> void draw(T &x) {
    for (auto &b : x) b = g();
}
struct Cell {
    CellStatement x{};
    CellWitness w;
    std::array<u8, 128> sk[2];
    Word seed;
}; // seed: the provers' seed key and fresh bytes, from SEED so that runs repeat
static std::vector<Cell> cells;
static Word table[ROOTS];
struct Policy {
    std::array<u8, 128> sk[3];
    Word level[5][16];
    int t;
    explicit Policy(int t_) : t(t_) {
        for (int i = 0; i < 16; i++)
            if (i < 3) {
                draw(sk[i]);
                Word l, r;
                memcpy(l.data(), sk[i].data(), 64);
                memcpy(r.data(), sk[i].data() + 64, 64);
                level[0][i] = cell_h(C_KEY, l, r);
            } else
                level[0][i] = {};
        for (int d = 0; d < 3; d++)
            for (int i = 0; i < 8 >> d; i++) level[d + 1][i] = cell_h(C_MEMBER, level[d][2 * i], level[d][2 * i + 1]);
    }
    void seat(Action &a, int idx) const {
        a.t = t;
        a.idx = idx;
        a.key = a.member = level[0][idx];
        for (int d = 0; d < 4; d++) a.policy_path[d] = level[d][(idx >> d) ^ 1];
    }
};
// A range covers the version. Two of three keys approve its first run of actions, and from action 2 a second policy
// takes over
static void make(int n) {
    cells.resize(n);
    static const int sizes[] = {1, 2, 1, 3, 1};
    for (auto &r : table) draw(r);
    for (int i = 0, v = 0; i < n; v++) {
        int c = std::min(sizes[v % 5], n - i);
        Policy p(2), q(1);
        Scope sc{0, u64(2 * c - 1), 1000 + 64 + g() % 1152, 5000};
        Slot32 sighash;
        draw(sighash);
        int64_t pv = v % 3 ? 0 : int64_t(g() % 2001) - 1000;
        for (int k = 0; k < c; k++) {
            Cell &z = cells[i + k];
            z.x.index = k;
            z.x.cells = c;
            z.x.height = 1000;
            z.x.fee = 1000;
            z.x.pv = pv;
            z.x.sighash = sighash;
            draw(z.seed);
            for (int j = 0; j < 2; j++) {
                Action &a = z.w.a[j];
                int e = 2 * k + j;
                const Policy &o = e < 2 ? p : q;
                int idx = e == 1 ? 2 : 0;
                o.seat(a, idx);
                z.sk[j] = o.sk[idx];
                a.sw = e == 0 || e == 2;
                a.act = e < 3;
                a.sc = sc;
                draw(a.nk);
                draw(a.rand);
                draw(a.beside);
                draw(a.rand_out);
                draw(a.alpha);
                draw(a.blind);
                draw(a.other);
                draw(a.address_out);
                a.side = g() & 1;
                a.v = 100000 + g() % (1ULL << 40);
                a.amt = g() % 50000;
                a.root = 0;
                if (e == 3) a.v = a.amt = 0, a.root = -1;
                if (e == 4) a.mint = 1, a.side = 0, a.v = 0, a.amt = 1ULL << 30;
                a.v_out = (a.mint ? a.amt : a.side ? a.v : a.v - a.amt) - (e ? 0 : pv);
            }
        }
        i += c;
    }
    int per = 4;
    while (2 * n > per * ROOTS) per *= 2;
    int low = __builtin_ctz(per);
    for (int e = 0; per * e < 2 * n; e++) {
        std::vector<std::vector<Word>> l(low + 1);
        u64 at = g() % (1 << (STEPS - low)) << low;
        Word up[STEPS];
        for (auto &w : up) draw(w);
        for (int k = 0; k < per; k++) {
            int a = per * e + k;
            l[0].push_back(a < 2 * n ? cells[a / 2].w.a[a & 1].leaf() : Word{});
        }
        for (int d = 0; d < low; d++)
            for (int k = 0; k < per >> (d + 1); k++) l[d + 1].push_back(cell_h(C_NODE, l[d][2 * k], l[d][2 * k + 1]));
        table[e] = climb_h(C_NODE, C_NODE, 0, l[low][0], STEPS - low, at >> low, up + low);
        for (int k = 0; k < per && per * e + k < 2 * n; k++) {
            Action &a = cells[(per * e + k) / 2].w.a[k & 1];
            a.at = at + k;
            if (a.root >= 0) a.root = e;
            for (int d = 0; d < STEPS; d++) a.path[d] = d < low ? l[d][(k >> d) ^ 1] : up[d];
        }
    }
    Head name = Blake("end-to-end ledger: table").head(table, sizeof table);
    LinkState s;
    for (auto &z : cells) {
        memcpy(z.x.table.data(), name.b, 32);
        if (!z.x.index) s = {}, s.u = (1ULL << 62) - z.x.pv;
        z.w.in = s;
        for (int j = 0; j < 2; j++) {
            Action &a = z.w.a[j];
            z.x.nf[j] = nullifier(a.wide());
            z.x.cm[j] = cell_h(C_NOTE, join(a.rand_out.data(), z.x.nf[j].data()), a.address_out, a.v_out);
            if (a.sw) s.need = a.t, s.last = 0;
            if (a.act) s.need--, s.last = a.idx + 1;
            s.open = 2 * z.x.index + j < a.sc.hi;
            s.sc = s.open ? a.sc : Scope{};
            s.pol = s.open ? a.policy() : Word{};
            if (!s.open) s.last = 0;
            s.u += (a.mint ? a.amt : a.side ? a.v : a.v - a.amt) - a.v_out;
        }
        s.salt = {};
        if (z.x.index + 1 < z.x.cells) draw(s.salt);
        z.w.salt_out = s.salt;
    }
}
static Systems *Y;
static double spent[2];
// RowProver::prove, with one coefficient of g changed before it is sent
static bool false_g(RowProver &p, Rows &w, const u8 *ports, const u8 *seed, const u8 *fresh, LeafRecord &r,
                    LeafBody &b) {
    const RowShape &s = p.s;
    r.sys = &p.y;
    b.size(s);
    memcpy(b.top.data(), ports, 64 * s.ports);
    Tape t(seed, fresh, p.y, r.x, w);
    alignas(64) u64 u0[1024];
    t.read(b.first, 32);
    p.randomize(w, t, u0);
    p.quotients(w);
    p.coefficients(w, u0);
    p.commit(b);
    u8 c[64], rt[64];
    memcpy(c, b.first, 32);
    memcpy(c + 32, p.y.id.b, 32);
    Sha256 h = p.y.prefix(r, 0);
    for (int i = 0; i < LEAF_ROUNDS; i++) {
        if (i == 1) p.second(r, b), b.message[0][0] ^= 1;
        if (i == 2) p.y.after_second(r), p.third(w, r, b);
        if (i == 3) p.y.after_third(r), p.fourth(r, b);
        StringShape f = i ? s.message(i - 1) : s.top();
        hash(f.tag, i ? b.message[i - 1].data() : b.top.data(), f.bytes, rt, 0, f.aligned);
        if (!p.grind(r, i, h, c, rt, b.nonce[i])) return false;
    }
    p.open(r, b);
    return true;
}
// cheat: 1 nothing is checked, 2 g is false too; keys gets the ports of the key proofs
static bool prove(const Cell &z, u8 *rec, u8 *body, int cheat = 0, u8 *keys = 0) {
    static RowProver pc(Y->cell), pk(*Y->key);
    static LeafRecord two[2];
    u8 seed[32], fresh[32], ports[CELL_PORTS][64], rk[64];
    memcpy(seed, z.seed.data(), 32);
    memcpy(fresh, z.seed.data() + 32, 32);
    memcpy(rec, &z.x, sizeof z.x);
    Assignment a;
    double t = now();
    Y->cell.assign(z.x, z.w, a, ports);
    if (!cheat && Y->cell.broken(z.x, a, ports)) return false;
    for (int i = 0; i < 3; i++) {
        const RowShape &s = Y->of(i).s;
        Rows w(s);
        LeafBody b;
        LeafRecord &r = two[i > 0];
        if (i)
            Y->key->lay(w, z.sk[i - 1].data(), z.w.a[i - 1].secret().data(), rk),
                r.x.assign(z.x.sighash.begin(), z.x.sighash.end());
        else
            Y->cell.lay(w, a), r.x.assign(rec, rec + sizeof z.x);
        if (!i && cheat == 2
                ? !false_g(pc, w, ports[0], seed, fresh, r, b)
                : !(i ? pk : pc).prove(w, i ? rk : ports[0], seed, fresh, r, b) || (!cheat && leaf_check(r, b, 0)))
            return false;
        if (i && keys) memcpy(keys + 64 * (i - 1), rk, 64);
        for (int k = 0, o = Y->stub[i]; k < 4; o += s.digest[k++]) memcpy(rec + o, r.d[k], s.digest[k]);
        Bytes o = leaf_wire(r, b, !i);
        memcpy(body, o.data(), o.size());
        body += o.size();
        spent[i > 0] += now() - t;
        t = now();
    }
    return true;
}
static void tests() {
    make(8);
    Y->cell.set_table(table);
    u8 ports[CELL_PORTS][64];
    Assignment a;
    int honest = 0;
    for (auto &z : cells)
        Y->cell.assign(z.x, z.w, a, ports),
            honest += !Y->cell.broken(z.x, a, ports) && !memcmp(ports[PORT_IN], z.w.in.hash().data(), 64);
    printf("calls %d, glue equations %zu, rows %d, honest witnesses satisfied %d/8\n", CELL_CALLS,
           Y->cell.rel.glue.size(), Y->cell.s.rows, honest);
    auto t = [&](const char *name, int i, auto f) {
        Cell z = cells[i];
        f(z.x, z.w);
        Y->cell.assign(z.x, z.w, a, ports);
        int b = Y->cell.broken(z.x, a, ports);
        Word end = z.x.end(false);
        printf("%s: %s\n", name,
               b ? "an equation fails"
               : z.x.index + 1 == z.x.cells && memcmp(ports[PORT_OUT], end.data(), 64)
                   ? "the last link is not the end state"
                   : "SATISFIED");
    };
#define T(name, i, ...)                                \
    t(name, i, [&](CellStatement &x, CellWitness &w) { \
        Action &a = w.a[0], &b = w.a[1];               \
        __VA_ARGS__;                                   \
    });
    auto redo = [](CellStatement &x, Action &a, int j) {
        x.cm[j] = cell_h(C_NOTE, join(a.rand_out.data(), x.nf[j].data()), a.address_out, a.v_out);
    };
    T("a note outside the tree", 0, a.rand[0] ^= 1)
    T("another root of the table", 0, a.root++)
    T("value without a root", 0, a.root = -1)
    T("a wrong sibling", 0, b.path[20][3] ^= 1)
    T("an output worth one more", 0, a.v_out++, redo(x, a, 0))
    T("another commitment", 0, x.cm[1][5] ^= 1)
    T("another nullifier in the output", 0, x.nf[0][0] ^= 1)
    T("one approval short", 0, b.act = 0)
    T("the same member twice", 0, b.idx = a.idx, b.member = b.key = a.key, memcpy(b.policy_path, a.policy_path, 256))
    T("a key outside the policy", 0, b.key[0] ^= 1)
    T("no switch at the start of a range", 0, a.sw = 0)
    T("a switch with approvals owed", 0, b.sw = 1)
    T("a new policy without a switch", 2, a.sw = 0)
    T("an approval that is not owed", 2, b.act = 1)
    T("another scope within a range", 0, b.sc.cap++)
    T("a range that starts elsewhere", 0, a.sc.lo = b.sc.lo = 1)
    T("a range left open", 0, a.sc.hi = b.sc.hi = 2)
    T("an action past its range", 2, w.in.sc.hi = a.sc.hi = b.sc.hi = 1)
    T("a deadline too early", 0, x.height += 1153)
    T("a deadline too late", 0, x.height = 0, a.sc.deadline = b.sc.deadline = 1217)
    T("a fee above the cap", 0, x.fee = 5001)
    T("a cap above the first output", 0, a.sc.cap = b.sc.cap = a.v_out + 1) T("a mint on the second side", 6, a.side = 1)
                                         T("a mint with a value", 6, a.v = 1) T("value moved out of the pool", 0, w.in.u++)
}
static void forge(const char *file) {
    g.seed(3);
    make(64);
    Y->cell.set_table(table);
    FILE *f = fopen(file, "wb");
    fwrite(table, sizeof table, 1, f);
    Bytes b(Y->record + Y->body + 128);
    for (auto &z : cells) {
        if (!prove(z, b.data(), b.data() + Y->record)) abort();
        fwrite(b.data(), b.size() - 128, 1, f);
    }
    for (int k = 0; k < 6; k++) {
        u32 i = k == 4 ? 2 : 0;
        Cell z = cells[i];
        Action &a = z.w.a[0];
        if (k == 0) a.path[20][3] ^= 1;
        if (k == 1) z.x.nf[0][0] ^= 1;
        if (k == 2) a.v_out++;
        if (k == 4) z.x.sighash[0] ^= 1;
        if (k == 5) draw(z.sk[0]);
        z.x.cm[0] = cell_h(C_NOTE, join(a.rand_out.data(), z.x.nf[0].data()), a.address_out, a.v_out);
        if (!prove(z, b.data(), b.data() + Y->record, 1 + (k == 3), &b[b.size() - 128])) abort();
        fwrite(&i, 4, 1, f);
        fwrite(b.data(), b.size(), 1, f);
    }
    fclose(f);
}
int main(int c, char **v) {
    leaf_kernels_init();
    static Systems y(atoi(v[1]));
    Y = &y;
    if (c < 4) return tests(), 0;
    if (c < 5) return forge(v[3]), 0;
    int n = atoi(v[2]), np = c > 5 ? atoi(v[5]) : 1, fd = open(v[4], O_RDWR | O_CREAT | O_TRUNC, 0644);
    g.seed(atoll(v[3]));
    make(n);
    Y->cell.set_table(table);
    write(fd, table, sizeof table);
    double *t = (double *)mmap(0, 24 * n, 3, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    for (int p = 0; p < np; p++)
        if (!fork()) {
            Bytes b(Y->record + Y->body);
            for (int i = p; i < n; i += np) {
                spent[0] = spent[1] = 0;
                t[2 * n + i] = prove(cells[i], b.data(), b.data() + Y->record);
                t[i] = spent[0];
                t[n + i] = spent[1] / 2;
                pwrite(fd, b.data(), b.size(), sizeof table + b.size() * i);
            }
            _exit(0);
        }
    while (wait(0) > 0);
    int ok = 0;
    for (int i = 0; i < n; i++) ok += t[2 * n + i];
    std::sort(t, t + n);
    std::sort(t + n, t + 2 * n);
    printf("set %s: %d of %d cells proved and checked, stubs %zu bytes, bodies %d bytes, upload %zu bytes\n", v[1], ok,
           n, Y->record - sizeof(CellStatement), Y->body, Y->record - sizeof(CellStatement) + Y->body);
    fprintf(stderr, "median ms: cell proof %.1f, key proof %.1f\n", t[n / 2], t[n + n / 2]);
}
