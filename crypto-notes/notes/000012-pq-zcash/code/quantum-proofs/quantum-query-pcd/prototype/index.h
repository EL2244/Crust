// index.h: the index of the two-child format, as dump_index writes it and plain_verifier reads it.
#pragma once
#include <map>
#include <set>
#include "step.h"

// An equation is a sum of products of two words, kept as {pair of positions} -> coefficient.
typedef std::map<std::pair<u32, u32>, K> Equation;
static void add_term(Equation &e, u32 a, u32 b, K k) {
    if (a > b) std::swap(a, b);
    K &c = e[{a, b}];
    c ^= k;
    if (!c) e.erase({a, b});
}

struct Index {
    enum { GATES = 112, GROUPS = 25 };
    struct Entry {
        u32 cls, row, grid, pos;
        K coef;
    }; // class 0, or 1 + 4c + (k - 1)
    struct Gate {
        u32 out[8];
        vector<std::pair<u32, u32>> type;
    }; // type: (bit, position) pairs
    vector<Entry> entries;
    vector<u32> grid; // the position of B_s, or NO
    vector<Gate> gates;
    u32 v[2][8], ztype[3][32], T[5][56], p[4], pub[11], mask[2][4], pi[2];

    // The positions that plain_verifier fixes by formula.
    static u32 block(int gate, int j) {
        int a = gate % GATES, b = gate / GATES;
        return (j + 16 * (a % 16) + 256 * b) << 4 | a / 16;
    }
    static u32 slice(int c, int u, int j) {
        return (j + 16 * (u % 16) + 256 * (2 * (u / 16) + (c == 1))) << 4 | (c < 2 ? 0 : 7);
    }
    static u32 flag(int c, int k) { return 256 * (26 + c) << 4 | (k - 1); }
    static int outputs(int gate) {
        int b = gate / GATES;
        return b == 22 || b == 23 ? 8 : 2;
    }
    static u32 cls(int c, int k) { return 1 + 4 * c + k - 1; }

    void read(const char *name) {
        FILE *f = fopen(name, "rb");
        if (!f) DIE("no %s", name);
        auto get = [&](void *x, size_t n) {
            if (fread(x, 1, n, f) != n) DIE("short index");
        };
        auto word = [&] {
            u32 x;
            get(&x, 4);
            return x;
        };
        auto count = [&](u32 most) {
            u32 n = word();
            if (n > most) DIE("count out of range");
            return n;
        };
        K head[9];
        get(head, sizeof head);
        entries.resize(count(1 << 24));
        for (auto &e : entries) e.cls = word(), e.row = word(), e.grid = word(), e.pos = word(), get(&e.coef, 16);
        grid.resize(count(1 << 24));
        for (auto &q : grid) q = word();
        for (auto &e : entries)
            if (e.grid >= grid.size()) DIE("no grid point %u", e.grid);
        gates.resize(GATES * GROUPS);
        for (auto &g : gates) {
            get(g.out, 32);
            g.type.resize(count(1 << 12));
            for (auto &t : g.type) t.first = word(), t.second = word();
        }
        get(v, sizeof v), get(ztype, sizeof ztype), get(T, sizeof T), get(p, sizeof p);
        get(pub, sizeof pub), get(mask, sizeof mask), get(pi, sizeof pi);
        fclose(f);
    }

    // The equations of one class, by number.
    std::map<u32, Equation> equations(u32 c) const {
        std::map<u32, Equation> r;
        for (auto &e : entries)
            if (e.cls == c && grid[e.grid] != NO) add_term(r[e.row], grid[e.grid], e.pos, e.coef);
        return r;
    }
};
