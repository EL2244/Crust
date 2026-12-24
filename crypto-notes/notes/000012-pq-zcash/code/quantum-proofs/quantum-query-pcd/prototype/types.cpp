// types.cpp: the types and slots of the prover's hash calls, read from a log of two honest runs in each format.
// usage: types threads
#include <set>
#include "step.h"

// A table from digests to the points that have them. App is left out.
struct Point {
    u64 key;
    u32 type;
    u8 height, named;
};
static const int LG_SIZE = 26;
static Point *table;
static vector<u64> seen(1 << 25); // one bit for each type outside App
static std::mutex lock;
static u64 points, repeats, repeats_off_rounds, odd_slots, equal_types, named_twice, slotless, shape_sum;
static std::map<u32, int> tree_height;

static u64 mix(u64 x) {
    x ^= x >> 32;
    x *= 0x9e3779b97f4a7c15ULL;
    return x ^ x >> 29;
}
static u64 key_of(const K *d) {
    return mix((u64)d[0]) ^ (u64)(d[0] >> 64) ^ mix((u64)d[1] + 1) ^ mix(~(u64)(d[1] >> 64));
}
static Point *find(u64 key) {
    u64 i = key >> (64 - LG_SIZE);
    while (table[i].type && table[i].key != key) i = (i + 1) & ((1u << LG_SIZE) - 1);
    return table + i;
}
static bool in_chain(u32 t) { return t >> 28 == 8; }
static int tree_of(u32 t) { // the Merkle tree that a type belongs to, or -1
    if (t >> 29 == 5) return t >> 27 & 3;
    if (t >> 30 != 3) return -1;
    int k = 3;
    while ((int)(t >> 25 & 31) < P.sh[k].code) k--;
    return k;
}
static void log_call(const K *x, u32 type, const K *y, int, int) {
    if (!(type >> 31)) return;
    std::lock_guard<std::mutex> g(lock);
    Point *me = find(key_of(y));
    if (me->type == type) return; // the same point again, as when the prover verifies its own proof
    u64 &w = seen[(type & 0x7fffffff) >> 6], b = 1ULL << (type & 63);
    bool again = w & b;
    w |= b;
    if (again)
        repeats++, repeats_off_rounds += !in_chain(type);
    else
        points++;
    std::set<u32> below;
    int height = 1;
    for (int j = 0; j < 9; j++) {
        Point *c = find(key_of(x + j));
        if (!c->type) continue;
        odd_slots += j & 1;
        equal_types += !below.insert(c->type).second;
        if (!again) named_twice += c->named++ > 0, shape_sum += mix(mix((u64)type << 32 | c->type) + j);
        if (tree_of(c->type) >= 0) height = std::max(height, c->height + 1);
    }
    slotless += below.empty();
    *me = {key_of(y), type, (u8)height, 0};
    if (tree_of(type) >= 0) tree_height[tree_of(type)] = std::max(tree_height[tree_of(type)], height);
}

int main(int argc, char **argv) {
    if (argc != 2 || atoi(argv[1]) < 1) DIE("usage: types threads");
    P.nl = 11;
    setup(atoi(argv[1]), 0);
    world(30, 25, 40);
    table = balloc<Point>((size_t)1 << LG_SIZE);
    for (int final = 0; final < 2; final++) {
        u64 shape[2];
        for (int run = 0; run < 2; run++) {
            memset(table, 0, sizeof(Point) << LG_SIZE);
            std::fill(seen.begin(), seen.end(), 0);
            points = repeats = repeats_off_rounds = odd_slots = equal_types = named_twice = slotless = shape_sum = 0;
            tree_height.clear();
            Cheat c;
            c.term = final;
            logf_ = log_call;
            Obj o = mkleaf(1 + run, 2 + run, c); // no children, so that the log holds the points of one proof
            logf_ = 0;
            if (o.pf.empty()) DIE("no proof");
            shape[run] = shape_sum;
        }
        u64 unnamed = 0;
        for (size_t i = 0; i < (size_t)1 << LG_SIZE; i++) unnamed += table[i].type && !table[i].named;
        const Prog &V = final ? PX : PT;
        const Shape *h = P.sh + 4 * final;
        int chain = 0, first = -1, challenges = 0;
        for (auto &a : V.calls)
            if (in_chain(a.tag)) {
                if (a.J == 8 && first < 0) first = chain;
                chain++;
                challenges += a.J == 8;
            }
        printf("%s proof\n", final ? "final" : "mergeable");
        printf(" types outside App %llu; types with a second point, other than tries of a round: %llu\n",
               (unsigned long long)points, (unsigned long long)repeats_off_rounds);
        printf(" digests at odd words %llu; points that name one type twice %llu; types named twice %llu\n",
               (unsigned long long)odd_slots, (unsigned long long)equal_types, (unsigned long long)named_twice);
        printf(" points that nothing names, less refused tries: %llu (the last round)\n",
               (unsigned long long)(unnamed - repeats));
        printf(" both runs have the same slots: %s\n", shape[0] == shape[1] ? "yes" : "NO");
        u64 columns = 0;
        for (int k = 0; k < 4; k++) columns += (u64)h[k].ntop() * h[k].nv() * (h[k].bin ? 128 : 125);
        printf(" points without a slot %llu: %llu columns, 128 slices of Z and the start of the chain\n",
               (unsigned long long)slotless, (unsigned long long)columns);
        printf(" rows other than 56 in the first input of a column, trees 0 to 2:");
        for (int k = 0; k < 3; k++) {
            int n = 0;
            for (int j = 0; j < 10; j++) n += h[k].rowof(0, j) >= 0 && P.row0(k) + h[k].rowof(0, j) != 56;
            printf(" %d", n);
        }
        int tall = std::max({tree_height[0], tree_height[1], tree_height[2]});
        printf("\n heights of trees 0 to 3: %d %d %d %d\n", tree_height[0], tree_height[1], tree_height[2],
               tree_height[3]);
        printf(" rounds %d, with challenges %d; lambda = %d + %d = %d\n", chain - first, challenges, chain - first,
               tall, chain - first + tall);
    }
}
