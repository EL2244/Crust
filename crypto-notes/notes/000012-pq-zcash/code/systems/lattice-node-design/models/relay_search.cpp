// Exhaustive search of clauses S2 to S4 of rule SV at one relay (Appendix A, Section 10, and Appendix F, relay).
//
// An attacker owns a few notes and offers any version of any transaction on them, at any tip. It also decides
// every eviction draw and every key that a block shows. The search visits every state that the relay can reach.
//
// A transaction (txid) is a nonempty set of notes and one of up to two labels, so that two txids can spend
// the same notes. A version is a txid, a rung and an expiry. Its keys are its notes and one key of the txid's own (a_F).
// A key that several txids share in another way, such as a pad, behaves as a note does. Epoch boundaries and
// sizes are left out: every version takes one place in the pool. In the configurations marked "wide", versions
// enter down to 1 block left, which covers block provers and S7, and a reorganization may end any record, with
// the unpooled records of its txid.
//
// Part 1 checks Lemmas SV2, SV3 and SV4 and the bound 2e of Theorem IN in every state. It drops the wait of 8 tips
// before a return and lets blocks show keys at any moment, which only adds behaviors. The rules then read the
// tip only through thresholds, so the search visits one tip between each two of them.
// Part 2 keeps the wait, steps through every tip, and finds the most entries that cost no mined position.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

constexpr int RUNGS = 3, MAX_TX = 14, SUCCEED = 16, RENEW = 12, DEPTH = 8, WAIT = 8, NO_END = 1 << 20;
constexpr size_t STATE_LIMIT = 50000000;  // per tip; a search that passes it is reported as unfinished

enum Fault { NONE, RECORDS_DIE, ANY_RETURNS, NO_TIME_TEST, EVICTED_BARS_NOTHING };
const char *FAULT_NAME[] = {"rule SV", "records end when their versions leave", "no limit of one return",
                            "a successor need not wait for 15 blocks left", "an evicted version bars only itself"};

struct Config {
    int notes, labels, expiries;
    int pool;  // 0 for a pool that strangers keep full, so that any version can be evicted at any moment
    int G;
    int end;  // the branch's last height, counted from the first expiry
    Fault fault;
    bool wide = false;
    int enter() const { return wide ? 1 : 24; }  // the least number of blocks left at entry
};

// What the relay holds of one version. EVICTED + k may return after k more tips.
enum Status : unsigned { ABSENT, POOLED, RETURNED, CLOSED, EVICTED };
bool pooled(unsigned s) { return s == POOLED || s == RETURNED; }

// Four bits for each rung and expiry of each txid.
struct State {
    std::array<uint64_t, MAX_TX> tx{};
    unsigned get(int t, int slot) const { return tx[t] >> (4 * slot) & 15; }
    void set(int t, int slot, unsigned s) { tx[t] = (tx[t] & ~(15ull << (4 * slot))) | uint64_t(s) << (4 * slot); }
    bool operator==(const State &o) const { return tx == o.tx; }
    bool operator<(const State &o) const { return tx < o.tx; }
};

uint64_t fingerprint(const State &s, uint64_t h = 0) {
    for (uint64_t w : s.tx) {
        h = (h ^ w) * 0x9e3779b97f4a7c15ull;
        h ^= h >> 32;
        h *= 0xd6e8feb86659fd93ull;
        h ^= h >> 29;
    }
    return h ? h : 1;
}

struct Version { int tx, slot; };
struct Entry { State next; Version v; bool is_return; int passed_pooled; };

struct Relay {
    Config c;
    int wait, txs, slots;
    std::vector<std::array<int, MAX_TX / 2>> relabel;  // each permutation of the notes, acting on sets of notes

    Relay(Config c, int wait) : c(c), wait(wait), txs(2 * ((1 << c.notes) - 1)), slots(RUNGS * c.expiries) {
        std::vector<int> p(c.notes);
        for (int i = 0; i < c.notes; i++) p[i] = i;
        do {
            std::array<int, MAX_TX / 2> to{};
            for (int set = 1; set < 1 << c.notes; set++) {
                int image = 0;
                for (int i = 0; i < c.notes; i++) image |= (set >> i & 1) << p[i];
                to[set - 1] = image - 1;
            }
            relabel.push_back(to);
        } while (std::next_permutation(p.begin(), p.end()));
    }
    static int notes_of(int tx) { return tx / 2 + 1; }
    static int rung(int slot) { return slot % RUNGS; }
    int expiry(int slot) const { return 64 * (slot / RUNGS); }  // heights count from the first expiry
    int last(int slot) const { return std::min(expiry(slot), c.end); }  // x*
    // The lowest anchor whose default expiry is x is x - G + 1, a multiple of 8, and S2 wants it 8 deep.
    int opens(int slot) const { return expiry(slot) - c.G + 1 + DEPTH; }
    int first_tip() const { return opens(0); }
    int last_tip() const { return last(slots - 1); }

    // The least state among those equal up to the names of notes and labels.
    State canonical(const State &s) const {
        State best;
        bool first = true;
        for (auto &to : relabel) {
            State t;
            for (int set = 0; set < txs / 2; set++) {
                t.tx[2 * to[set]] = std::max(s.tx[2 * set], s.tx[2 * set + 1]);
                t.tx[2 * to[set] + 1] = std::min(s.tx[2 * set], s.tx[2 * set + 1]);
            }
            if (first || t < best) best = t;
            first = false;
        }
        return best;
    }

    template <class F> void each_record(const State &s, F f) const {
        for (int t = 0; t < txs; t++)
            for (uint64_t w = s.tx[t]; w;) {
                int slot = __builtin_ctzll(w) / 4;
                f(Version{t, slot}, s.get(t, slot));
                w &= ~(15ull << (4 * slot));
            }
    }

    // S3: does v pass the record of w?
    bool passes(Version v, Version w, bool w_pooled, int tip) const {
        bool same = v.tx == w.tx;
        int xv = last(v.slot), xw = last(w.slot), rv = rung(v.slot), rw = rung(w.slot);
        if (same && xv >= xw && rv > rw) return true;
        bool late = xw - tip < (same ? RENEW : SUCCEED) || c.fault == NO_TIME_TEST;
        return xv > xw && late && (rv >= rw || !(w_pooled || same));
    }

    // Every offer that enters, with every draw of S4.
    template <class F> void each_entry(const State &s, int tip, F f) const {
        for (int t = 0; t < txs; t++) {
            if (t % 2 && (c.labels == 1 || s.tx[t] == s.tx[t - 1])) continue;  // equal labels give equal states
            for (int slot = 0; slot < slots; slot++) {
                unsigned own = s.get(t, slot);
                if (tip < opens(slot) || last(slot) - tip < c.enter()) continue;  // S2
                if (own != ABSENT && own != EVICTED) continue;                // S4
                Entry e{s, {t, slot}, own == EVICTED, 0};
                bool ok = true;
                int size = 1;
                each_record(s, [&](Version w, unsigned status) {
                    if (w.tx == t && w.slot == slot) return;
                    if (!(notes_of(w.tx) & notes_of(t))) { size += pooled(status); return; }
                    bool bars = c.fault != EVICTED_BARS_NOTHING || status < EVICTED;
                    ok = ok && (!bars || passes(e.v, w, pooled(status), tip));
                    if (!pooled(status)) return;
                    e.passed_pooled++;
                    e.next.set(w.tx, w.slot, c.fault == RECORDS_DIE ? ABSENT : CLOSED);
                });
                if (!ok) continue;
                e.next.set(t, slot, e.is_return && c.fault != ANY_RETURNS ? RETURNED : POOLED);
                if (size <= c.pool || c.pool == 0) { f(e); continue; }
                each_eviction(State(e.next), e.v, [&](const State &n) { e.next = n; f(e); });
            }
        }
    }

    // S4: every draw of a pooled version other than the one spared.
    template <class F> void each_eviction(const State &s, Version spared, F f) const {
        each_record(s, [&](Version w, unsigned status) {
            if (!pooled(status) || (w.tx == spared.tx && w.slot == spared.slot)) return;
            State n = s;
            n.set(w.tx, w.slot, c.fault == RECORDS_DIE ? ABSENT : status == POOLED ? EVICTED + wait : CLOSED);
            f(n);
        });
    }

    // Every key that a mined position can show: a note's, or a txid's own. f gets the number of records ended.
    // The key then stands for a new note or txid.
    template <class F> void each_mined(const State &s, F f) const {
        for (int key = 0; key < c.notes + txs; key++) {
            State n = s;
            int ended = 0;
            each_record(s, [&](Version w, unsigned) {
                if (key < c.notes ? notes_of(w.tx) >> key & 1 : w.tx == key - c.notes) {
                    n.set(w.tx, w.slot, ABSENT);
                    ended++;
                }
            });
            if (ended) f(n, ended);
        }
    }

    // A reorganization that drops the anchor of one version.
    template <class F> void each_dropped(const State &s, F f) const {
        each_record(s, [&](Version w, unsigned) {
            State n = s;
            each_record(s, [&](Version u, unsigned status) {
                if (u.tx == w.tx && (u.slot == w.slot || !pooled(status))) n.set(u.tx, u.slot, ABSENT);
            });
            f(n);
        });
    }

    // The state at a later tip. A version with too few blocks left to enter can no longer return.
    State advance(const State &s, int from, int to) const {
        State n = s;
        each_record(s, [&](Version w, unsigned status) {
            if (to >= last(w.slot)) n.set(w.tx, w.slot, ABSENT);
            else if (status >= EVICTED && last(w.slot) - to < c.enter()) n.set(w.tx, w.slot, CLOSED);
            else if (status >= EVICTED) n.set(w.tx, w.slot, std::max<int>(EVICTED, status - (to - from)));
        });
        return n;
    }

    // The tips at which some test of S2 or S3 changes its answer.
    std::vector<int> thresholds() const {
        std::vector<int> t;
        for (int slot = 0; slot < slots; slot += RUNGS)
            for (int h : {opens(slot), last(slot) - c.enter() + 1, last(slot) - SUCCEED + 1, last(slot) - RENEW + 1,
                          last(slot)})
                if (h >= first_tip() && h <= last_tip()) t.push_back(h);
        std::sort(t.begin(), t.end());
        t.erase(std::unique(t.begin(), t.end()), t.end());
        return t;
    }

    int returns_left(const State &s) const {
        int n = 0;
        each_record(s, [&](Version, unsigned status) { n += status == POOLED || status >= EVICTED; });
        return n;
    }
    std::string name(Version v) const {
        std::string s = "{";
        for (int i = 0; i < c.notes; i++)
            if (notes_of(v.tx) >> i & 1) s += char('a' + i);
        return s + "} rung " + std::to_string(rung(v.slot));
    }
};

// A set of 64-bit fingerprints. Two of 5e7 states collide with probability under 1e-4.
struct Seen {
    std::vector<uint64_t> table = std::vector<uint64_t>(1 << 10);
    size_t size = 0;
    bool insert(uint64_t h) {
        if (4 * size > 3 * table.size()) {
            std::vector<uint64_t> old(2 * table.size());
            old.swap(table);
            size = 0;
            for (uint64_t x : old)
                if (x) insert(x);
        }
        for (size_t i = h & (table.size() - 1);; i = (i + 1) & (table.size() - 1)) {
            if (table[i] == h) return false;
            if (!table[i]) { table[i] = h; size++; return true; }
        }
    }
};

// A stack of states that stores only the txids with records.
struct Stack {
    std::vector<uint64_t> words;
    void push(const State &s) {
        uint64_t n = 0;
        for (int t = 0; t < MAX_TX; t++)
            if (s.tx[t]) { words.push_back(s.tx[t] | uint64_t(t) << 40); n++; }
        words.push_back(n);
    }
    State pop() {
        State s;
        uint64_t n = words.back();
        words.pop_back();
        for (; n; n--, words.pop_back()) s.tx[words.back() >> 40] = words.back() & ((1ull << 40) - 1);
        return s;
    }
};

struct Maxima {
    int per_last = 0, early = 0, all = 0, in_pool = 0, ended = 0, passed_on_return = 0, excess = 0;
    size_t states = 0;
    bool finished = true;
    bool l2() const { return per_last <= 3 && early <= 3 && all <= 6 && in_pool <= 1; }
};

void count_records(const Relay &r, const State &s, int tip, Maxima &m) {
    for (int note = 0; note < r.c.notes; note++) {
        int per_last[3] = {}, early = 0, all = 0, in_pool = 0;
        r.each_record(s, [&](Version w, unsigned status) {
            if (!(Relay::notes_of(w.tx) >> note & 1)) return;
            int x = r.last(w.slot);
            per_last[(x + 63) / 64]++;  // expiries cut to the end of the branch fall together
            early += x - tip >= SUCCEED;
            all++;
            in_pool += pooled(status);
        });
        m.per_last = std::max({m.per_last, per_last[0], per_last[1], per_last[2]});
        m.early = std::max(m.early, early);
        m.all = std::max(m.all, all);
        m.in_pool = std::max(m.in_pool, in_pool);
    }
}

// Part 1. The bound 2e holds if entries - 2e + (returns still unused) never rises, which is tested on each move
// that makes an entry. Blocks and time only remove unused returns.
Maxima check_lemmas(Config c) {
    Relay r(c, 0);
    Maxima m;
    std::vector<int> tips = r.thresholds();
    Stack todo;
    todo.push(State());
    for (size_t i = 0; i + 1 < tips.size(); i++) {
        Seen here, later;
        Stack seeds, next;
        seeds.words.swap(todo.words);
        auto visit = [&](const State &s) {
            State n = r.canonical(s);
            if (here.insert(fingerprint(n))) todo.push(n);
        };
        while (!seeds.words.empty()) {
            visit(seeds.pop());
            while (!todo.words.empty()) {
                State s = todo.pop();
                if (here.size > STATE_LIMIT) { m.finished = false; m.states += here.size; return m; }
                count_records(r, s, tips[i], m);
                int unused = r.returns_left(s);
                r.each_entry(s, tips[i], [&](const Entry &e) {
                    if (e.is_return) m.passed_on_return = std::max(m.passed_on_return, e.passed_pooled);
                    m.excess = std::max(m.excess, (e.is_return ? 1 : -1) + r.returns_left(e.next) - unused);
                    visit(e.next);
                });
                if (c.pool == 0) r.each_eviction(s, Version{-1, -1}, visit);
                r.each_mined(s, [&](const State &n, int ended) { m.ended = std::max(m.ended, ended); visit(n); });
                if (c.wide) r.each_dropped(s, visit);
                State n = r.canonical(r.advance(s, tips[i], tips[i + 1]));
                if (later.insert(fingerprint(n))) next.push(n);
            }
        }
        m.states += here.size;
        todo.words.swap(next.words);
    }
    return m;
}

// Part 2. Over runs with no mined position, the greatest entries - 2e, and among those runs the greatest e.
struct FreeTraffic {
    struct Key {
        State s;
        int tip;
        bool operator==(const Key &o) const { return tip == o.tip && s == o.s; }
    };
    struct Hash { size_t operator()(const Key &k) const { return fingerprint(k.s, k.tip + 1000); } };
    struct Value {
        int excess, records;
        bool operator<(const Value &o) const { return excess != o.excess ? excess < o.excess : records < o.records; }
    };
    static constexpr int OPEN = -1;  // marks a state whose search is under way
    Relay r;
    std::unordered_map<Key, Value, Hash> best;
    std::vector<std::pair<State, std::string>> path;
    std::string cycle;

    Value search(const State &s, int tip) {
        auto [at, fresh] = best.try_emplace(Key{s, tip}, Value{0, OPEN});
        if (!fresh && at->second.records == OPEN && cycle.empty()) {
            size_t from = path.size() - 1;
            while (from > 0 && !(path[from - 1].first == s)) from--;
            for (size_t i = from; i < path.size(); i++) cycle += (i > from ? ", " : "") + path[i].second;
        }
        if (!fresh || !cycle.empty()) return at->second;
        Value v{0, 0};
        r.each_entry(s, tip, [&](const Entry &e) {
            path.push_back({e.next, r.name(e.v)});
            Value w = search(e.next, tip);
            path.pop_back();
            v = std::max(v, Value{w.excess + (e.is_return ? 1 : -1), w.records + !e.is_return});
        });
        if (tip + 1 <= r.last_tip() - r.c.enter()) {
            State n = r.advance(s, tip, tip + 1);
            path.push_back({n, "next tip"});
            v = std::max(v, search(n, tip + 1));
            path.pop_back();
        }
        return best[Key{s, tip}] = v;
    }
};

std::string describe(Config c) {
    char line[80];
    snprintf(line, sizeof line, "%5d %6d %8d %4s %4d %6s %4s", c.notes, c.labels, c.expiries,
             c.pool ? std::to_string(c.pool).c_str() : "full", c.G,
             c.end == NO_END ? "-" : ("x1+" + std::to_string(c.end)).c_str(), c.wide ? "yes" : "no");
    return line;
}

int main() {
    std::vector<Config> sound, faulty;
    for (int expiries : {1, 2, 3}) sound.push_back({1, 2, expiries, 0, 128, NO_END, NONE});
    for (int expiries : {1, 2, 3})
        for (int pool : {1, 0}) sound.push_back({2, 2, expiries, pool, 128, NO_END, NONE});
    for (int pool : {1, 2, 0}) sound.push_back({3, 2, 1, pool, 128, NO_END, NONE});
    for (int pool : {1, 2, 0}) sound.push_back({3, 1, 3, pool, 128, NO_END, NONE});
    for (int end : {12, 30, 40, 76}) sound.push_back({2, 2, 3, 0, 128, end, NONE});
    for (int G : {120, 144}) sound.push_back({2, 2, 3, 0, G, NO_END, NONE});
    for (int end : {NO_END, 12, 40})
        for (int pool : {1, 0}) sound.push_back({2, 2, 3, pool, 128, end, NONE, true});
    for (Fault f : {ANY_RETURNS, NO_TIME_TEST, EVICTED_BARS_NOTHING}) faulty.push_back({1, 2, 2, 0, 128, NO_END, f});
    std::vector<Config> all = sound;
    all.insert(all.end(), faulty.begin(), faulty.end());
    std::vector<Maxima> result(all.size());
    std::atomic<size_t> next{0};
    std::vector<std::thread> threads;
    for (int i = 0; i < 2; i++)
        threads.emplace_back([&] {
            for (size_t j; (j = next++) < all.size();) result[j] = check_lemmas(all[j]);
        });
    for (auto &t : threads) t.join();

    puts("Part 1. Greatest counts over all reachable states. For one key: records at one x* (SV2 allows 3), records");
    puts("with left >= 16 (3), all records (6), pooled versions (1). Then records ended by one mined position (SV3: 6),");
    puts("pooled versions passed by a return (SV4: 0), and the rise of entries - 2e + unused returns (Theorem IN: 0).");
    const char *head = "notes labels expiries pool    G    end wide      states  at x* early all pooled ended passed rise";
    int finished = 0, exceptions = 0;
    for (size_t j = 0; j < all.size(); j++) {
        const Maxima &m = result[j];
        if (j == 0 || j == sound.size()) printf("\n%s\n%s\n", j ? "Planted faults" : "Rule SV", head);
        bool holds = m.l2() && m.ended <= 6 && m.passed_on_return == 0 && m.excess <= 0;
        printf("%s %11zu %6d %5d %3d %6d %5d %6d %4d", describe(all[j]).c_str(), m.states, m.per_last, m.early, m.all,
               m.in_pool, m.ended, m.passed_on_return, m.excess);
        if (j < sound.size()) {
            printf("%s%s\n", m.finished ? "" : "  unfinished", holds ? "" : "  EXCEPTION");
            finished += m.finished;
            exceptions += !holds;
        } else {
            printf("  %s: %s\n", FAULT_NAME[all[j].fault], holds ? "not caught" : "caught");
        }
        if (j + 1 == sound.size())
            printf("finished in %d of %zu configurations, with %d exceptions\n", finished, sound.size(), exceptions);
    }

    puts("\nPart 2. Traffic with no mined position, at every tip and with the wait of 8 tips before a return.");
    puts("Two notes, one expiry, a pool of one, G = 128.");
    for (Fault f : {NONE, RECORDS_DIE, ANY_RETURNS})
        for (int wait : {WAIT, 0}) {
            if (wait == 0 && f != ANY_RETURNS) continue;
            FreeTraffic t{Relay({2, 2, 1, 1, 128, NO_END, f}, wait)};
            auto v = t.search(State(), t.r.first_tip());
            printf("%s%s: ", FAULT_NAME[f], wait ? "" : ", and no wait");
            if (!t.cycle.empty()) printf("a free cycle at one tip, with entries %s\n", t.cycle.c_str());
            else printf("at most 2e + %d entries, reached with e = %d records and %d entries\n", v.excess, v.records,
                        2 * v.records + v.excess);
        }
    return exceptions || finished < (int)sound.size();
}
