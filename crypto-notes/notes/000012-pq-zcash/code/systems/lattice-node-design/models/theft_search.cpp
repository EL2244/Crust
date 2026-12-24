// A search for theft by a host, in a small model of Appendix A, Sections 2, 7 and 9.
//
// Hashes are ideal, so a descriptor is its opening. Signatures and proofs are ideal: a version is
// accepted exactly when its facts are true and every mask has been signed. The host knows all viewing
// keys, lays out any bundle, makes any number of APPROVE calls on it, and uses any of the replies.
// The user approves every screen that the device agrees to show.
//
// For every bundle and every way to get it accepted, the program tests Theorems AP(a), (c), (d) and J3
// of Appendix F (keys and delivery). Then it weakens one rule at a time and prints the first failure.
// Deadlines, holds, voids and delivery slots are left out: they carry no value. With one cell it tries every
// bundle. With two it takes fewer kinds of position (see letters) and a limit on the honest positions.
//
// The honest accounts A and B are single accounts of one seed. That gives the host the most calls: on
// two seeds, or with a shared account, A1 and A3 refuse more, and the other rules are the same.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

enum Party { A, B, HOST, PAYEE };
enum Rule { AS_STATED, OWN_POSITIONS, WEAK_A3, NO_A4, OWN_TRUSTED, NO_FLOOR, LOOSE_SPEND };
enum Tag { SP, OU, FS };
enum Blinder { TH, B2, CODE, FREE };   // H_th(theta0, dl), a B2 hash, derived from a code, anything else
enum Key { OWN_KEY, PAY_KEY, LOCK_KEY, ANY_KEY };  // how the note's randomness was derived
enum Type { SPEND, DUMMY, PAY, OWN, FEE, LOCK };

// The opening of a descriptor. "to" and "note" describe the note under id: its owner and its value.
struct Opening {
    Tag tag; Blinder th; Party th_by; Party au; int v;
    Key key; Party key_by; Party to; int note; int cap;
    bool operator==(const Opening &o) const {
        return tag == o.tag && th == o.th && th_by == o.th_by && au == o.au && v == o.v && key == o.key
            && key_by == o.key_by && to == o.to && note == o.note && cap == o.cap;
    }
};

// top: the greatest value. honest: the most positions under an honest policy. lean: fewer kinds of position.
struct Setting { Rule rule; int cells, top, dust, honest; bool lean; };

// The facts d_i and f. The fee itself is chosen later, at most cap.
static bool fact(const Setting &s, const Opening &o) {
    if (o.tag == SP) return o.th == TH && o.note == o.v && (o.to == o.au || s.rule == LOOSE_SPEND);
    if (o.tag == OU) return o.note == o.v;
    return o.note == o.v && o.cap <= o.v;
}

// A2: the descriptor that the device computes for a declared type, account and value.
// Fields that the host supplies are copied from the opening that the host has in mind.
static Opening recompute(const Setting &s, Type t, Party acct, int v, const Opening &h) {
    switch (t) {
    case SPEND: return {SP, TH, HOST, acct, v, h.key, h.key_by, h.to, h.note, 0};
    case DUMMY: return {OU, B2, HOST, acct, 0, h.key, h.key_by, h.to, h.note, 0};
    case PAY:   return {OU, CODE, acct, acct, v, PAY_KEY, acct, h.to, v, 0};
    case OWN:
        if (s.rule == OWN_TRUSTED) return {OU, B2, HOST, acct, v, h.key, h.key_by, h.to, h.note, 0};
        return {OU, B2, HOST, acct, v, OWN_KEY, acct, acct, v, 0};
    case FEE:   return {FS, h.th, h.th_by, acct, v, OWN_KEY, acct, acct, v, h.cap};
    default:    return {OU, CODE, acct, acct, 0, LOCK_KEY, acct, acct, 0, 0};
    }
}

static bool placed(Type t, int i, int u) {
    if (i == u || t == FEE) return i == u && t == FEE;
    return t == PAY ? i % 4 == 2 : t == OWN ? i % 4 >= 2 : true;
}

struct Declared { Type type; Party acct; int v; };

// Every declaration of position i that passes the device's comparison with L.
static std::vector<Declared> declarations(const Setting &s, const Opening &o, int i) {
    std::vector<Declared> out;
    for (Type t : {SPEND, DUMMY, PAY, OWN, FEE, LOCK})
        for (Party acct : {A, B})
            for (int v = 0; v <= s.top; v++)
                if (placed(t, i, 4 * s.cells - 1) && (v == 0 || (t != DUMMY && t != LOCK))
                    && recompute(s, t, acct, v, o) == o)
                    out.push_back({t, acct, v});
    return out;
}

// Every combination of fields, whether or not it makes sense.
static std::vector<Opening> all_openings(const Setting &s) {
    std::vector<Opening> out;
    const std::pair<Blinder, Party> blinders[] = {{TH, HOST}, {B2, HOST}, {CODE, A}, {CODE, B}, {FREE, HOST}};
    const std::pair<Key, Party> keys[] = {{OWN_KEY, A}, {OWN_KEY, B}, {PAY_KEY, A}, {PAY_KEY, B},
                                          {PAY_KEY, HOST}, {LOCK_KEY, A}, {LOCK_KEY, B}, {ANY_KEY, HOST}};
    for (Tag tag : {SP, OU, FS})
        for (auto [th, th_by] : blinders)
            for (Party au : {A, B, HOST})
                for (auto [key, key_by] : keys)
                    for (Party to : {A, B, HOST, PAYEE})
                        for (int v = 0; v <= s.top; v++)
                            for (int note = 0; note <= s.top; note++)
                                for (int cap = 0; cap <= (tag == FS ? s.top : 0); cap++)
                                    out.push_back({tag, th, th_by, au, v, key, key_by, to, note, cap});
    return out;
}

// The openings worth trying at position i. One whose fact is false cannot be proved, and one under an
// honest policy that no declaration matches cannot be signed. Of the rest we keep one for each choice
// of the fields that matter: a spent note's key, the fee slot's blinder and the host's own forms do not.
// A lean setting also drops the host's gifts, zero spends and lines to anyone but the payee, and honest outputs
// other than dummies, locks, own notes and payments to the payee, the last two of positive value.
static std::vector<Opening> letters(const Setting &s, int i) {
    std::vector<Opening> out;
    for (const Opening &o : all_openings(s)) {
        if (!fact(s, o) || (o.tag == FS) != (i == 4 * s.cells - 1)) continue;
        if (o.tag == SP && (o.key != ANY_KEY || o.to == PAYEE)) continue;
        if (o.tag == FS && o.th != FREE) continue;
        if (o.au == HOST) {
            bool plain = o.key == ANY_KEY && (o.to == HOST || o.tag == SP);
            bool line = o.tag == OU && o.key == PAY_KEY && o.key_by == HOST && i % 4 == 2;
            bool gift = o.tag != SP && o.key == OWN_KEY && o.to == o.key_by;
            if ((o.tag == OU && o.th != FREE) || !(plain || line || gift)) continue;
            if (s.lean && (gift || (line && (o.to != PAYEE || !o.v)) || (o.tag == SP && !o.v))) continue;
        } else {
            if (declarations(s, o, i).empty()) continue;
            bool zero = o.tag == OU && o.th == B2 && o.v == 0;
            bool own = o.key == OWN_KEY && o.key_by == o.au && o.to == o.au;
            if (zero && !own && !(o.key == ANY_KEY && o.to == HOST)) continue;
            if (s.lean && o.tag == OU) {
                bool dummy = o.th == B2 && o.key == ANY_KEY && o.to == HOST;
                bool paid = o.v > 0 && (o.key == OWN_KEY || o.to == PAYEE);
                if (!(dummy || paid || o.key == LOCK_KEY)) continue;
            }
        }
        out.push_back(o);
    }
    return out;
}

struct Body {
    int n;                    // positions
    Opening L[8];
    std::vector<Party> tin;   // owners of transparent inputs, each of value 1
    int tout;                 // transparent outputs, each of value 1
    int vbal, phi;
    std::vector<Declared> decl[8];
    int net(unsigned mask) const {
        int z = 0;
        for (int i = 0; i < n; i++)
            if (mask >> i & 1) z += L[i].tag == SP ? L[i].v : -L[i].v;
        return z;
    }
};

struct Screen {
    unsigned mask = 0, com = 0; int flo = 0;
    unsigned own[2] = {0, 0};      // each account's positions
    unsigned named = 0, coded = 0, labels = 0, signs = 0;  // positions; signs: transparent inputs
    int in[2] = {0, 0}, kept[2] = {0, 0};
    int paid = 0, fees = 0, rest = 0;  // named value, phi + cap, rest
    bool has_u = false;
};

static bool meets_floor(const Body &b, unsigned mask, unsigned com, int flo) {
    if (flo == 0 || mask == com) return true;
    return b.net(mask) + (mask >> (b.n - 1) & 1 ? flo - 1 : 0) >= 0;
}

// APPROVE, rules A1 to A6, once each position of the mask has its declaration. A set bit of
// "foreign" calls a transparent input someone else's, which only the weakened A3 allows.
static bool approve(const Setting &s, const Body &b, const Declared *d, unsigned foreign, Screen &x) {
    int u = b.n - 1, locks = 0, locks_u = 0, cap = 0;
    bool spends[2] = {false, false}, has_code[2] = {false, false};
    x.has_u = x.mask >> u & 1;
    for (int i = 0; i < b.n; i++) {
        if (!(x.mask >> i & 1)) continue;
        Party a = d[i].acct;
        x.own[a] |= 1u << i;
        if ((d[i].type == SPEND || d[i].type == DUMMY) && i % 4 < 2) x.labels |= 1u << i;
        if (d[i].type == PAY || d[i].type == LOCK) x.coded |= 1u << i, has_code[a] = true;
        if (d[i].type == SPEND) x.in[a] += d[i].v, spends[a] = true;
        if (d[i].type == PAY) x.named |= 1u << i, x.paid += d[i].v;
        if (d[i].type == OWN && d[i].v >= s.dust) x.kept[a] += d[i].v;
        if (d[i].type == LOCK) locks++, locks_u += x.has_u && a == d[u].acct;
        if (d[i].type == FEE) {
            cap = b.L[i].cap;
            if (cap > d[i].v) return false;
            if (d[i].v - cap >= s.dust) x.kept[a] += d[i].v - cap;
        }
    }
    bool several = x.own[A] && x.own[B];
    if (x.flo == 0 && x.com) return false;                                     // A1
    if (x.has_u && !(x.labels >> (u - 3) & 1)) return false;                   // A2
    if (x.coded && !x.labels) return false;
    int touts = x.has_u ? b.tout : 0;
    if (locks != touts + (x.flo != 0) || locks_u < touts) return false;
    if (x.has_u) {                                                             // A3
        Party a = d[u].acct;
        for (size_t k = 0; k < b.tin.size(); k++) {
            if (foreign >> k & 1) continue;
            if (b.tin[k] != a) return false;
            x.in[a]++, x.signs |= 1u << k;
        }
        if (b.phi < 0) return false;
        x.paid += b.tout, x.fees = b.phi + cap;
    }
    for (Party a : {A, B})
        if (has_code[a] && !spends[a] && !(x.has_u && d[u].acct == a && x.signs)) return false;
    if (several && s.rule != NO_A4 && (x.kept[A] > x.in[A] || x.kept[B] > x.in[B])) return false;  // A4
    if (x.flo) {                                                               // A5
        if (!b.tin.empty() || (x.mask & x.com) || !meets_floor(b, x.mask, x.com, x.flo)) return false;
        for (int i = 0; i < b.n; i++)
            if (x.com >> i & 1) {
                const Opening &o = b.L[i];
                if (i % 4 != 2 || o.tag != OU || o.key != PAY_KEY || o.note != o.v) return false;
            }
    }
    x.rest = x.in[A] + x.in[B] - x.kept[A] - x.kept[B] - x.paid - x.fees;      // A6
    return true;
}

// Every screen that some device shows for this body under (com, flo).
static std::vector<Screen> screens(const Setting &s, const Body &b, unsigned com, int flo) {
    std::vector<Screen> out;
    unsigned honest = 0;
    for (int i = 0; i < b.n; i++) honest |= unsigned(!b.decl[i].empty()) << i;
    unsigned claims = s.rule == WEAK_A3 ? 1u << b.tin.size() : 1;
    for (unsigned mask = honest; mask; mask = (mask - 1) & honest) {
        size_t pick[8] = {};
        for (;;) {
            Declared d[8];
            for (int i = 0; i < b.n; i++)
                if (mask >> i & 1) d[i] = b.decl[i][pick[i]];
            for (unsigned foreign = 0; foreign < claims; foreign++) {
                Screen x;
                x.mask = mask, x.com = com, x.flo = flo;
                if (approve(s, b, d, foreign, x)) out.push_back(x);
            }
            int i = 0;
            for (; i < b.n; i++) {
                if (!(mask >> i & 1)) continue;
                if (++pick[i] < b.decl[i].size()) break;
                pick[i] = 0;
            }
            if (i == b.n) break;
        }
    }
    return out;
}

// What an account loses when the body is mined with fee = cap, the worst case for it.
// A note counts as received only in a form that the account's scan finds.
static int loss(const Body &b, Party a) {
    int z = std::count(b.tin.begin(), b.tin.end(), a);
    for (int i = 0; i < b.n; i++) {
        const Opening &o = b.L[i];
        if (o.to != a) continue;
        if (o.tag == SP) z += o.note;
        else if (a == HOST || o.key == PAY_KEY || (o.key == OWN_KEY && o.key_by == a)) z -= o.note - o.cap;
    }
    return z;
}

// TWICE: an output is named on two executed screens. TAKEN: the accounts lose more than all approved
// screens showed together, whether executed or not.
enum Failure { NONE, B_A, B_C, B_D, TWICE, J3, TAKEN, KINDS };
static const char *failure_name[] = {"none", "B(a)", "B(c)", "B(d)", "named twice", "J3", "taken"};

struct Tally {
    uint64_t bodies = 0, shown = 0, accepted = 0, joint = 0, failed[KINDS] = {};
    std::string example;
};

struct Search {
    const Setting &s;
    const Body &b;
    Tally &t;
    Failure wanted;                      // record the first example of this kind
    unsigned com; int flo;
    unsigned honest;                     // positions under an honest policy
    std::vector<Screen> offer, plain;    // screens under (com, flo), and under (0, 0)
    std::vector<const Screen *> executed, extra;
    std::vector<unsigned> parts;

    bool part_ok(unsigned part) const {
        if (part == (1u << b.n) - 1 || s.rule == NO_FLOOR) return true;  // Join, or no test at closing
        return meets_floor(b, part, com, flo);
    }
    // The host signs any mask of its own positions. Merging parts that meet the floor gives one that
    // does, so it is enough to try one part, or com and one more.
    bool host_ok() const {
        unsigned h = ((1u << b.n) - 1) & ~honest;
        if (!h || part_ok(h)) return true;
        return com && (com & ~h) == 0 && part_ok(h & ~com);
    }
    // Cover the honest positions by disjoint signed masks.
    void cover(unsigned left) {
        if (!left) return sign_inputs(0);
        unsigned low = left & -left;
        for (const Screen &x : offer) {
            unsigned part = x.mask;
            if (s.rule == OWN_POSITIONS) part = x.own[A] & low ? x.own[A] : x.own[B];
            if (!(part & low) || (part & ~left) || !part_ok(part)) continue;
            bool fresh = std::find(executed.begin(), executed.end(), &x) == executed.end();
            if (fresh) executed.push_back(&x);
            parts.push_back(part);
            cover(left & ~part);
            parts.pop_back();
            if (fresh) executed.pop_back();
        }
    }
    // Each honest transparent input needs a signature from some call, executed or not.
    void sign_inputs(size_t k) {
        if (k == b.tin.size()) return check();
        unsigned have = 0;
        for (auto x : executed) have |= x->signs;
        for (auto x : extra) have |= x->signs;
        if (b.tin[k] == HOST || (have >> k & 1)) return sign_inputs(k + 1);
        for (const Screen &x : plain)
            if (x.signs >> k & 1) extra.push_back(&x), sign_inputs(k + 1), extra.pop_back();
    }
    // A coded position hashes one label position l, which every screen that holds it must hold too.
    bool labels_agree() const {
        for (int i = 0; i < b.n; i++) {
            unsigned l = ~0u;
            for (auto *list : {&executed, &extra})
                for (auto x : *list)
                    if (x->coded >> i & 1) l &= x->labels;
            if (!l) return false;
        }
        return true;
    }
    void check() {
        if (!labels_agree()) return;
        t.accepted++, t.joint += flo != 0;
        bool bad[KINDS] = {}, spends = !b.tin.empty();
        for (int i = 0; i < b.n; i++)
            if (b.L[i].tag == SP) spends = true, bad[B_A] |= b.L[i].to != HOST && !(honest >> i & 1);
        bad[B_C] = !spends;
        for (unsigned set = 1; set < 4; set++) {
            int lost = 0, middle = 0, bound = 0;
            for (Party a : {A, B})
                if (set >> a & 1) lost += loss(b, a);
            for (auto x : executed) {
                bool touches = false;
                for (Party a : {A, B})
                    if ((set >> a & 1) && x->own[a]) touches = true, middle += x->in[a] - x->kept[a];
                if (touches) bound += x->paid + x->fees + x->rest;
            }
            bad[B_D] |= lost > middle || middle > bound;
        }
        unsigned named = 0;
        int holders_of_u = 0;
        for (auto x : executed) bad[TWICE] |= named & x->named, named |= x->named, holders_of_u += x->has_u;
        bad[TWICE] |= holders_of_u > 1 && b.tout;
        if (flo && !executed.empty()) bad[J3] = b.net(honest) > -b.net(com) + b.vbal + flo - 1;
        // What all approved screens showed together: each line and fee once, and every positive rest.
        int shown = 0, fees = 0;
        named = 0;
        for (auto *list : {&executed, &extra})
            for (auto x : *list) {
                named |= x->named, shown += std::max(x->rest, 0);
                if (x->has_u) fees = x->fees + b.tout;
            }
        bad[TAKEN] = loss(b, A) + loss(b, B) > shown + fees - b.net(named);
        for (int k = 1; k < KINDS; k++) t.failed[k] += bad[k];
        // An example is kept only if an honest account loses value and, where value is taken, the host gains it.
        bool plain_harm = std::max(loss(b, A), loss(b, B)) > 0 && (wanted == B_D || loss(b, HOST) < 0);
        if (bad[wanted] && plain_harm && t.example.empty()) t.example = describe();
    }
    std::string describe() const {
        const char *who = "ABHP", *tags[] = {"spend", "output", "fee slot"};
        const char *forms[] = {"own", "pay", "lock", "free"};
        std::string out;
        char line[200];
        auto put = [&](auto... a) { snprintf(line, sizeof line, a...); out += line; };
        for (int i = 0; i < b.n; i++) {
            const Opening &o = b.L[i];
            put("    position %d: %s, au %c, value %d, ", i, tags[o.tag], who[o.au], o.v);
            if (o.tag == SP) put("note of %c\n", who[o.to]);
            else if (o.tag == OU) put("%s form, to %c\n", forms[o.key], who[o.to]);
            else put("cap %d, to %c\n", o.cap, who[o.to]);
        }
        put("    vbal %d, transparent inputs of 1 from [", b.vbal);
        for (Party p : b.tin) put("%c", who[p]);
        put("], transparent outputs of 1: %d, flo %d, com %s\n", b.tout, flo, set(com).c_str());
        for (auto *list : {&executed, &extra})
            for (auto x : *list)
                put("    screen%s: mask %s, in A %d B %d, kept A %d B %d, named %d, phi + cap %d, rest %d\n",
                    list == &extra ? " used only for a transparent signature" : "", set(x->mask).c_str(),
                    x->in[A], x->in[B], x->kept[A], x->kept[B], x->paid, x->fees, x->rest);
        put("    honest masks in the proof:%s", "");
        for (unsigned p : parts) put(" %s", set(p).c_str());
        put("\n    loss: A %d, B %d, H %d\n", loss(b, A), loss(b, B), loss(b, HOST));
        return out;
    }
    static std::string set(unsigned m) {
        std::string r = "{";
        for (int i = 0; i < 8; i++)
            if (m >> i & 1) r += (r.size() > 1 ? "," : "") + std::to_string(i);
        return r + "}";
    }
};

static void try_body(const Setting &s, Body &b, Tally &t, Failure wanted) {
    unsigned honest = 0, lines = 0;
    bool lock = false, stake = false;
    for (int i = 0; i < b.n; i++) {
        const Opening &o = b.L[i];
        honest |= unsigned(o.au != HOST) << i;
        lines |= unsigned(o.tag == OU && o.key == PAY_KEY) << i;
        lock |= o.key == LOCK_KEY, stake |= o.au != HOST || (o.tag == SP && o.to != HOST);
    }
    b.vbal = b.net((1u << b.n) - 1);  // the bundle fact leaves no choice
    const std::vector<std::vector<Party>> inputs = {{}, {A}, {B}, {HOST}, {A, A}, {A, B}, {A, HOST}, {B, HOST}};
    for (const auto &tin : inputs)
        for (b.tout = 0; b.tout <= 1; b.tout++) {
            b.tin = tin;
            b.phi = b.vbal + int(tin.size()) - b.tout;
            if (b.phi < 0 || (tin.empty() && b.vbal + b.L[b.n - 1].cap <= 0)) continue;  // K6
            if (!stake && std::count(tin.begin(), tin.end(), HOST) == int(tin.size())) continue;
            t.bodies++;
            Search q{s, b, t, wanted, 0, 0, honest, {}, screens(s, b, 0, 0), {}, {}, {}};
            q.offer = q.plain;
            t.shown += q.offer.size();
            q.cover(honest);
            if (!lock || !tin.empty()) continue;  // the floor needs a lock and no transparent input
            for (q.flo = 1; q.flo <= 2; q.flo++)
                for (unsigned com = lines;; com = (com - 1) & lines) {
                    q.com = com;
                    q.offer = screens(s, b, com, q.flo);
                    t.shown += q.offer.size();
                    if (q.host_ok()) q.cover(honest);
                    if (!com) break;
                }
        }
}

// All bodies with at most s.honest positions under an honest policy. Positions 1 and 5 play the same
// role as 0 in two cells, and 6 as 2, so their letters are taken in rising order.
static void fill(const Setting &s, const std::vector<Opening> *abc, Body &b, size_t *pick, int i, int honest,
                 Tally &t, Failure wanted) {
    if (wanted != NONE && !t.example.empty()) return;
    if (i < 0) return try_body(s, b, t, wanted);
    int twin = s.cells == 1 ? -1 : i == 0 ? 1 : i == 1 ? 5 : i == 2 ? 6 : -1;
    for (pick[i] = 0; pick[i] < abc[i].size() && (twin < 0 || pick[i] <= pick[twin]); pick[i]++) {
        b.L[i] = abc[i][pick[i]];
        int h = honest + (b.L[i].au != HOST);
        if (h > s.honest) continue;
        b.decl[i] = declarations(s, b.L[i], i);
        fill(s, abc, b, pick, i - 1, h, t, wanted);
    }
}

static Tally run(const Setting &s, Failure wanted) {
    int n = 4 * s.cells;
    std::vector<Opening> abc[8];
    for (int i = 0; i < n; i++) abc[i] = letters(s, i);
    std::vector<Tally> part(abc[n - 1].size());  // one share of the work for each fee slot
#pragma omp parallel for schedule(dynamic)
    for (size_t f = 0; f < part.size(); f++) {
        Body b;
        size_t pick[8];
        b.n = n, b.L[n - 1] = abc[n - 1][f], b.decl[n - 1] = declarations(s, b.L[n - 1], n - 1);
        int h = b.L[n - 1].au != HOST;
        if (h <= s.honest) fill(s, abc, b, pick, n - 2, h, part[f], wanted);
    }
    Tally t;
    for (const Tally &p : part) {
        t.bodies += p.bodies, t.shown += p.shown, t.accepted += p.accepted, t.joint += p.joint;
        for (int k = 0; k < KINDS; k++) t.failed[k] += p.failed[k];
        if (t.example.empty()) t.example = p.example;
    }
    return t;
}

int main(int argc, char **argv) {
    int most = argc > 1 ? atoi(argv[1]) : 4;  // honest positions in a bundle of two cells
    puts("The rules as stated. A, B: honest accounts, H: the host, P: a payee.");
    for (Setting s : {Setting{AS_STATED, 1, 2, 0, 4, false}, Setting{AS_STATED, 1, 2, 2, 4, false},
                      Setting{AS_STATED, 2, 1, 0, most, true}}) {
        Tally t = run(s, NONE);
        printf("c = %d, values up to %d, dust floor %d, up to %d honest positions%s:\n", s.cells, s.top, s.dust,
               s.honest, s.lean ? ", fewer kinds of position" : "");
        printf("    %llu bodies, %llu screens, %llu accepted versions, %llu of them with the floor on\n    failures:",
               (unsigned long long)t.bodies, (unsigned long long)t.shown, (unsigned long long)t.accepted,
               (unsigned long long)t.joint);
        for (int k = 1; k < KINDS; k++)
            printf(" %s %llu%s", failure_name[k], (unsigned long long)t.failed[k], k + 1 < KINDS ? "," : "\n");
        fflush(stdout);
    }
    struct { Rule rule; Failure wanted; const char *text; } weak[] = {
        {OWN_POSITIONS, TAKEN, "Each account signs only its own positions of the screen's mask"},
        {WEAK_A3, TAKEN, "A3 lets a transparent input be called someone else's"},
        {NO_A4, B_D, "No A4"},
        {OWN_TRUSTED, TAKEN, "The device does not recompute the commitment of an own note"},
        {NO_FLOOR, J3, "Part does not test the floor"},
        {LOOSE_SPEND, B_A, "The spend fact does not tie au to the note's policy"}};
    for (auto &w : weak) {
        std::string found;
        for (int cells = 1; cells <= 2 && found.empty(); cells++)
            for (int h = 0; h <= std::min(most, 4 * cells) && found.empty(); h++) {
                found = run({w.rule, cells, 1, 0, h, true}, w.wanted).example;
                if (!found.empty())
                    printf("\n%s. First failure of kind \"%s\", at c = %d:\n", w.text, failure_name[w.wanted], cells);
            }
        if (found.empty()) printf("\n%s. No failure of kind \"%s\".\n", w.text, failure_name[w.wanted]);
        fputs(found.c_str(), stdout), fflush(stdout);
    }
}
