// Usage: merge DEPTH       honest merges, sizes, then cheats and cuts
//        merge DEPTH many  honest merges only, with norms and retries
//        merge DEPTH rule  the test of the rule that this build drops
// Times go to stderr. The exit status is 1 if a merge fails or a test has another result than
// the one expected.
#include "codec.h"
#include "prover.h"

static Prover *prover;
static vector<Object> chain;
static int surprises = 0;

static Object merge(const Object &a, const Object &b, const MergeOptions &options = {}) {
    return prover->merge(a, b, options);
}
static Object cheat(Cheat c, const Object &a, const Object &b, int at = 0, int size = 0) {
    MergeOptions options{c};
    options.at = at, options.size = size;
    return merge(a, b, options);
}

// A copy whose top node and body can be changed.
static Object altered(const Object &o) {
    Object r = o;
    r.body = make_shared<Body>(*o.body);
    r.node = make_shared<Node>(*o.node);
    return r;
}
static Node &altered_child(Node &n, int s) { return *(n.child[s] = make_shared<Node>(*n.child[s])); }

// Replaces the nodes by those that a stranger reads from their encoding, verifies the object,
// and gives it the record that Verify derives.
static int receive(Object &x) {
    x.node = decode_nodes(encode_nodes(*x.node));
    int verdict = verify(x);
    x.rec = x.node->rec, x.I = x.node->I;
    return verdict;
}

// Whether the body is accepted after it has been encoded and decoded.
static bool accepted_from_bytes(const Object &x) {
    auto body = decode(*x.node, encode(*x.node, *x.body));
    return body && !verify({x.node, body});
}

constexpr int ANY = -1; // any rejection
// The encoding leaves out what the receiver recomputes, so not every altered body has one.
enum BodyForm { IN_MEMORY, ALSO_ENCODED };

// Verifies x and then merges made on top of it, one for each further expected value.
static bool report(const char *name, Object x, vector<int> expected, BodyForm form = ALSO_ENCODED) {
    printf("%-50s", name);
    bool accepted = false, surprise = false;
    for (size_t i = 0; i < expected.size(); i++) {
        if (i) x = cheat(BAD_CHILD, x, chain[chain.size() - 2]);
        int r = receive(x);
        printf(" %d", r);
        accepted |= !r;
        surprise |= expected[i] == ANY ? !r : r != expected[i];
        if (i || form == ALSO_ENCODED) surprise |= accepted_from_bytes(x) != !r;
    }
    printf("%s%s\n", accepted ? "  ACCEPTED" : "  rejected", surprise ? "  UNEXPECTED" : "");
    surprises += surprise;
    return accepted;
}

static double median(vector<double> v) {
    sort(v.begin(), v.end());
    return v[v.size() / 2];
}
static double least(const vector<double> &v) { return *min_element(v.begin(), v.end()); }
static double most(const vector<double> &v) { return *max_element(v.begin(), v.end()); }

static void print_program() {
    printf("%s%s, control %d, id ", kHashed ? "hashed" : "riding", kLate ? ", late column" : "", kControl);
    for (int i = 0; i < 8; i++) printf("%02x", identifier[i]);
    size_t terms = 0, equations = 0;
    for (auto &form : program.wiring) terms += form.size(), equations += !form.empty();
    if (kHashed)
        printf("\nhash lanes %d, bit tests %zu, word equations %zu", hashing.lanes, hashing.tests.size(),
               hashing.equations.size());
    printf("\ncolumns %d, gates %d of %d, wiring equations %zu (exponents 64 to %zu, %zu terms)\n", P, program.gates,
           M - NQ, equations, E_WIRING + program.wiring.size() - 1, terms);
    printf("positions of I used %zu, groups %zu, sites %zu, rows of B used %d\n",
           program.own.size() + hashing.tests.size(), program.groups.size(), program.sites.size(), ROWS_USED);
    printf("degree of Phi at infinity, for any copies: %d, below 3m = %d\n", program.degree, 3 * M);
    printf("psi table: no value is likelier than under chi by more than a factor 1 + 2^%.1f, "
           "and no psi by more than 1 + 2^%.1f\n",
           log2(psi_excess), log2(expm1(97 * D * log1p(psi_excess))));
    printf("compiled validator: %zu additions for the wiring\n", validator.additions());
}

// Node i merges node i - 1 with node i - 2, or with itself when 5 divides i.
static void honest_merges(int depth, bool verbose) {
    MergeOptions checked;
    checked.cross_check = true;
    int failed = decide(dummy.rec, dummy.I, *dummy.body);
    printf("dummy: decide %d\n", failed);
    vector<double> merge_ms, decide_ms, encode_ms, decode_ms, bytes, rms, norm[6];
    double best_phases[PHASES];
    int retried[3] = {0, 0, 0}, tries[3] = {0, 0, 0}, any_retry = 0;
    for (int i = 0; i <= depth; i++) {
        const Object &a = i ? chain[i - 1] : dummy, &b = i < 2 ? dummy : chain[i % 5 ? i - 2 : i - 1];
        double t = now_ms();
        Object o = merge(a, b, i < 4 ? checked : MergeOptions());
        t = now_ms() - t;
        derive(*o.node);
        double t1 = now_ms();
        int verdict = verify(o);
        double t2 = now_ms();
        for (int n = 0; n < 6; n++) norm[n].push_back(squared_norm(own_cells[n].data()));
        double t3 = now_ms();
        Bytes wire = encode(*o.node, *o.body);
        double t4 = now_ms();
        auto back = decode(*o.node, wire);
        double t5 = now_ms();
        bool same = back && !memcmp((Messages *)&*back, (Messages *)&*o.body, sizeof(Messages)) &&
                    !memcmp(back->copy, o.body->copy, sizeof back->copy) && back->z == o.body->z;
        failed += prover->bad || verdict || !same;

        double energy = 0;
        for (int z : o.body->z) energy += (double)z * z;
        rms.push_back(sqrt(energy / CELLS));
        u64 *nonce = o.body->nonce;
        for (int n = 0; n < 3; n++) retried[n] += nonce[n] > 0, tries[n] += nonce[n];
        any_retry += nonce[0] + nonce[1] + nonce[2] > 0;
        if (verbose)
            printf("height %d: prover %d verify %d decoded %d, rms of z %.0f, nonces %llu %llu %llu, "
                   "%zu bytes\n",
                   o.node->height, prover->bad, verdict, same, rms.back(), nonce[0], nonce[1], nonce[2], wire.size());
        if (i >= 10) bytes.push_back(wire.size());
        if (i >= 4 || depth < 4) {
            if (merge_ms.empty() || t < least(merge_ms)) memcpy(best_phases, prover->time, sizeof best_phases);
            merge_ms.push_back(t), decide_ms.push_back(t2 - t1);
            encode_ms.push_back(t4 - t3), decode_ms.push_back(t5 - t4);
        }
        chain.push_back({o.node, back, o.node->rec, o.node->I}); // as a receiver has it
        if (i >= 3 && !verbose) chain[i - 2].body = nullptr;     // both old bodies are thrown away
    }

    printf("%d merges, %d failed; %d retried (by round: %d %d %d merges, %d %d %d retries)\n", depth + 1, failed,
           any_retry, retried[0], retried[1], retried[2], tries[0], tries[1], tries[2]);
    printf("rms of z: median %.0f, largest %.0f\n", median(rms), most(rms));
    const char *name[6] = {"Z_0", "Z_1", "M_a", "M_b", "M_2", "M_3"};
    printf("squared norms, median and largest, in millions:");
    for (int n = 0; n < 6; n++) printf(" %s %.2f %.2f;", name[n], median(norm[n]) / 1e6, most(norm[n]) / 1e6);
    printf(" bounds %.2f and, for Z_1, %.2f\n", S0 / 1e6, S1 / 1e6);
    printf("Z_1 per cell: median %.1f, largest %.1f, bound 60\n", median(norm[Z1]) / CELLS, most(norm[Z1]) / CELLS);
    if (!bytes.empty())
        printf("encoded bodies from the 10th merge on: least %.0f, median %.0f, largest %.0f bytes\n", least(bytes),
               median(bytes), most(bytes));

    Object top = chain.back();
    int verdict = receive(top);
    vector<double> replay_ms;
    for (int i = 0; i < 20000 / (depth + 1) + 3; i++) {
        nodes_derived = 0;
        forget_records(*top.node);
        double t = now_ms();
        derive(*top.node);
        replay_ms.push_back(now_ms() - t);
    }
    printf("replay of %d nodes: verify %d\n", nodes_derived, verdict);
    surprises += failed || verdict;
    fprintf(stderr,
            "%zu merges, least / median in ms: merge %.1f / %.1f, decide %.1f / %.1f, "
            "encode %.1f / %.1f, decode %.1f / %.1f\n",
            merge_ms.size(), least(merge_ms), median(merge_ms), least(decide_ms), median(decide_ms), least(encode_ms),
            median(encode_ms), least(decode_ms), median(decode_ms));
    fprintf(stderr,
            "%zu replays of %d nodes, least / median in ms: %.1f / %.1f, a node %.3f / %.3f\n"
            "fastest merge:",
            replay_ms.size(), nodes_derived, least(replay_ms), median(replay_ms), least(replay_ms) / nodes_derived,
            median(replay_ms) / nodes_derived);
    for (int i = 0; i < PHASES; i++) fprintf(stderr, " %s %.1f;", PHASE_NAME[i], best_phases[i]);
    fputs("\n", stderr);
}

static void print_size(const char *name, const Object &o) {
    Parts p;
    derive(*o.node);
    size_t total = encode(*o.node, *o.body, &p).size();
    printf("%s: %zu bytes; z %.0f, t %.0f, f %.0f, y %.0f, v %.0f, g %.0f, X and nonces %.0f, "
           "copies %.0f\n",
           name, total, p.z, p.t, p.f, p.y, p.v, p.g, p.X, p.copies);
}

static void sizes() {
    Object top = altered(chain.back());
    print_size("top body", top);
    cut(*top.node, 1);
    print_size("with one child cut", top);
    top.body = decode(*top.node, encode(*top.node, *top.body));
    int verdict = receive(top);
    printf("decoded after the cut: verify %d\n", verdict);
    print_size("one empty slot", chain[1]);
    print_size("two empty slots", chain[0]);

    vector<Object> level; // a binary tree on 16 bottom nodes
    for (int i = 0; i < 16; i++) level.push_back(merge(dummy, dummy));
    for (size_t n = 16; n > 1; n /= 2)
        for (size_t i = 0; i < n / 2; i++) level[i] = merge(level[2 * i], level[2 * i + 1]);
    ChainParts p;
    size_t total = encode_nodes(*level[0].node, &p).size();
    verdict |= receive(level[0]);
    printf("binary tree of %zu nodes: verify %d; %zu bytes on chain: statements %zu, shape %zu, "
           "digests or preimages %zu, active slots %zu, empty slots %zu\n",
           p.nodes, verdict, total, p.statements, p.shape, p.kept, p.active, p.cut);
    printf("on chain: node %zu, active slot %zu, cut or empty slot %zu, statements %zu bytes\n", p.kept / p.nodes,
           p.active / (p.nodes - 1), p.cut / (p.nodes + 1), p.statements / p.nodes);
    surprises += verdict != 0;
}

#include "tests.h"

int main(int argc, char **argv) {
    int depth = argc > 1 ? atoi(argv[1]) : 5;
    string mode = argc > 2 ? argv[2] : "";
    setvbuf(stdout, 0, _IONBF, 0);
    setup();
    static Prover instance; // its buffers start at zero
    prover = &instance;
    print_program();
    honest_merges(depth, mode != "many");
    if (mode == "rule") rule_test(kControl);
    if (mode.empty()) sizes(), all_tests();
    return surprises != 0;
}
