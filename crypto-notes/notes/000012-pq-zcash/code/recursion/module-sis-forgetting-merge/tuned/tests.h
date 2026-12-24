// Cheating provers and altered objects. Included by merge.cpp.
#pragma once

// A child with all-zero pages. The false pair (X_8, X_9) = (0, 1) makes ker vanish.
static Object zero_child() {
    Object z{nullptr, make_shared<Body>(), Record(), KV(M)};
    z.I[pos(9)] = K(1);
    if (kHashed) {
        for (int n = 0; n < 3; n++) blake3_128(z.rec.e[n], z.rec.d[n]);
        fill_digest_rows(z.rec);
    }
    return z;
}

// A node whose z is within beta, and whose balanced plane Z_1 is longer than S^(1).
static Object heavy_node() {
    MergeOptions o{HEAVY_DIGITS};
    int low = 0, high = 4000;
    for (;;) {
        o.heavy_cells = (low + high) / 2;
        Object x = merge(chain.back(), chain[chain.size() - 2], o);
        split_planes(x.body->z, own_cells[Z0].data(), own_cells[Z1].data());
        double norm = squared_norm(own_cells[Z1].data());
        if (norm > S1 * 1.01 && norm < S1 * 1.05) return x;
        (norm < S1 * 1.01 ? low : high) = o.heavy_cells;
    }
}

// A node on a and b that breaks the claim with exponent e and no other. Null if the variant
// has no such claim.
static Object break_claim(int e, const Object &a, const Object &b) {
    auto parent = [&](const Object &x, Cheat c = BAD_CHILD) { return cheat(c, x, b); };
    auto flip = [&](int row) { return cheat(FLIPPED_BIT, a, b, row); };
    auto &zero = program.zero_tests;
    if (e == E_T) return parent(cheat(CHANGED_T, a, b, BITS));
    if (e == E_Y) return parent(cheat(SOLVED_Y, a, b, WIRES));
    if (e == E_V) return parent(cheat(CHANGED_V, a, b, BITS));
    if (e < E_SYMBOL) return parent(cheat(SOLVED_Y, a, b, P + e - E_TABLE));
    if (e == E_SYMBOL) return cheat(WRONG_SYMBOL, a, b);
    if (e < E_B2) {
        MergeOptions own, slot{BAD_CHILD};
        own.alias_own = slot.alias_slot[0] = 16 << (e - E_P);
        return merge(merge(a, b, own), b, slot);
    }
    if (e < E_B3) return flip(ROW_Q + 10 * (e - E_B2));
    if (e < E_PAYLOAD) return parent(cheat(OTHER_PREIMAGE, a, b, e - E_B3), HASH_RECORDED);
    if (e == E_PAYLOAD) return cheat(FALSE_STATEMENT, a, b);
    if (e < E_SLACK) return flip(ROW_G + G_BITS * (e - E_G));
    if (e < E_VRANGE) return flip(ROW_S + e - E_SLACK);
    if (e < E_NORM) return flip(row_v((e - E_VRANGE) / 5, (e - E_VRANGE) % 5));
    if (e < E_X) return cheat(LOW_NORM, a, b, e - E_NORM);
    if (e == E_X) return cheat(FALSE_X, a, b);
    if (e == E_BITS) return cheat(kHashed ? HASH_XOR : NON_BIT_WITNESS, a, b);
    if (e == E_GATES) return parent(cheat(FALSE_STATEMENT, a, b), FALSE_GATE);
    if (e < E_CANON && kHashed) return parent(cheat(OTHER_PREIMAGE, a, b, e - E_DIGEST));
    if (e == E_CANON) return flip(ROW_TOP);
    if (e == E_ONE) return cheat(ZERO_CHILD, a, zero_child());
    if (e == E_CANON_E && kHashed) return flip(ROW_EC);
    if (e == E_WIRING + zero[2]) return parent(cheat(FORGED_ENTRY, cheat(FALSE_STATEMENT, a, b), b));
    if (e == E_WIRING + zero[6]) return parent(cheat(FALSE_STATEMENT, a, b));
    if (!kLate && e == E_WIRING + zero[7]) return parent(cheat(WRONG_SUM, a, b));
    if (e >= E_WORD) { // the carry cell that HASH_CARRY flips
        auto &eq = hashing.equations[e - E_WORD];
        int cell = 3 * 32 + 8 - eq.first_carry;
        if (cell >= 0 && cell < eq.carries) return cheat(HASH_CARRY, a, b);
    }
    return {};
}

// Claims 1 to 63, the wiring equations for (V2) to (V4) and one word equation.
static void drop_each_claim() {
    puts("exponent: verdict on the cheat with the claim, and without it");
    for (int e = 1; e < E_WORD + hashing.equations.size(); e++) {
        Object x = break_claim(e, chain.back(), chain[chain.size() - 2]);
        if (!x.node) continue;
        int with = receive(x);
        dropped_claim = e;
        Object a = merge(dummy, dummy), b = merge(a, dummy), c = merge(b, a);
        x = break_claim(e, merge(c, b), c);
        int without = receive(x);
        dropped_claim = 0;
        bool surprise = with != BAD_V4 || without;
        printf("%d: %d %d%s\n", e, with, without, surprise ? "  UNEXPECTED" : "");
        surprises += surprise;
    }
}

// One test per rule. With the rule in place, every line ends in "rejected", except where
// it says otherwise.
static void rule_test(Control rule) {
    const Object &top = chain.back(), &next = chain[chain.size() - 2];
    const bool dropped = rule == kControl;
    const vector<int> forged(2, dropped ? 0 : BAD_V4);
    switch (rule) {
    case SOUND: break;
    case ONE_CLAIM: drop_each_claim(); break;
    case NO_CLAIM_62:
        report("x = (128, ..., 128) from w = 0, at I_one = 0", cheat(ZERO_CHILD, top, zero_child()), forged);
        break;
    case NO_CLAIMS_61_63: {
        for (int alias : {1, 2}) {
            MergeOptions own, slot{BAD_CHILD};
            own.alias_own = slot.alias_slot[0] = alias;
            Object x = merge(top, next, own);
            bool on_chain = alias == 2 && !kHashed; // Verify sees the bytes of e
            report(alias == 1 ? "child with o + 251" : "child with e + 251", x,
                   {on_chain ? BAD_PUBLIC_RANGE : BAD_DIGEST});
            report("  its parent", merge(x, next, slot), on_chain ? vector<int>(2, BAD_PUBLIC_RANGE) : forged);
        }
        Object d = dummy; // digests from p + q
        forgery.alias = 8;
        Running sum = {};
        for (int n = 0; n < 3; n++) {
            own_preimage(*d.body, n, sum, d.rec.e[n]);
            blake3_128(d.rec.e[n], d.rec.d[n]);
        }
        forgery = {};
        fill_digest_rows(d.rec);
        MergeOptions slot{BAD_CHILD};
        slot.alias_slot[1] = 8;
        report("parent of a child with p + q", merge(top, d, slot), forged);
        break;
    }
    case NO_PUBLIC_RANGES: {
        MergeOptions o;
        o.alias_slot[0] = 4;
        Object x;
        do x = merge(top, next, o);
        while (at_most_250(x.node->x, sizeof x.node->x));
        report("statement bytes above 250", x, {dropped ? 0 : BAD_PUBLIC_RANGE});
        break;
    }
    case SYMBOL_OUTSIDE_LINK: {
        Object x = cheat(FALSE_STATEMENT, top, next);
        report("false statement", x, {BAD_V4});
        receive(x);
        MergeOptions o{ADOPT};
        o.adopted = x.node;
        report("  adopted in place of the dummy", merge(top, dummy, o), dropped ? forged : vector<int>{ANY, BAD_V4},
               IN_MEMORY);
        break;
    }
    case SYMBOL_READS_PLANES: {
        Object x = merge(top, next), y = cheat(OTHER_SPLIT, top, next);
        report("z split in another way (must accept)", y, {0});
        bool one = x.node->s[0] == y.node->s[0];
        puts(one ? "  one symbol for the child's body" : "  TWO SYMBOLS for the child's body");
        surprises += one == dropped;
        break;
    }
    case FREE_IDLE_ROWS: {
        Object x = cheat(FALSE_STATEMENT, top, next);
        report("false statement", x, {BAD_V4});
        report("  its parent, with a value on an idle row", cheat(IDLE_ROW, x, next), forged);
        break;
    }
    case NO_PLANE_CAP: {
        Object x = heavy_node();
        report("valid node whose plane Z_1 exceeds S^(1)", x, {dropped ? 0 : BAD_Z_SIZE});
        report("  an honest merge on it", merge(x, next), {ANY, BAD_V4});
        break;
    }
    }
}

static void all_tests() {
    const Object &top = chain.back(), &next = chain[chain.size() - 2];
    // A cheat that the test (V4) finds at its own node, and that claims find at later ones.
    const vector<int> v4(3, BAD_V4);
    auto with = [&](Cheat c, int at) { return cheat(c, top, next, at); };

    puts("cheats against one claim:");
    Object false_node = cheat(FALSE_STATEMENT, top, next);
    report("false statement", false_node, v4);
    report("false statement beside a cut slot", cheat(FALSE_STATEMENT, top, dummy), v4);
    report("non-bit cell in the witness", cheat(NON_BIT_WITNESS, top, next), v4);
    report("wrong symbol", cheat(WRONG_SYMBOL, top, next), v4);
    report("understated norm", with(LOW_NORM, Z1), v4);
    report("X_16 is not u", cheat(FALSE_X, top, next), {BAD_V4, BAD_V4}, IN_MEMORY);
    report("false gate over a false child", cheat(FALSE_GATE, false_node, next), v4);
    if (kHashed) {
        report("bit of a hash lane", cheat(HASH_BIT, top, next), v4);
        report("carry bit of a hash call", cheat(HASH_CARRY, top, next), v4);
        report("output bit of an XOR triple", cheat(HASH_XOR, top, next), v4);
        report("carry cell of value 2", cheat(CARRY_OF_TWO, top, next), v4);
    }
    int rows = 0, caught = 0;
    for (int row = 0; row < ROWS_USED; row += 7, rows++) {
        Object x = with(FLIPPED_BIT, row);
        caught += receive(x) == BAD_V4;
    }
    printf("one bit flipped in each 7th row of B: %d tried, %d rejected by (V4)\n", rows, caught);
    surprises += caught != rows;

    puts("cheats against one test of the decider, and their ancestors:");
    auto only = [](int failure) { return vector<int>{failure, BAD_V4, BAD_V4}; };
    report("X_15 is not X_14^128, in a cut slot", cheat(FALSE_POWER, top, dummy), only(BAD_V1_V2));
    report("forged own value over a false child", cheat(FORGED_ENTRY, false_node, next), only(BAD_V1_V2));
    report("forged psi in the copy", cheat(FORGED_PSI, top, next), only(BAD_V1_V2 | BAD_V4));
    report("false statement, f = Phi", cheat(WRONG_SUM, top, next), only(kLate ? BAD_V4 : BAD_V3));
    report("false statement, y solved for", with(SOLVED_Y, WIRES), only(BAD_FOLD_Y));
    report("false statement, y of T_0 solved for", with(SOLVED_Y, P), only(BAD_TABLE));
    report("false statement, y of T_1 solved for", with(SOLVED_Y, P + 1), only(BAD_TABLE));
    report("false commitment", with(CHANGED_T, 8 + BITS), only(BAD_FOLD_T));
    report("false commitment to the last column", with(CHANGED_T, P - 1), only(BAD_FOLD_T));
    report("false v", with(CHANGED_V, P - 1), only(BAD_FOLD_V));
    report("v of a plane out of range", with(LARGE_V, Z0), only(BAD_RANGE | BAD_FOLD_V));
    report("v of a page out of range", with(LARGE_V, 8 + M3), only(BAD_RANGE | BAD_FOLD_V));
    report("g out of range", cheat(LARGE_G, top, next), only(BAD_RANGE | BAD_V4));
    report("cell of z above 8,000", cheat(LARGE_CELL, top, next), {BAD_Z_SIZE});
    report("page longer than S^(0)", cheat(LONG_COPY, top, dummy, 32 * D, COPY_CAP),
           {BAD_PAGE_NORM, BAD_RANGE, BAD_V4});
    report("copy cell above 128", cheat(LONG_COPY, top, dummy, 1, COPY_CAP + 1), {BAD_BODY_FORM});
    if (kHashed) report("word with 16 top bits set", cheat(KEEP_BAD_WORD, top, next), only(BAD_WORD));
    Object other = with(OTHER_PREIMAGE, 1);
    report("digest of another string", other, only(BAD_DIGEST));
    if (kHashed) report("  its parent hashes that string", cheat(HASH_RECORDED, other, next), v4);
    {
        MergeOptions own, slot{BAD_CHILD};
        own.alias_own = slot.alias_slot[0] = 16;
        Object x = merge(top, next, own);
        report("digests from another p", x, {BAD_DIGEST});
        report("  its parent, with the bits of that p", merge(x, next, slot), v4);
    }
    if (kLate) {
        report("false statement, top coefficient of p", cheat(LATE_TOP, top, next), v4);
        report("false statement, F committed again after r", cheat(LATE_RECOMMIT, top, next),
               {BAD_DIGEST, BAD_V4, BAD_V4});
        report("false statement, F altered after r", cheat(LATE_ALTER, top, next), only(BAD_FOLD_T));
    }

    puts("altered objects:");
    auto change = [&](const char *name, vector<int> expected, auto edit) {
        Object x = altered(top);
        edit(*x.body, *x.node);
        report(name, x, expected, IN_MEMORY);
    };
    change("z + 1", only(BAD_FOLD_T | BAD_FOLD_Y | BAD_FOLD_V), [](Body &b, Node &) { b.z[77]++; });
    change("-2^31 in place of a zero of z", {BAD_Z_SIZE},
           [](Body &b, Node &) { *find(b.z.begin(), b.z.end(), 0) = INT_MIN; });
    if (!kLate) change("f changed", only(BAD_V4 | BAD_V3 | BAD_DIGEST), [](Body &b, Node &) { b.f[0] += K(1); });
    change("nonce changed", only(BAD_DIGEST), [](Body &b, Node &) { b.nonce[2]++; });
    change("y + q", {BAD_BODY_FORM}, [](Body &b, Node &) { b.y[9][1].a[1] += q; });
    change("vanishing divisor, X_8 = r", {BAD_DIVISOR | BAD_DIGEST | BAD_V4 | (kLate ? 0 : BAD_V3)},
           [&](Body &b, Node &) { b.X[1][8] = top.rec.r; });
    change("digest or preimage changed", {ANY}, [](Body &, Node &n) { n.kept[1][3] ^= 1; });
    change("statement changed", {ANY}, [](Body &, Node &n) { n.x[0][3] ^= 1; });
    change("symbol changed", {ANY}, [](Body &, Node &n) { n.s[0] += K(1); });
    change("children swapped", {ANY}, [](Body &, Node &n) { swap(n.child[0], n.child[1]); });
    change("statement changed two levels down", {ANY},
           [](Body &, Node &n) { altered_child(altered_child(n, 0), 1).x[1][0] ^= 1; });
    change("top bit of a child's digest or preimage", {ANY},
           [](Body &, Node &n) { altered_child(n, 0).kept[2][kHashed ? 20 : 127] ^= 128; });
    change("q in s", {BAD_PUBLIC_RANGE}, [](Body &, Node &n) { n.s[0].a[0] = q; });
    {
        Object x = altered(merge(top, dummy));
        x.node->child[1] = chain[1].node;
        report("empty slot claimed as an active child", x, {ANY});
    }

    Object x = altered(top);
    receive(x);
    cut(*x.node, 1);
    report("cut (must accept)", x, {0});
    cut(*x.node->child[0], 0);
    report("deeper cut (must accept)", x, {0});
    report("merge after the cuts (must accept)", merge(x, chain[1]), {0});
    x.node->fp[1] += K(1);
    report("fingerprint of a cut changed", x, {BAD_V1_V2 | BAD_FOLD_T | BAD_FOLD_Y | BAD_FOLD_V});
    x.node->fp[1] -= K(1), x.node->tag[1][0] ^= 1;
    report("tag of a cut changed", x, {ANY});
    x.node->tag[1][0] ^= 1, x.node->fp[1].a[2] = q;
    report("q in the fingerprint of a cut", x, {BAD_PUBLIC_RANGE});

    // One flipped bit in each 4,099th byte of an encoded body.
    Bytes wire = encode(*top.node, *top.body);
    int flips = 0, malformed = 0, accepted = 0;
    for (size_t i = 0; i < wire.size(); i += 4099, flips++) {
        wire[i] ^= 1 << i % 8;
        auto b = decode(*top.node, wire);
        wire[i] ^= 1 << i % 8;
        if (!b)
            malformed++;
        else
            accepted += !decide(top.node->rec, top.node->I, *b);
    }
    printf("flipped bits in the encoding: %d tried, %d malformed, %d accepted\n", flips, malformed, accepted);
    surprises += accepted;

    puts("the tests of the rules:");
    for (int rule = NO_CLAIM_62; rule <= NO_PLANE_CAP; rule++) rule_test(Control(rule));
}
