// Honest runs, cheating provers, altered bytes, and tests of the masks.
#pragma once

// Tools for provers that break one check and keep the others.
static void swap_word(Circuit& c, Word from, Word to) {  // every committed copy
  int n = 0;
  for (size_t e = 0; e + 1 < c.word.size(); e++) if (c.word[e] == from.w[0] && c.word[e + 1] == from.w[1]) c.word[e] = to.w[0], c.word[e + 1] = to.w[1], n++;
  expect(n > 0);
}
static void swap_number(Circuit& c, int len, u64 from, u64 to) {  // the one field of len bits with this value
  int n = 0;
  for (auto& w : c.word) for (int b = 0; b + len <= 128; b++) if ((w >> b & (((u128)1 << len) - 1)) == from) w ^= (u128)(from ^ to) << b, n++;
  expect(n == 1);
}
static void flip(Circuit& c, int bit) { c.word[bit / 128] ^= (u128)1 << bit % 128; }
static void recompute(Circuit& c) {  // the inner states of every call, from its present inputs
  for (auto& k : c.calls) {
    u64 a[25], *s = (u64*)&c.word[k.states];
    c.input_state(k, a);
    for (int r = 0; r <= 18; r++) { if (r == 9 || r == 18) memcpy(s + (r / 18) * 25, a, 200); keccak_round(a, r); }
  }
}
static void sign_with(const Device& d, const link::Link& l, Payment& p, Witness& t) {
  memcpy(p.y, l.y, 160); memcpy(p.c, l.c, 80); memcpy(&t.s, l.s, 32); memcpy(t.g, l.g, 80);
  p.signature = link::sign(d.keys, l, words(Word()), words(p.s.m()));
  expect(!p.signature.empty());
}
// Gives a version the plan a, with the commitments, link and signature that follow from it.
static void set_plan(const Device& d, Word a, Payment& p, Witness& t) {
  p.s.plan = a; p.change = commitment(t.ow[0], a, 0, t.v[0]);
  for (int j = 1; j < p.s.n; j++) p.s.payees[j - 1] = commitment(t.ow[j], a, j, t.v[j]);
  sign_with(d, link::make(words(random_word()), d.keys.ak, words(a)), p, t);
}

static void tests(bool dense) {
  printf("== %s ==\n", name(dense));
  Rules rules(dense);
  Chain chain(rules);
  Wallet alice, bob, thief;
  Word coin = random_word();
  deposit(chain, alice, 2, 100000, coin);
  deposit(chain, thief, 2, 5000);
  printf("two deposits: pool %llu\n", (unsigned long long)chain.pool);
  Request r = alice.request(chain, 2, alice.notes, bob.device.view.pk(1), 30000, 0, 50);

  // A cheat changes the request, version or witness after an honest layout. The prover then runs on what is left.
  auto cheat_on = [&](Chain copy, const char* what, Request q, u64 fee, auto on_version, auto on_words) {
    Witness t;
    Payment p = alice.host.version(copy, q, fee, t);
    p.signature = alice.device.sign(q);
    on_version(p, t);
    Circuit c = rules.relation.build(copy.statement(p), &t);
    on_words(c);
    p.proof = alice.host.prove(copy, p, c);
    printf("%-52s violated %d, %s\n", what, c.violated(), verdict(copy.mine(p), c.violated() ? "body" : "accepted"));
    return c.violated();
  };
  auto cheat = [&](const char* what, Request q, u64 fee, auto on_version, auto on_words) { return cheat_on(chain, what, q, fee, on_version, on_words); };
  auto same = [](Payment&, Witness&) {};
  auto keep_words = [](Circuit&) {};
  expect(!cheat("honest (control)", r, 20, same, keep_words));
  Request q = r; q.out[1].v += 1;
  expect(cheat("an output worth one more", q, 20, same, keep_words));
  q = r; q.in[0].v += 1; q.out[1].v += 1;
  expect(cheat("an input worth one more", q, 20, same, keep_words));
  expect(cheat("a fee above the cap", r, 51, same, keep_words));
  q = r; q.cap = q.out[0].v + 1;
  expect(cheat("a cap above the change", q, 20, same, keep_words));
  q = r; q.last_anchor = chain.roots.size() - 2;
  expect(cheat("an anchor after the last one approved", q, 20, same, keep_words));
  q = r; q.in[1].real = false;
  expect(cheat("a dummy with a value", q, 20, same, keep_words));
  q = r; q.s.vbal = 1;
  expect(cheat("value taken out of the pool unbalanced", q, 20, same, keep_words));
  q = r; q.out[1].v += 1ull << 51; q.out[0].v -= 1ull << 51;
  expect(cheat("values that wrap", q, 20, same, keep_words));
  expect(cheat("another change", r, 20, [&](Payment& p, Witness& t) { t.ow[0] = random_word(); p.change = commitment(t.ow[0], p.s.plan, 0, t.v[0]); }, keep_words));
  expect(cheat("a fresh nullifier", r, 20, [&](Payment& p, Witness&) { p.nullifiers[0] = named(random_word()); }, keep_words));
  expect(cheat("a dummy's nullifier for a real input", r, 20, [&](Payment& p, Witness& t) { p.nullifiers[0] = nullifier_of(t.in[0].seed, Word(), false); }, keep_words));
  expect(cheat("a false sibling", r, 20, [&](Payment&, Witness& t) { t.in[0].children[3][4].w[0] ^= 1; }, keep_words));
  expect(2 == cheat("a path to another root", r, 20, [&](Payment&, Witness& t) { t.in[0].children[LEVELS - 1][4].w[0] ^= 1; }, keep_words));
  expect(cheat("a false place in a node", r, 20, [&](Payment&, Witness& t) { t.in[0].place[0] = 4; }, keep_words));
  expect(cheat("another mask in the link", r, 20, [&](Payment&, Witness& t) { t.g[3] ^= 1; }, keep_words));
  expect(cheat("a bit flipped after round 9 of a call", r, 20, same, [](Circuit& c) { c.word[c.calls[7].states + 3] ^= 4; }));
  expect(cheat("a bit flipped after round 18 of a call", r, 20, same, [](Circuit& c) { c.word[c.calls[30].states + 24] ^= (u128)1 << 127; }));
  // Each of these fails one group of equations only: two for a 32-byte word, one for a sum or a product of bits. The thief's ak fails two such groups.
  const View& view = alice.device.view;
  Word cm0 = note_commitment(view, r.in[0]), cm1 = note_commitment(view, r.in[1]), nk0 = view.nk(r.in[0].address), other = random_word();
  Word kx0 = nullifier_key(nk0, r.in[0].rcm, cm0), thief_ak = thief.device.view.ak;
  expect(4 == cheat("the thief's ak over Alice's addresses", r, 20,
    [&](Payment& p, Witness& t) { sign_with(thief.device, link::make(words(other), words(thief_ak), words(p.s.plan)), p, t); },
    [&](Circuit& c) { swap_word(c, view.ak, thief_ak); recompute(c); }));
  expect(2 == cheat("a nullifier from another nk", r, 20,
    [&](Payment& p, Witness&) { p.nullifiers[0] = nullifier_of(nullifier_key(other, r.in[0].rcm, cm0), cm0, true); },
    [&](Circuit& c) { swap_word(c, nk0, other); swap_word(c, kx0, nullifier_key(other, r.in[0].rcm, cm0)); recompute(c); }));
  expect(2 == cheat("a nullifier from another rcm", r, 20,
    [&](Payment& p, Witness&) { p.nullifiers[0] = nullifier_of(nullifier_key(nk0, other, cm0), cm0, true); },
    [&](Circuit& c) { swap_word(c, r.in[0].rcm, other); swap_word(c, kx0, nullifier_key(nk0, other, cm0)); recompute(c); }));
  expect(2 == cheat("a nullifier from a free key", r, 20, [&](Payment& p, Witness&) { p.nullifiers[0] = nullifier_of(other, cm0, true); },
    [&](Circuit& c) { swap_word(c, kx0, other); recompute(c); }));
  q = r; q.in[0].v += 1; q.out[1].v += 1;
  Word more = note_commitment(view, q.in[0]);
  expect(2 == cheat("a true commitment opened to one more", q, 20,
    [&](Payment& p, Witness& t) { p.nullifiers[0] = nullifier_of(kx0, cm0, true); set_plan(alice.device, plan_digest(t, {cm0, cm1}, Word()), p, t); },
    [&](Circuit& c) { swap_word(c, more, cm0); swap_word(c, nullifier_key(nk0, r.in[0].rcm, more), kx0); recompute(c); }));
  expect(2 == cheat("a real input that names another note", r, 20,
    [&](Payment& p, Witness& t) { p.nullifiers[1] = nullifier_of(nullifier_key(t.in[1].nk, t.in[1].rcm, cm1), other, true); set_plan(alice.device, plan_digest(t, {cm0, other}, Word()), p, t); },
    [&](Circuit& c) { auto& k = c.calls[25].in; c.word[k[2].word] = other.w[0]; c.word[k[3].word] = other.w[1]; recompute(c); }));
  {  // three leaves whose sum is the commitment of a note that nobody made
    Chain odd = chain;
    Note fake{true, 1, random_word(), random_word(), 7000, 0, 0};
    Word a = random_word(), b = random_word(), f = note_commitment(view, fake);
    a.w[0] |= 1; b.w[0] |= 1;
    while (odd.tree.level[0].size() % 5) odd.tree.append(a);
    fake.position = odd.tree.level[0].size();
    for (Word w : {a, b, Word{{a.w[0] ^ b.w[0] ^ f.w[0], a.w[1] ^ b.w[1] ^ f.w[1]}}}) odd.tree.append(w);
    odd.roots.push_back(odd.tree.root());
    expect(1 == cheat_on(odd, "two places in a node at once", alice.request(odd, 2, {fake}, other, 5000, 0, 50), 20, same,
      [](Circuit& c) { flip(c, c.slots[0].bits[0]); flip(c, c.slots[1].bits[0]); }));
  }
  expect(2 == cheat("a payee's commitment to more than is counted", r, 20, [&](Payment& p, Witness& t) {
    p.s.payees[0] = commitment(t.ow[1], p.s.plan, 1, t.v[1] + 1);
    sign_with(alice.device, link::make(words(other), words(view.ak), words(p.s.plan)), p, t); }, keep_words));
  expect(2 == cheat("a change commitment to more than is counted", r, 20, [&](Payment& p, Witness& t) { p.change = commitment(t.ow[0], p.s.plan, 0, t.v[0] + 1); }, keep_words));
  expect(1 == cheat("change that keeps the fee", r, 20, [&](Payment& p, Witness& t) { t.v[0] = t.w; p.change = commitment(t.ow[0], p.s.plan, 0, t.w); }, keep_words));
  q = r; q.out[1].v += 1;
  u64 in_sum = r.in[0].v + r.in[1].v;
  expect(1 == cheat("a false sum of the outputs", q, 20, same, [&](Circuit& c) { swap_number(c, 55, in_sum + 1, in_sum); }));
  q.out[1].v += 1;
  expect(1 == cheat("a false sum of the inputs", q, 20, same, [&](Circuit& c) { swap_number(c, 55, in_sum, in_sum + 2); }));
  for (int n : {2, 4}) {  // the host spends another of Alice's notes under an approved plan
    Request one = alice.request(chain, n, {r.in[0]}, other, 100, 0, 50), two = one;
    two.in[0] = r.in[1]; two.s.vbal = (int64_t)r.in[1].v - (int64_t)r.in[0].v;
    Witness approved = lay_out(view, one);
    auto chained = [&](Word c) { Word list[4] = {c}; return Hash()(list, 128).tag("D", 1); };
    expect(2 == cheat(n == 2 ? "another note under a plan's digest" : "the same with four inputs", two, 20,
      [&](Payment& p, Witness& t) { set_plan(alice.device, one.s.plan, p, t); },
      [&](Circuit& c) { if (n == 4) swap_word(c, chained(cm1), chained(cm0)), recompute(c); }));
  }
  {  // a deposit made twice, from two coins, would repeat its commitments
    Request d = alice.request(chain, 2, {}, other, 500, -1000, 50), again = d;
    d.s.coins = {{random_word(), 1000}}; again.s.coins = {{random_word(), 1000}};
    lay_out(view, d);
    expect(!cheat("a deposit (control)", d, 20, same, keep_words));
    expect(2 == cheat("its plan over another coin", again, 20, [&](Payment& p, Witness& t) { set_plan(alice.device, d.s.plan, p, t); },
      [&](Circuit& c) { swap_word(c, again.s.id(), d.s.id()); recompute(c); }));
    expect(1 == cheat("a plan that leaves the coin out", again, 20,
      [&](Payment& p, Witness& t) { set_plan(alice.device, plan_digest(t, {Word(), Word()}, Word()), p, t); },
      [&](Circuit& c) { swap_word(c, again.s.id(), Word()); flip(c, c.terms[std::find_if(c.terms.begin(), c.terms.end(), [&](auto& t) { return t.type == Circuit::BIT && t.mask == again.s.id().w[0]; }) - c.terms.begin()].index); recompute(c); }));
  }
  expect(10 == cheat("another seed for the mask's commitment", r, 20, [&](Payment&, Witness& t) { t.s = other; }, keep_words));
  expect(1 == cheat("a host's mask that differs in one block", r, 20, [&](Payment& p, Witness& t) {
    link::Link l = link::make(words(other), words(view.ak), words(p.s.plan)), host = l;
    host.g[0] ^= 1; link::commit_mask(host);
    memcpy(l.y, host.y, 160); link::mu_of(l.y, l.mu); link::commit_key(l, words(view.ak));
    sign_with(alice.device, l, p, t); memcpy(t.g, host.g, 80); }, keep_words));
  int flips = 0, true_ones = 0, wrong = 0;
  {
    Witness t;
    Payment p = alice.host.version(chain, r, 20, t);
    Statement x = chain.statement(p);
    Circuit honest = rules.relation.build(x, &t), blank = rules.relation.build(x, nullptr);
    for (size_t e = 0; e < honest.word.size(); e += 13, flips++) {
      Circuit c = honest;
      c.word[e] ^= (u128)1 << (e * 37 % 128);
      bool holds = !c.violated();
      true_ones += holds;
      wrong += rules.of(2).verify(blank, x.bytes(), alice.host.prove(chain, p, c)) != holds;
    }
  }
  printf("one witness bit flipped: %d tries, %d still true, %d wrong verdicts\n", flips, true_ones, wrong);
  expect(!wrong);

  // Theft: the thief knows Alice's view and signs with a key of his own.
  auto steal = [&](bool trust_mu) {
    Chain copy = chain;
    Request s = alice.request(copy, 2, alice.notes, thief.device.view.pk(1), 90000, 0, 50);
    Witness t;
    Payment p = alice.host.version(copy, s, 20, t);
    link::Link mine = link::make(words(random_word()), thief.device.keys.ak, words(p.s.plan)), hers = mine;
    link::Link shift = mine;  // the mask that opens the thief's c to Alice's key, under the present mu
    memcpy(shift.g, mine.c, 80); link::commit_key(shift, words(alice.device.view.ak));
    memcpy(hers.g, shift.c, 80); link::commit_mask(hers);
    copy.trust_mu = trust_mu; memcpy(copy.offered_mu, mine.mu, 64);
    if (!trust_mu) link::mu_of(hers.y, mine.mu), link::commit_key(mine, thief.device.keys.ak);
    memcpy(p.y, hers.y, 160); memcpy(p.c, mine.c, 80); memcpy(&t.s, hers.s, 32); memcpy(t.g, hers.g, 80);
    p.signature = link::sign(thief.device.keys, mine, words(Word()), words(p.s.m()));
    Circuit c = rules.relation.build(copy.statement(p), &t);
    p.proof = alice.host.prove(copy, p, c);
    printf("theft under another key, mu %-24s violated %d, %s\n", trust_mu ? "from the prover:" : "from the oracle:", c.violated(), verdict(copy.mine(p), trust_mu ? "accepted" : "body"));
  };
  steal(false); steal(true);

  Payment p = pay(chain, alice, r, 20), higher = pay(chain, alice, r, 40);
  printf("a higher fee keeps the signature: %d\n", expect(p.signature == higher.signature));
  int refused = 0, tried = 0;
  for (Bytes* b : {&p.proof, &p.signature})
    for (size_t i = 0; i < b->size(); i += 7, tried++) { (*b)[i] ^= 1 << i % 8; refused += !chain.bodies_verify(p); (*b)[i] ^= 1 << i % 8; }
  for (u8* f : {(u8*)p.y, (u8*)p.c}) for (int i = 0; i < 80; i += 3, tried++) { f[i] ^= 1; refused += !chain.bodies_verify(p); f[i] ^= 1; }
  printf("altered bodies: %d of %d refused\n", refused, tried);
  expect(refused == tried);
  Payment x = p; x.proof.pop_back(); printf("%-52s %s\n", "a proof one byte short", verdict(chain.mine(x), "body"));
  x = p; x.proof.push_back(0); printf("%-52s %s\n", "a proof one byte long", verdict(chain.mine(x), "body"));
  x = p; x.fee = 21; printf("%-52s %s\n", "a stranger changes the fee", verdict(chain.mine(x), "body"));
  x = p; x.s.memo = {1}; printf("%-52s %s\n", "a stranger changes the memo", verdict(chain.mine(x), "body"));
  x = p; x.s.expiry--; printf("%-52s %s\n", "a stranger changes the expiry", verdict(chain.mine(x), "body"));
  x = p; x.anchor--; printf("%-52s %s\n", "a stranger changes the anchor", verdict(chain.mine(x), "body"));
  x = p; x.fee = 0; printf("%-52s %s\n", "no fee", verdict(chain.mine(x), "format"));
  x = p; x.change.w[0] ^= 1; printf("%-52s %s\n", "an even commitment", verdict(chain.mine(x), "format"));
  x = p; x.nullifiers[0].w[0] ^= 1; printf("%-52s %s\n", "a nullifier with bit 0 flipped", verdict(chain.mine(x), "format"));
  x = p; x.nullifiers[1] = x.nullifiers[0]; printf("%-52s %s\n", "one nullifier twice", verdict(chain.mine(x), "nullifier"));
  x = p; x.s.payees[0].w[0] ^= 1; printf("%-52s %s\n", "an even commitment for a payee", verdict(chain.mine(x), "format"));
  x = p; x.fee += 1ull << 51; printf("%-52s %s\n", "a fee of 2^51 more", verdict(chain.mine(x), "format"));
  for (int64_t v : {(int64_t)1 << 56, -((int64_t)1 << 56), INT64_MIN}) { x = p; x.s.vbal = v; printf("%-52s %s\n", "vbal that is 0 in its low 56 bits", verdict(chain.mine(x), "format")); }
  x = p; x.s.coins = {{random_word(), 1ull << 51}}; printf("%-52s %s\n", "a coin of 2^51", verdict(chain.mine(x), "format"));
  x = p; x.s.n = 3; x.nullifiers.resize(3, named(other)); x.s.payees.resize(2, p.change); printf("%-52s %s\n", "three inputs", verdict(chain.mine(x), "format"));
  x = p; x.nullifiers.push_back(named(other)); printf("%-52s %s\n", "a third nullifier", verdict(chain.mine(x), "format"));
  x = p; x.s.payees.push_back(p.change); printf("%-52s %s\n", "a third output", verdict(chain.mine(x), "format"));
  x = p; x.anchor++; printf("%-52s %s\n", "an anchor above the tip", verdict(chain.mine(x), "anchor"));
  for (int rule = 0; rule < 5; rule++) {  // signed and proved
    Chain copy = chain;
    Request s = r;
    if (rule == 0) s.s.branch = 2;
    if (rule == 1) s.s.expiry = chain.roots.size() - 2;
    if (rule == 4) s = alice.request(chain, 2, alice.notes, other, 30000, -5, 50), s.s.coins = {{other, 4}};
    x = pay(copy, alice, s, 20);
    if (rule == 2) copy.roots.resize(x.anchor + LIFE + 1, copy.roots.back());
    if (rule == 3) copy.pool = 19;
    expect(copy.bodies_verify(x));
    printf("%-52s %s\n", (const char*[]){"another branch", "after the expiry", "an anchor past its life", "a fee above the pool", "a deposit above its coin"}[rule],
           verdict(copy.mine(x), rule < 3 ? "anchor" : rule == 3 ? "pool" : "transparent"));
  }
  q = alice.request(chain, 2, alice.notes, other, 30000, -8, 50); q.s.coins = {{other, 4}, {other, 4}};
  printf("%-52s %s\n", "one coin twice", verdict(chain.mine(pay(chain, alice, q, 20)), "transparent"));
  printf("%-52s %s\n", "the payment", verdict(chain.mine(p), "accepted"));
  credit(bob, chain, r, p, 1, 1);
  printf("%-52s %s\n", "the payment again", verdict(chain.mine(p), "nullifier"));
  printf("%-52s %s\n", "its version with a higher fee", verdict(chain.mine(higher), "nullifier"));
  printf("%-52s %s\n", "a new plan on the spent notes", verdict(chain.mine(pay(chain, alice, alice.request(chain, 2, alice.notes, bob.device.view.pk(1), 5, 0, 50), 20)), "nullifier"));
  printf("%-52s %s\n", "a deposit of a coin already taken", verdict(chain.mine(deposit(chain, alice, 2, 100000, coin)), "transparent"));
  Request none = alice.request(chain, 2, {}, bob.device.view.pk(1), 0, 0, 0);
  printf("%-52s %s\n", "the device on a plan with no real input", expect(alice.device.approve(none).empty()) ? "refuses" : "signs");
  int declined = 0;
  for (int fault = 0; fault < 8; fault++) {
    q = r;
    if (fault == 0) q.out[1].v++;
    if (fault == 1) q.cap = q.out[0].v + 1;
    if (fault == 2) q.out[0].pk = other;
    if (fault == 3) q.out[1].v += 1ull << 51, q.out[0].v -= 1ull << 51;
    if (fault == 4) q.in[0].v += 1ull << 56, q.in[1].v -= 1ull << 56;
    if (fault == 5) q.s.vbal = INT64_MIN;
    if (fault == 6) q.s.n = 4;
    if (fault == 7) q.out.push_back({other, other, 0});
    declined += alice.device.approve(q).empty();
  }
  printf("the device on malformed plans: %d of 8 refused\n", declined);
  expect(declined == 8);
  printf("%-52s %s\n", "Bob withdraws, with one dummy", verdict(chain.mine(pay(chain, bob, bob.request(chain, 2, bob.notes, random_word(), 0, 29000, 50), 20)), "accepted"));
  for (int n : {4, 8, 16}) {
    Wallet w;
    for (int i = 0; i < n / 2; i++) deposit(chain, w, 2, 1000);
    w.notes.pop_back();
    printf("%d inputs, one of them a dummy: %s\n", n, verdict(chain.mine(pay(chain, w, w.request(chain, n, w.notes, random_word(), 700, 0, 50), 20)), "accepted"));
    size_t before = w.notes.size();
    deposit(chain, w, n, 1000);
    printf("a deposit of class %d: %s\n", n, expect(w.notes.size() > before) ? "accepted" : "refused");
  }
  printf("pool %llu\n", (unsigned long long)chain.pool);
}

// At fixed good challenges, the view must be uniform on what the verifier's checks leave free.
static void hiding_tests() {
  for (bool dense : {true, false}) {
    Rules rules(dense);
    Chain chain(rules);
    Wallet a;
    deposit(chain, a, 2, 1000);
    Witness t;
    Payment p = a.host.version(chain, a.request(chain, 2, a.notes, random_word(), 5, 0, 50), 20, t);
    Circuit c = rules.relation.build(chain.statement(p), &t);
    Front front(c, dense);
    const Opening& o = rules.of(2).opening;
    Tape tape{tag_key("hiding test")};
    L fold_sum;
    vector<L> array = front.make_array(tape, o.capacity(), fold_sum), B;
    auto messages = [&] {
      Bytes out;
      Transcript tr{tag_key("fixed"), &out};
      tr.fixed = true;
      FrontRun run(front, o.capacity());
      run.array = array.data(); run.t = &tr;
      run.run();
      B = run.B;
      return vector<L>((L*)out.data(), (L*)(out.data() + out.size()));
    };
    // The front: each message has an entry of its own that moves it and no padded message before it.
    vector<L> base = messages();
    vector<int> closing;
    int at = 0;
    for (size_t i = 0; i < front.schedule.size(); at += front.schedule[i++].messages)
      if (front.schedule[i].messages == 2 && (front.schedule[i].challenges == 4 || front.schedule[i].challenges == 3)) closing.push_back(at);
    std::set<int> covered;
    for (int e = front.witness; e < front.entries; e++) {
      int j = e - front.witness;
      if (j < Front::UPSILON && j % 3 == 2) continue;
      L old = array[e], *triple = &array[front.witness + j / 3 * 3], product = triple[2];
      array[e] += L((u128)0x1234567);
      if (j < Front::UPSILON) triple[2] = triple[0] * triple[1];
      vector<L> now = messages();
      array[e] = old;
      if (j < Front::UPSILON) triple[2] = product;
      if (j < Front::UPSILON) {  // a random factor moves exactly its own closing value among the closing values
        int own = closing[LAYERS - 1 - j / 3] + j % 3, moved = 0;
        for (int k : closing) moved += !(now[k] == base[k]) + !(now[k + 1] == base[k + 1]);
        if (moved == 1 && !(now[own] == base[own])) covered.insert(own);
      } else {
        size_t first = 0;
        while (first < now.size() && now[first] == base[first]) first++;
        if (first < now.size() && now[first] + base[first] == L((u128)0x1234567)) covered.insert(first);
      }
    }
    printf("%s front: %zu of %zu messages have a mask of their own\n", name(dense), covered.size(), base.size());
    expect(covered.size() == base.size());
    // The opening: the rank over F of the map from tails and mask rows to the view.
    vector<L> zero(o.capacity());
    int random = o.data_rows * (o.s.q + 1) + 5 * o.k;
    vector<Poly> rows;
    for (int i = 0; i < random; i++) {
      vector<u16> r(random);
      r[i] = 1;
      Tape unit{{}, 0, (const u8*)r.data()};
      OpeningProver prover(o, zero.data(), L(), unit, false);
      Bytes body;
      Transcript tr{tag_key("fixed"), &body};
      tr.fixed = true;
      prover.pin(tr);
      Bytes cols = prover.open(tr, B.data());
      Poly view((u16*)&cols[2 * o.s.q], (u16*)&cols[2 * o.s.q * (o.rows + 1)]);
      size_t pos = 2;
      auto take = [&](int count, bool in_L, int nonce) {
        for (int k = 0; k < count; k++, pos += in_L ? 16 : 2) {
          L x; memcpy((void*)&x, &body[pos], in_L ? 16 : 2);
          if (in_L) x = fields().unpack(x);
          view.insert(view.end(), (u16*)&x, (u16*)&x + (in_L ? 8 : 1));
        }
        pos += nonce;
      };
      take(o.s.samples, true, 0); take(o.hlen - (o.s.hash_first ? 0 : 8), false, 2); take(o.s.k2 - 1, true, 3); take(2 * (o.d - (o.s.hash_first ? 0 : o.s.q)), false, 4);
      for (int k = 0; k < o.data_rows; k++) view.push_back(i == o.s.q * o.data_rows + k);  // the top coefficients of the tails
      rows.push_back(view);
    }
    int sent = rows[0].size() - o.data_rows, checks = o.s.hash_first ? 8 + 2 * o.s.q : 0, rank = row_reduce(rows, rows[0].size());
    printf("%s opening: %d symbols sent, %d fixed by the checks, %d top coefficients of tails; rank %d of %d\n", name(dense), sent, checks, o.data_rows,
           rank, sent - checks + o.data_rows);
    expect(rank == sent - checks + o.data_rows);
  }
}

// What junk costs its maker and the validator.
static void junk_times(Chain& chain) {
  Wallet a;
  deposit(chain, a, 2, 1000);
  Witness t;
  Payment p = a.host.version(chain, a.request(chain, 2, a.notes, random_word(), 5, 0, 50), 20, t);
  Statement x = chain.statement(p);
  const System& s = chain.rules.of(2);
  Circuit blank = chain.rules.relation.build(x, nullptr);
  Bytes proof = a.host.prove(chain, p, chain.rules.relation.build(x, &t));
  double t0 = now();
  for (int i = 0; i < 200; i++) chain.rules.relation.build(x, nullptr);
  printf("%s: building the circuit for a statement takes %.2f ms\n", name(chain.rules.dense), (now() - t0) / 200);
  t0 = now();
  for (int i = 0; i < 200; i++) { proof[proof.size() - 2000]++; expect(!s.verify(blank, x.bytes(), proof)); }  // a byte of the front's messages
  printf("%s: with the circuit built, refusing a proof with an altered message takes %.2f ms\n", name(chain.rules.dense), (now() - t0) / 200);
  t0 = now();
  for (int i = 0; i < 200; i++) {
    Bytes out; Transcript g{tag_key("junk", i), &out}; u8 c[32];
    for (int bits : {s.opening.s.grind_fold, s.opening.s.grind_projection, s.opening.s.grind_points}) g.draw_ground(4, bits, c, 32, [] { return true; });
  }
  printf("%s: the three grindings take %.1f ms\n", name(chain.rules.dense), (now() - t0) / 200);
}
