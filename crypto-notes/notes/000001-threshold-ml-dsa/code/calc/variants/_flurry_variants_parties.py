"""Processes for flurry_variants_inputs.py. Each step takes a message and makes its tests."""
from _flurry_variants_parts import *


class Process(Party):
    """One process of party i. Its caller gives the form. The disk holds pair keys under lid. A host with counts keeps them in a store that no return reaches."""

    def __init__(s, net, i, disk, f, corrupt=False, counted=False, source=None):
        super().__init__(net, i, corrupt)
        lst, net.epoch = listed(net, f), getattr(net, "epoch", 0) + 1
        s.i, s.f, s.counted, s.source, s.dead, s.ball, s.lie = i, read_form(f), counted and not corrupt, source, False, lambda c: c, {}
        s.batches, s.offers, s.states, s.tokens, s.bound, s.claims, s.answered, s.approved, s.history, s.used, s.left = {}, {}, {}, {}, {}, {}, {}, [], {}, set(), []
        good = lst.lid in disk and s.f.kappa >= 1 and f != b(0, 1, 0) and f[:1] < b(64) and s.f.rows < len(BUDGET) and (not s.f.names or s.f.counted and s.f.kappa == 2)
        good = good and not (s.f.names and not s.f.mu and s.keeps("first option beside names"))
        good = good and not (s.f.counted and s.f.cancel and s.keeps("no cancelling on a counted budget"))
        s.p = R.Obj(sk=SK[i - 1], lst=lst, i=i, epoch=net.epoch, count=0, K=dict(disk[lst.lid])) if good else None

    def copy(s): return copy.deepcopy(s, {id(s.net): s.net, id(s.p.lst): s.p.lst, id(s.p.sk): s.p.sk})
    def fresh(s, size=64): return s.source[:size] if s.source else super().fresh(size)
    def keeps(s, rule): return on(s.net, rule)  # a corrupt process forms values as the code does, skips the tests of need(), approvals, counts and the reserve, makes all other tests, and lies where a play says so
    def need(s, **tests): return None if s.corrupt else super().need(**tests)
    def approve(s, *what): s.approved.append(what)
    def spend(s, *what): return s.corrupt or what in s.approved and not s.approved.remove(what)
    def alive(s): base(s.p and not s.dead, "no list, or the process has ended")
    def state(s, by, life, done=True, rule=None):
        s.alive()
        k = s.states.get(life)
        base(k and (k.done or not done), "no such state")
        if rule: s.need(**{rule: k.by == by})
        else: base(k.by == by, "another requester")
        return k
    def count(s, k, first=False, rule=None):
        if rule and not s.keeps(rule) or not s.counted: return
        store = s.net.__dict__.setdefault("counts", {})
        if k.life in store and s.keeps("a count is made once") if first else store.get(k.life) != k.n:
            s.dead = True
            raise Refused(rule or ("a count is made once" if first else "base: the count differs"))
        k.n = store[k.life] = 0 if first else k.n + 1
    def find(s, store, k, cm, take=True, rule=None):  # a failed lookup takes nothing
        n = store.get(cm)
        base(n, "no such token or claim")
        if rule: s.need(**{rule: n.by == (k.kid, k.life)})
        else: base(n.by == (k.kid, k.life), "another key or life")
        return store.pop(cm) if take else n
    def key(s, dealer, to, cm, n=0):
        K = s.p.K[dealer + to - s.i]
        return subkey(s.net, K, s.p.lst.lid, dealer, to, cm, n) if s.f.spot else K
    def bits(s, k, dealer, to): return bits(s.key(dealer, to, cm := F.cut(k.F, 64)[k.D.index(dealer)]), s.p.lst.lid, dealer, to, cm)
    def share(s, D, cms, kid, e, nums):
        got = [cell(s.f, s.key(j, s.i, cm, n), s.p.lst.lid, j, s.i, cm) for j, cm, n in zip(D, F.cut(cms, 64), nums or bytes(len(D)))]
        return (ref(F.below_q, e) + sum(R.X(a, u) for a, u in zip(F.turn(kid, D), got))) % Q
    def proof(s, st, true, wit):
        key = s.p.K[s.i] * s.keeps("own key in the tape")
        tape = G("tape", s.fresh() + key + repr(st).encode() * s.keeps("statement in the tape")).read(32)
        return prove(s.net, tape, s.source and not key, st, true, wit)

    # ---- offers ----
    @step("by", "lid", "name")
    def batch(s, by, lid, name):
        s.alive()
        p, out = s.p, []
        base(lid == p.lst.lid, "another list")
        s.need(a_copy_starts_no_batch=(by, name) not in s.used)
        s.used.add((by, name))
        if not s.f.spot:
            x, [(_, op, cm)] = F.Offer(p, s.fresh())
            s.offers[cm] = o = R.Obj(op=op, cm=cm, life=cm, by=by)
            return s.count(o, True) or x
        for n in range(1, s.f.kappa + 1):
            named = p.K[s.i] * s.keeps("own key in the seed") + p.lst.lid + b(s.i) + u64(p.epoch) * s.keeps("epoch in the seed") + u64(p.count) * s.keeps("number in the seed")
            seed, p.count = G("offer-seed", s.fresh() + named).read(64), p.count + (n == s.f.kappa or s.keeps("the number rises with each seed"))
            o = piece(p.lst, s.i, seed)
            o.seed, o.life, o.by, o.keys = seed, o.cm, by, {j: s.key(s.i, j, o.cm, n) for j in ALL}
            s.lie.get("keys", lambda o, n: None)(o, n)
            o.x = dealt(s.f, p.lst, s.i, o, o.keys)
            s.lie.get("offer", lambda o, n: None)(o, n)
            s.count(o, True)
            out.append(o)
        hs = [offer_hash(s.net, p.lst.lid, s.i, o.x) for o in out]
        s.batches.setdefault((by, name), []).append((hs, out))  # a second batch under a name ends no other
        return s.lie.get("hashes", lambda h: h)(hs)

    @step("by", "name", "hs", "keep", "show?")
    def show(s, by, name, hs, keep, show=None):
        s.alive()
        base(held := s.batches.get((by, name)), "no such batch")
        got = next((x for h, x in held if h == hs), None) if s.keeps("the hashes in Show") else None  # else the newest batch under the name
        s.need(the_hashes_in_Show=got is not None)
        got = got or held[-1][1]
        if s.keeps("Show takes the batch") and not s.corrupt: s.batches[by, name] = [x for x in held if x[1] is not got]
        base(0 <= keep < 256, "form")
        s.need(number_in_range=1 <= keep <= len(got))
        if show is None or s.keeps("shown offers are formed"): show = [n for n in range(1, len(got) + 1) if n != keep]
        kept = got[(keep - 1) % len(got)]  # with no test of the range, the number 0 keeps the last offer
        base(kept.op and all(got[n - 1].seed for n in show), "erased")
        for o in got:
            if o is kept or s.keeps("count of each offer"): s.count(o, rule="count at Show")
        s.offers[kept.cm] = kept
        if "show" in s.lie: return s.lie["show"](got, keep)
        out = dict(kept=kept.x, shown={n: (got[n - 1].seed, [got[n - 1].keys[j] for j in ALL]) for n in show})
        if not s.keeps("shown offers are erased"):  # they stay in memory, apart from the kept offers
            s.left += [got[n - 1] for n in show]
            return out
        for o in got: o.seed = None
        for o in [got[n - 1] for n in show]: o.op = o.a1 = o.a2 = o.keys = o.x = None  # each shown offer, also a kept one
        return out

    @step("lid", "dealer", "cms", "nums?")
    def attest(s, lid, dealer, cms, nums=None):
        s.alive()
        base(s.f.spot and dealer in ALL and all(len(x) == 64 for x in cms), "form")
        s.need(count_of_digests=len(cms) == s.f.kappa - 1, lid_at_Attest=lid == s.p.lst.lid)
        keys = [s.key(dealer, s.i, cm, n) for cm, n in zip(cms, nums or bytes(len(cms)))]
        if "attest" in s.lie: return bytes(32)
        return attested(s.p.lst.lid, dealer, s.i, cms, keys) if s.keeps("Attest sends a hash") else b"".join(keys)

    @step("lid", "dealer", "cm")
    def match(s, lid, dealer, cm):
        s.alive()
        base(s.f.names and dealer in ALL and len(cm) == 64 and lid == s.p.lst.lid, "form")
        return matched(lid, dealer, s.i, cm, commitment(bits(s.key(dealer, s.i, cm), lid, dealer, s.i, cm)))

    # ---- keys ----
    @step("by", "cm", "request", "told?")
    def open(s, by, cm, request, told=None):
        s.alive()
        o = s.offers.get(cm)
        if not o and s.f.spot and not s.keeps("Open takes a kept offer"): o = next((o for o in s.left + [o for x in s.batches.values() for _, y in x for o in y] if o.cm == cm), None)
        base(o and o.op and o.by == by, "no such offer")
        s.offers.pop(cm, None)
        reply, (k,) = ref(F.Open, s.p, [(s.p, o.op, cm)], request)
        base(not (s.f.counted and k.terms[17:18] == b(1)), "gated terms on a counted budget")
        k.by, k.done, k.n, k.B, proof = by, False, getattr(o, "n", 0), BUDGET[s.f.rows], None
        if s.f.names:
            st = (k.kid, k.D, s.i, o.x if told is None or s.keeps("statement at Open") else told, s.lie.get("op", o.op))
            wit = (o.a1, o.a2, {j: bits(o.keys[j], s.p.lst.lid, s.i, j, cm) for j in ALL})
            s.lie.get("bits", lambda x: None)(wit[2])
            proof = s.proof(st, deals(s.net, s.p.lst, st, wit), wit)
        s.count(k)
        s.states[cm] = k
        return reply, proof

    @step("by", "life", "request", "nums?")
    def finish(s, by, life, request, nums=None):
        k, lst = s.state(by, life, False), s.p.lst
        base(not k.done and (not nums or len(nums) == len(k.D)), "finished before")
        del s.states[life]
        ops, tags, e = ref(F.read, request, 48 * len(k.D), 32 * len(k.D) - 32, 3680)
        k.pk = ref(F.public_key, lst, k.D, k.kid, k.F, ops, k.total)
        base(tags == b"".join(F.agree(s.p.K[j], k.kid, j, s.i, k.total) for j in k.D if j != s.i), "a tag is false")
        k.share, k.e, k.inv, k.done, nu = s.share(k.D, k.F, k.kid, e, nums), e, None, True, F.nu(k.D, lst)
        k.ledger = np.full(1, F.start(COUNT[s.f.rows], nu)) if s.f.counted else np.full(128, F.start(k.B - P * (s.f.cancel and s.keeps("ledgers share B - P")), nu))
        s.count(k)
        s.states[life], stmt = k, F.statement(lst, k.D, k.kid, k.pk, k.terms)
        return R.MLDSA_Sign(s.p.sk, stmt, F.VOUCH, s.fresh(32)) + F.keep_tag(s.p, stmt, k.F, k.share)

    @step("by", "request", "nums?")
    def enter(s, by, request, nums=None):
        s.alive()
        p, n = s.p, s.p.count
        p.count += 1
        D, kid, pk, terms, cms, e, keep, salt = ref(F.read, request, "set", 64, 1952, "terms", (64,), 3680, 32, 32)
        base(F.inside(D, p.lst.all, p.lst) and s.i in D and not (s.f.counted and terms[17:18] == b(1)), "line 1 of Enter")
        share = s.share(D, cms, kid, e, nums)
        base(keep == F.keep_tag(p, F.statement(p.lst, D, kid, pk, terms), cms, share), "the share is false")
        inv = G("invite", s.fresh() + p.K[s.i] + kid + b(s.i) + u64(p.epoch, n) + salt).read(64)
        k = F.state(p, D, kid, terms, inv, pk=pk, share=share, inv=inv, F=cms, e=e, by=by, done=True, ledger=np.zeros(1 if s.f.counted else 128, np.int64))
        s.count(k, True)
        s.states[inv] = k
        return inv

    @step("by", "life", "i", "inv", "amt")
    def give(s, by, life, i, inv, amt):
        k = s.state(by, life)
        base(s.spend("give", life, i, amt, inv), "not approved")
        tag = ref(F.Give, s.p, k, b(i) + inv + u64(amt))
        return s.count(k) or tag

    @step("by", "life", "inv", "entries")
    def take(s, by, life, inv, entries):
        k = s.state(by, life)
        ref(F.Take, s.p, k, inv + b"".join(b(j) + u64(x) + t for j, x, t in entries))
        kept = [j for j, x, t in entries if t == F.gift(s.p.K[j], k.kid, j, s.i, inv, x) or s.f.givers and not s.keeps("the reply lists true tags")]
        return s.lie.get("take", kept) if s.f.givers else []

    # ---- signing ----
    @step("by", "life", "ask")
    def commit(s, by, life, ask):
        k = s.state(by, life, False)
        if not s.f.names:
            reply, (n,) = ref(F.Commit, s.p, k, s.fresh(), ask)
            n.by = n.by[1:]
        else:
            inputs, k.made = s.fresh() + s.p.K[s.i] + k.kid + k.life + u64(k.made), k.made + 1
            seed = G("token-seed", inputs).read(64)
            op, y1, y2, cm, body = s.lie.get("nonce", lambda *x: x)(*nonce(k.row, k.kid, s.i, seed))
            reply, n = cm + body, R.Obj(by=(k.kid, k.life), y1=y1, y2=y2, op=op, cm=cm, lab=b"", S=b"", seed=seed, inputs=inputs, made=cm + body)
        s.tokens[n.cm] = s.history[n.cm] = n
        return reply

    @step("by", "life", "cm")
    def audit(s, by, life, cm):
        k = s.state(by, life, False)
        base(s.f.names, "form")
        store = s.tokens if cm in s.tokens or s.keeps("Audit refuses a bound token") else s.bound if cm in s.bound else s.answered
        n = s.find(store, k, cm, s.keeps("Audit takes the token"), "key_and_life_at_Audit")
        base(n.seed, "no seed")
        s.count(k, rule="count at Audit")
        return n.seed if s.keeps("Audit shows only the seed") else n.inputs

    @step("by", "life", "cm", "request", "M", "mu?")
    def reveal(s, by, life, cm, request, M, mu=None):
        n = s.find(s.tokens, k := s.state(by, life), cm)
        base((mu is not None) == s.f.mu, "form")
        S, cms, salt, total = n.sent = ref(F.read, request, "set", (64,), 32, 192 * k.row.bw)
        base(F.inside(S, k.D, s.p.lst) and s.i in S and F.cut(cms, 64)[S.index(s.i)] == cm and n.S in (b"", S) and s.spend("sign", life, M), "line 1 of Reveal")
        n.mu, nu = R.mu_of(R.H(k.pk, 64), b"", M), F.nu(S, s.p.lst)
        if s.f.mu:
            if mu != n.mu and not s.keeps("mu before the reserve"): k.ledger = k.ledger - F.reserve(nu)
            s.need(copy_of_mu=mu == n.mu)
            if not s.keeps("mu is formed"): n.mu = mu
        n.res = -(-ONE // nu ** 2) if s.f.counted else F.reserve(nu)
        if s.f.counted: s.need(the_number_covers_the_charge=k.ledger[0] >= n.res)
        else: base(s.corrupt or (k.ledger >= n.res).all(), "the ledger is under the reserve")
        n.late = s.f.counted and not s.keeps("charge at Reveal")
        k.ledger, n.S, n.rq = k.ledger - n.res * (not n.late), S, k.kid + n.mu + n.lab + request
        if s.f.names:
            s.answered = {x: t for x, t in s.answered.items() if t.by != n.by}
            if s.keeps("Reveal erases the seed"): n.seed = n.inputs = None
        s.count(k)
        s.bound[cm], n.cd = n, G("content", n.rq).read(64)
        if not n.lab: return n.op
        return F.xor(b"".join(n.op if j == s.i else bytes(48) for j in S), *[G("gate", s.p.K[j] + n.cd + F.both(s.i, j)).read(48 * len(S)) for j in S if j != s.i])

    def pair(s, k, j): return s.bits(k, *(sorted((s.i, j)) if s.keeps("bits of the lower place") else (s.i, j)))
    def masks(s, k, n, l):
        if not s.f.names: return sum(F.mask_sign(s.i, j) * F.polys(G("mask", s.p.K[j] + k.kid + n.bd + F.both(s.i, j)), R.L) for j in n.S if j != s.i)
        return sum(F.mask_sign(s.i, j) * (times(wide(s.net, k.kid, n.bd, l), s.pair(k, j)[7:]) + noise(s.net, s.p.K[j], n.bd, l, s.i, j)) for j in n.S if j != s.i)
    def bare(s, k, n): return (R.X(n.g, n.y1) + R.mul(n.c, scaled(lag(n.S, s.i), k.share))) % Q
    def challenge(s, k, n, ops):
        g, (_, _, ctilde, c) = F.challenge_of(k.kid, n.mu, n.lab, *n.sent, ops, k.row)
        n.g, n.c = g[n.S.index(s.i)], s.ball(c)
        n.bd = bound(s.net, s.f, k.row.bw, n.rq, ctilde, n.c)

    @step("by", "life", "cm", "ops")
    def answer(s, by, life, cm, ops):
        n = s.find(s.bound, k := s.state(by, life), cm)
        base(not n.lab or ops[48 * n.S.index(s.i):][:48] == n.op, "the own opening")
        try: s.challenge(k, n, ops)
        except R.Abort:
            if s.f.counted and not s.keeps("no refund at an abort"): k.ledger = k.ledger + n.res
            raise Refused("base: an opening is false")
        if s.f.counted: k.ledger = k.ledger - n.res * n.late
        else:
            k.ledger, e = k.ledger + n.res, R.Charge(n.c)
            base(e.max() <= P << 32, "the peak test")
            k.ledger = k.ledger - F.charge(e, F.nu(n.S, s.p.lst))
        if s.f.cancel: s.count(k, rule="count at Answer")
        if s.f.names: s.answered[cm] = n
        return s.lie.get("z", lambda z: z)(R.pack((s.bare(k, n) + s.masks(k, n, 0)) % Q, 23))

    @step("by", "life", "cm", "l", "scale?", "request?", "ops?")
    def copies(s, by, life, cm, l, scale=None, request=None, ops=None):
        n = s.find(s.answered, k := s.state(by, life), cm, False, "key_and_life_at_Copy")
        base(0 <= l < 256, "form")
        s.need(number_of_the_copy=1 <= l <= 3)
        if scale is None or s.keeps("scale is formed"): scale = 5 ** l % Q
        if request and not s.keeps("Copy reads the token"):
            n = copy.copy(n)
            n.sent, n.rq = ref(F.read, request, "set", (64,), 32, 192 * k.row.bw), k.kid + n.mu + request
            ref(s.challenge, k, n, ops)
        return s.lie.get("copy", lambda z: z)(R.pack((scale * s.bare(k, n) + s.masks(k, n, l)) % Q, 23))

    @step("by", "life", "cm", "told?")
    def prove(s, by, life, cm, told=None):
        n = s.find(s.answered, k := s.state(by, life), cm, s.keeps("Prove takes the token"), "key_and_life_at_Prove")
        xin, xm = {j: s.bits(k, j, s.i) for j in k.D}, {j: s.pair(k, j) for j in n.S if j != s.i}
        zs = [R.pack((SCALE[l] * s.bare(k, n) + s.masks(k, n, l)) % Q, 23) for l in range(4)]
        into = {j: commitment(x) for j, x in xin.items()} if told is None or s.keeps("statement at Prove") else told
        st = (k.kid, k.D, k.F, k.e, s.i, n.S, n.bd, n.c.astype(np.int8).tobytes(), n.g, n.made, n.op, zs, into, {j: commitment(x) for j, x in xm.items()})
        wit = (n.y1, n.y2, xin, xm, [{j: noise(s.net, s.p.K[j], n.bd, l, s.i, j) for j in xm} for l in range(4)])
        return dict(proof=s.proof(st, answers(s.net, st, wit), wit), zs=zs)

    # ---- cancelling, and the slow path of the gated form ----
    def bound_token(s, by, life, cm, gated, rule):
        k = s.state(by, life, rule="requester_at_Cancel")
        s.need(the_form_names_cancelling=s.f.cancel)
        if gated: base(k.terms[17:18] == b(1), "Drop on a plain key")
        else: s.need(no_Cancel_on_a_gated_key=k.terms[17:18] != b(1))
        return k, s.find(s.bound, k, cm, s.keeps(rule), "key_and_life_at_Cancel")

    @step("by", "life", "cm", "amt?")
    def cancel(s, by, life, cm, amt=None):
        k, n = s.bound_token(by, life, cm, False, "Cancel takes the token")
        k.ledger = k.ledger + (n.res if amt is None or s.keeps("amount at Cancel") else amt)
        return b(1)

    @step("by", "life", "cm")
    def drop(s, by, life, cm):
        k, n = s.bound_token(by, life, cm, True, "Drop takes the token")
        s.claims[cm] = R.Obj(by=n.by, S=n.S, res=n.res, cd=n.cd)
        if not s.keeps("Drop refunds nothing"): k.ledger = k.ledger + s.claims.pop(cm).res
        s.count(k, rule="count at Drop")
        return {j: drop_tag(s.net, s.p.K[j], n.cd, s.i, j) for j in n.S if j != s.i}

    @step("by", "life", "cm", "tags", "amt?")
    def refund(s, by, life, cm, tags, amt=None):
        c = s.find(s.claims, k := s.state(by, life), cm, not s.keeps("a refusal keeps the claim"), "key_and_life_at_Refund")
        base(all(j in ALL and len(t) == 32 for j, t in tags), "form")
        who, due = [j for j, _ in tags], T - 1 - (not s.keeps("T - 1 tags"))
        s.need(senders_rise=rising(who), senders_in_S=set(who) <= set(c.S), sender_is_another=s.i not in who)
        if sum(t == drop_tag(s.net, s.p.K[j], c.cd, j, s.i) or not s.keeps("true tags") for j, t in tags) < due: raise Refused("T - 1 tags")
        if s.keeps("Refund spends the claim"): s.claims.pop(cm, None)
        k.ledger = k.ledger + (c.res if amt is None or s.keeps("amount at Refund") else amt)
        return b(1)

    @step("by", "life", "cm", "tags?")
    def slow(s, by, life, cm, tags=None):  # with no tags the first round, else the second
        n = s.find(s.bound, s.state(by, life), cm, False)
        base(n.lab, "a plain token")
        tag = lambda i, j: G("confirm", s.p.K[i + j - s.i] + n.cd + b(i, j)).read(32)
        if tags is None: return {j: tag(s.i, j) for j in n.S if j != s.i}
        base(all(tags[j] == tag(j, s.i) for j in n.S if j != s.i), "a tag is false")
        return n.op
