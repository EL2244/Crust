"""Attacks on near forms of the stateless signer for four parties (proofs/stateless-four.md, section 7, attacks 1 to 9).

Run:  python3 four_near_forms.py   (about three minutes)

All runs have the sizes of ML-DSA-65, and a stock verifier judges each signature. Parties take messages only. Links, slots, the adder on bits, the three proofs, the MAC on masks,
tags, cookies, directed MACs, steps 6 to 9 and the coordinator follow sections 2 and 3. Proofs and the MAC on masks work in a field of 32 bits. The key is dealt, SHAKE256 stands for F and G',
a silent party is a stop, and stamps, timers and the memory of failed triples across messages are left out. The plays use the adder that takes digits in turn.
A cheater reads its own keys and what it is sent. Plays take new approved messages until the view shows one that suits the move. One play picks its message in the clear, and says so.
Each play must fail under all rules and work with the rules of its row dropped. Last come the drops with which a move does not work.
"""
import sys

from _four_moves import *

ROLES, picked = (0, 1, 2), {}
turn = lambda i: ORDER[i:] + ORDER[:i]


def honest_run(n, plan):
    n = World(int(n.rng.integers(1 << 30)), n.drop, FULL)
    L = Lead(n, None, plan)
    ok = all(H(L.drive(M, [tuple(int(j) for j in n.rng.permutation(4)[:3])], live=live, span=span)) == H(n.clear(M)) for live, span in ((1, 2), (2, 4), (4, 2)) for M in [L.word()])
    return ok and not n.refused and not any(len(v) > 1 for v in n.pads.values())


def world(n, J):
    L = Lead(n, J)
    return L, L.word(), L.ps[J] if J is not None else None


def summands(n, M):
    """For the judges: a and r of nonce 0 under ROLES."""
    return index_of(n, 1, M) + index_of(n, 2, M), index_of(n, 0, M) + index_of(n, 3, M) + 1


def propagate(how):
    """J is E_2. It flips its share of the first opening, and adds the next messages of E_1 in both runs."""
    def play(n):
        L, M, J = world(n, 2)
        lie = lambda what, v, **e: {o: flip(p) if o == ("G", 0) else p for o, p in v.items()} if what == "share" else v
        own = []
        for J.lie in (honest, lie):
            own.append(H(n.tag, L.run(M, "nonces", ROLES, (0,), upto=1)[0][1][2, 1]))
        a, r = summands(n, M)
        edits = [lambda i, x, d: d] if how == "true slots" else [lambda i, x, d, more=more: dict(d, slots={**d["slots"], (2, 1): own[0]}, **more) if i == 1 else d for more in (dict(more=own[1:]), {})]
        for edit in edits:
            got = []
            for J.lie in (honest, lie):
                L.run(M, "nonces", ROLES, (0,), upto=3, edit=edit)
                got.append(J.seen["heard"].get(("G", 6)))
            if all(x is not None for x in got) and (got[0] ^ got[1] ^ J.seen["h"]["m", ("P", 1)] == ((a >> 2 & 7) + (r >> 2 & 7) == 7)).all():
                return True
    return play


def carries(n):
    """J is E_2. A false carry turns a_top + c into a_top + 1 - c."""
    L, M, J = world(n, 2)
    got = []
    for J.lie in (honest, lambda what, v, **e: {o: flip(p) for o, p in v.items()} if what == "share" and e["i"] == 6 else v):
        L.run(M, "nonces", ROLES, (0,), file=False)
        got.append(J.seen.pop("w", None))
    a, r = summands(n, M)
    return got[1] is not None and (((got[0] - got[1])[0] % 8 == 1) == (a % (1 << 17) + r % (1 << 17) >> 17)).all()


def same_pads(n):
    L, M, J = world(n, 0)
    return low_index(n, J, M, public_summand(n, L, M, J, ROLES), 3)


def later_pass(n, L, M, J, a, head=()):
    """Lists of attempts above the first pass. E_1 opens the response of the next one that passes."""
    for x in range(a + 1, a + 25, 6):
        if L.run(M, "attempts", ROLES, head + tuple((0, x + i) for i in range(6)), upto=11)[2] or response_key(n, J) is not None:
            break
    return is_s1(n, response_key(n, J))


def above(n):
    L, M, J = world(n, 2)
    return later_pass(n, L, M, J, first_pass(L, M, J)[0])


def gap(n):
    L, M, J = world(n, 2)
    while not (a := first_pass(L, M, J)[0]):      # attempt 0 has to fail
        M = L.word()
    return later_pass(n, L, M, J, a, ((0, 0),))


def entries(each):
    """J is E_1. It sees which listed attempts pass, and shows E_2 a later pass: alone in a session of its own, or beside the first."""
    def play(n):
        L, M, J = world(n, 1)
        for _ in range(3):
            items = tuple((0, a) for a in range(14))
            L.run(M, "nonces", ROLES, (0,))
            J.lie = honest
            L.run(M, "attempts", ROLES, items, file=False)
            good = [it for it, p in J.seen["verdict"].items() if p is None]
            for more in [[it] for it in good[1:]] if each else [good]:
                J.lie = lambda what, v, **e: {it: x for it, x in v.items() if it not in good} | {it: e["entry"](it) for it in more} if what == "seven" else v
                stops = L.run(M, "attempts", ROLES, items, file=False)[2]
                if is_s1(n, response_key(n, J)):
                    return True
                if 2 in stops:
                    return False
            M = L.word()
    return play


def skip(between):
    """All three parties are honest. The coordinator lists a nonce above the one that signs, alone or beside a failed nonce below."""
    def play(n):
        L, M, _ = world(n, None)
        for _ in range(12):
            L.drive(M, [ROLES], live=1)
            star = sum(m == M and f[0] == "high" for m, f in L.jar)      # the reports tell which nonce signed
            head = ((star - 1, sum(m == M and f[:2] == ("low", star - 1) for m, f in L.jar)),) if between else ()
            for nu in (star + 1, star + 2) if star or not between else ():
                L.run(M, "nonces", ROLES, (nu,))
                for a in range(0, 24, 6):
                    _, told, stops, sig = L.run(M, "attempts", ROLES, head + tuple((nu, a + i) for i in range(6)))
                    if stops or sig:
                        return second_value(n, M, [sig])
                    if ("high", nu) in told.get(1, ()):
                        break
            M = L.word()
    return play


def window(L, M, span=3):
    """The next attempts on each of the nonces 0 to 3 that has not failed."""
    has = lambda f: (M, f) in L.jar
    return tuple((nu, a + i) for nu in range(4) if not has(("high", nu)) for a in [next(a for a in range(99) if not has(("low", nu, a)))] for i in range(span))


def all_nonces(n):
    """J is E_1 and forms a signature from each release."""
    L, M, J = world(n, 1)
    for _ in range(3):
        L.run(M, "nonces", ROLES, (0, 1, 2, 3))
        for _ in range(4):
            window(L, M) and L.run(M, "attempts", ROLES, window(L, M))
        if second_value(n, M, J.seen.pop("sigs", ())):
            return True
        M = L.word()


def early_release(n):
    """J is E_2. It lists a failed attempt of the nonce that signs beside the pass of a later nonce, and releases this pass."""
    L, M, J = world(n, 2)
    for _ in range(6):
        L.run(M, "nonces", ROLES, (0, 1, 2, 3))
        for _ in range(4):
            window(L, M) and L.run(M, "attempts", ROLES, window(L, M))
        known = [J.seen.get(("passed", n.mu(M), nu)) for nu in range(4)]
        good = [x[0] for x in known[:known.index(None) if None in known else 4] if x[1] is None]
        if len(good) > 1 and good[0][1] and all(L.proof(M, ("high", nu), 1, ROLES) for nu in range(good[1][0]) if nu != good[0][0]):
            J.lie = lambda what, v, **e: [e["release"](good[1])] if what == "eight" else v
            return second_value(n, M, [L.run(M, "attempts", ROLES, ((good[0][0], good[0][1] - 1), good[1]))[3]])
        M = L.word()


def other_attempt(n):
    """J is E_2. It releases an attempt that E_1 did not open."""
    L, M, J = world(n, 2)
    while (got := first_pass(L, M, J))[1] is not None:      # the nonce has to pass (T3)
        M = L.word()
    a, sigs = got[0], []
    for x in range(a + 1, a + 7):
        J.lie = lambda what, v, **e: [e["release"]((0, x))] if what == "eight" else v
        sigs.append(L.run(M, "attempts", ROLES, tuple((0, y) for y in range(a, x + 1)), file=False)[3])
    return second_value(n, M, sigs)


def two_roundings(n):
    """J is E_1, and two parties take turns as the dealer. Step 6 shows the low part of each listed attempt."""
    L, M, J = world(n, 1)
    for _ in range(3):
        L.run(M, "nonces", ROLES, (0, 1, 2, 3))
        for D in (0, 3):
            L.run(M, "attempts", (D, 1, 2), tuple((nu, a) for nu in range(4) for a in range(16)), upto=10, file=False)
        if low_key(n, J) is not None:
            return is_s2(n, low_key(n, J))
        M, J.seen["shown"] = L.word(), []


def false_tops(n):
    """J is E_2. It spoils its message of step 6 on the first pass, so that E_1 reports a failure."""
    L, M, J = world(n, 2)
    a = first_pass(L, M, J)[0]
    low = int(J.seen["low part"][0])
    spoil = lambda x, s: pack([((int.from_bytes(x[:3], "little") << s) - low) % Q >> s]) + x[3:]      # the first value of psi' moves to 0
    J.lie = lambda what, v, **e: [spoil(v[0], 7 * (len(v[0]) == 3 * 1536))] if what == "six" else v
    L.run(M, "attempts", ROLES, ((0, a),))
    J.lie = honest
    return later_pass(n, L, M, J, a)


def tops_by_role(n):
    """J is E_2 and tells no lie. The message is picked in the clear, so that the test on top bits passes an attempt under one E_1 and fails it under another."""
    L, M, J = world(n, 2)

    def apart(mu):
        for a in range(99):
            w1, ct, _, low, _ = n.attempt(mu, (0, a))
            if low is None:
                part = {j: n.psi(n.seed[j], n.piece[j], mu, (0, a), ct)[n.z.hi:] for j in FOUR}
                ps = n.shift(n.rounding(mu, 0)) + sum(part.values())
                v = {n.low((ps - (part[j] & 127)) % Q, w1, ct, 127) is None for j in (0, 1, 3)}
                if True in v:
                    return len(v) == 2
    while n.pk not in picked and not apart(n.mu(M)):
        M = L.word()
        n.memo.clear()
    M = picked.setdefault(n.pk, M)
    [p.ok.add(M) for p in L.ps]
    for roles in ((1, 0, 2), (0, 1, 2), (0, 3, 2)):
        first_pass(L, M, J, roles)
    return is_s1(n, response_key(n, J))


def two_roles(n):
    """J is D and E_1. It deals zeros, answers E_2 after it has read the message of each round, and passes both proofs with the pair (0, z) on the z of E_2."""
    L, M, J = world(n, 1)
    plan, C, key, mu, tops = PLANS["turn", "nonces"], n.z.hi, J.pair[2], n.mu(M), []
    st = dict(M=M, kind="nonces", plan="turn", roles=(1, 1, 2), split=None, items=(0,), facts={})
    r, zero = sum(n.idx(J.seed[j], mu, "nonces", (0,)) for j in (0, 3)) + 1, np.zeros(C, np.uint8)
    for carry in (0, 1):
        reply, V, e, said = L.ps[2].ask(2, start=st), n.first(st), {}, {}
        V0 = V
        for i in range(plan.E + 4):
            if "stop" in reply:
                return False
            got = {to: seal(n, key, V, n.padlabel(V, V0, i), 2, 1, m[0])[0] for to, m in reply["out"].items()}
            if i <= plan.E:
                heard = dict(zip(plan.opens[i], read(got.get(1, b""), len(plan.opens[i]), C)))
                said.update({o: p ^ carry if o == plan.carry else zero for o, p in heard.items()})
                e.update({o: said[o] ^ p for o, p in heard.items()})
                out = {0: bytes(len(plan.deals[i]) * C // 8)} | ({1: join([said[o] for o in heard])} if i else {})
            elif i == plan.E + 1:
                top, last, salt = read(got[1], 3, C), bytes(3 * C // 8), n.salt(key, V0)
                said.update({o: zero for o in plan.opens[i]})
                empty = {x: bytes(4 * size(C // 16 * sum(plan.shape[x]))) for x in plan.shape}
                VQ = n.prover(1, V, salt, last)
                (_, z), coins = second(*(lanes(x, np.arange(C)) for x in plan.public_side(1, said, r, e)), plan.shape["evaluator"], salt, VQ, empty["evaluator"], n.proofkey(key, 1, VQ))
                out = {0: text(empty["dealer"], 0, b""), 1: last + empty["evaluator"]}
            elif i == plan.E + 2:
                (_, y), seen = parse(got[1])[0][0]
                out = {0: text((0, z), H("verdict", n.tag, (VQ, coins))), 1: text({0: ((0, y), seen)})}
            else:
                tops.append([p ^ m for p, m in zip(top, read(parse(got[1])[0], 3, C))])
                break
            inbox = {f: seal(n, key, V, n.padlabel(V, V0, i), 1, 2, x) for f, x in out.items()}
            d = dict(inbox=inbox, slots={(f, 2): H(n.tag, m) for f, m in inbox.items()} | {(2, to): H(n.tag, m) for to, m in reply["out"].items()})
            reply, V = L.ps[2].ask(2, delivery=d), n.view(V, d)
    return (number([tops[0][1] ^ tops[1][1], tops[0][1], tops[0][2]]) == index_of(n, 1, M) >> 17).all()


def silent(what, **e):
    """J answers only as an evaluator in sessions for nonces."""
    if what == "reply" and (e["kind"] == "attempts" or e["role"] == 0):
        raise Refused("silent")


def beside(lie, start, verdict):
    """An honest coordinator beside J, which is party 1. The order of triples begins at the place start, and the honest triple has place 2."""
    def play(n):
        L, M, J = world(n, 1)
        J.lie = lambda what, v, **e: lie(n, J, what, v, **e)
        out = L.drive(M, turn(start), live=1, span=2)
        assert out == verdict if isinstance(out, str) else H(out) == H(n.clear(M))      # a move that fails leaves the true signature
        return out == verdict
    return play


def bad_macs(n, J, what, v, **e): return silent(what, **e) or ([(f, c, {x: bytes(32) for x in m}) for f, c, m in v] if what == "report" else v)
def true_macs(n, J, what, v, **e): return silent(what, **e) or v
def no_entry(n, J, what, v, **e): return [x for x in v if x[3] is None] if what == "eight" else v
def no_signature(n, J, what, v, **e): return None if what == "sig" else v


def false_g(n, J, what, v, **e):
    """J also spoils its MAC on masks, so that the other evaluator stops with no report."""
    silent(what, **e)
    if what == "unmask":
        return v[0], [0]
    false = lambda f: f[:2] + (pack((unpack(f[2], n.z.hi) + 1) % 8),)
    return [(false(f), n.fact(J.ck, e["mu"], false(f)), {x: n.fact(k, e["mu"], false(f), J.j, x) for x, k in J.pair.items()}) for f, _, _ in v] if what == "report" else v


TABLE = [
    ("mask view", "1. masks read the view: the propagate bit of digit 1 shows on all 1,280 coefficients", [propagate("true slots")] * 2),
    ("slots", "1. slots and no flat list of hashes: the same bit shows", [propagate("one list")] * 2),
    ("check", "2. masks come off after the proofs: the carry c_b shows on all coefficients", [carries] * 2),
    ("pad view", "3. pads read the view: 17 false deals show the low 17 bits of r on all coefficients", [same_pads] * 2),
    ("facts below", "4. facts on the attempts below an interval: two responses on one nonce give s_1", [above] * 2),
    ("entry each", "4. an entry for each attempt below the pass, at E_2: the same", [entries(True)] * 2),
    ("one answer", "4. one answer on a nonce, at E_2: the same", [entries(False)] * 2),
    ("one interval", "4. no gap among attempts: the same", [gap] * 2),
    ("nonces below", "4. facts on the nonces below a list: a second valid signature, from three honest parties", [skip(False)] * 2),
    ("nonces between", "4. facts on the nonces in a gap: the same", [skip(True)] * 2),
    ("lower at E2", "4. a release waits for lower nonces, at E_2: a second valid signature", [all_nonces] * 2),
    ("lower at E1", "4. the same test at E_1: a second valid signature", [early_release] * 2),
    ("opened only", "4. E_1 takes a release only on the attempt that it opened: a second valid signature", [other_attempt] * 2),
    ("shift apart", "5. the shift has an index of its own: two dealers round apart, and two challenges give s_2", [two_roundings]),
    ("whole low part", "5. step 6 sends the whole low part with a tag: false top bits give a false fact, then s_1", [false_tops] * 2),
    ("whole low part", "5. the same rule: two choices of E_1 judge one attempt apart, then s_1", [tops_by_role]),
    ("three roles", "6. three distinct roles: two runs show the top three bits of the hidden index on all coefficients", [two_roles] * 2),
    ("facts members, pick members", "7. facts from both other members, at evaluators and at the coordinator: a bad MAC fails the honest triple in each of three sweeps, and silence the others", [beside(bad_macs, i, "struck") for i in (0, 1, 3)]),
    ("pick members", "7. the rule at the coordinator alone: evaluators refuse true MACs from outside the triple, with the same end", [beside(true_macs, i, "struck") for i in (0, 1, 3)]),
    ("last entry, progress", "8. the test for a missing entry, with the rule of progress: sessions go on with no new fact, and nothing fails", [beside(no_entry, 1, "stalled")] * 2),
    ("progress", "8. a second move, on the rule of progress alone: E_1 keeps the signature, with the same stall", [beside(no_signature, 0, "stalled")] * 2),
    ("value members", "9. the value of a fact from reports that count: a false g fails the honest triple in each of three sweeps, and silence the others", [beside(false_g, i, "struck") for i in (0, 1, 3)]),
]
IDLE = [
    ("facts members, pick members", "facts from both other members, if the honest triple comes first", [beside(bad_macs, 2, "struck")]),
    ("facts members, pick members", "facts from both other members, if the MACs of J are true", [beside(true_macs, i, "struck") for i in (0, 1, 3)]),
    ("facts members", "the test of members at evaluators alone", [beside(bad_macs, i, "struck") for i in (0, 1, 3)]),
    ("value members", "the rule on values, if the honest triple comes first", [beside(false_g, 2, "struck")]),
    ("last entry", "the test for a missing entry alone", [beside(no_entry, 1, "stalled")] * 2),
    ("progress", "the rule of progress alone, against a missing entry", [beside(no_entry, 1, "stalled")] * 2),
]

if __name__ == "__main__":
    controls(check, TABLE, IDLE, [lambda n, p=p: honest_run(n, p) for p in ("turn", "pairs")], lambda seed, drop: World(seed, drop, FULL))
    print("A CHECK FAILED" if bad else "all checks hold")
    sys.exit(bool(bad))
