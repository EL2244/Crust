"""The beacon, the release at a quorum and the options on draws of the stateless signer for four parties (proofs/stateless-four.md, Tables A to C).

Run:  python3 four_release_inputs.py   (about five minutes)

Part 1 runs at full size and signs for a stock verifier. Part 2 plays one cheater beside an honest coordinator. Part 3 plays moves that must fail under all rules
and work with the rule of their row dropped, and lists the rules for which no play was found. Parts 2 and 3 run on polynomials of 8 values, before a verifier of that size.
At that size lattice reduction gives the key from A and t, and the hidden masks from the view of an evaluator. No play uses it, and a control shows only that the move of its row fails.
Part 4 plays eight of the moves again at full size, where a second value must pass a stock verifier and least squares read two rounds in place of ten.
Real: steps 6 to 9, links, slots, tags, cookies and MACs on facts, and the steps of Tables A and B. Ideal: steps 1 to 5, the dealing of the key and identity signatures.
four_dealers_inputs.py plays the rows on the second dealer.
"""
import re
import sys
from itertools import product

from _four_release_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def each(name, holds):
    """Each play of a row must work with its rules dropped."""
    got = re.search(r": (\d+) of (\d+), and", name)
    check(name, holds and (not got or got[1] == got[2]))


def a_round(t, L, r, voters=None, sweeps=3):
    """Work ahead, then the second approval. Gives the signature, and whether a reader opened it from the votes."""
    M, source = round_of(r), t.terms["source"]
    t.allow(M)
    it = L.drive(M, "hold", sweeps=sweeps)
    if source == "votes":
        copies, vs = L.copies(M, it, FOUR) if it else {}, t.votes(M, voters or t.good[:3])
        sig = Outsider(t).read(r=r, ahead=L.ahead.get(M, {}), copies=copies, seeds=seeds_of(vs))
        a = None if sig else L.pick("votes", M, r, [dict(sigs=list(x)) for x in combinations(vs, 3)])
        return sig or a and L.drive(M, "open", a, sweeps=sweeps), sig is not None
    t.tick(r)
    return L.drive(M, "open", L.pick("cert", M, r, [t.cert(r)]) if source == "cert" else {}, sweeps=sweeps), False


def full():
    count = 0
    for i, source in enumerate(("clock", "cert", "votes")):
        t = Group(Place(i, (), FULL), source)
        for r in (1, 2):
            sig, calm = a_round(t, Lead(t, r), r)
            count += true(t, round_of(r), sig) and stock(t, round_of(r), sig) and calm == (source == "votes") and Outsider(t).value(r=r, sig=sig) is not None and not t.n.refused
    L, M = Lead(t), round_of(3)
    t.allow(M), L.drive(M, "hold")
    sig = L.drive(M, "open", dict(sigs=t.votes(M, (0, 2, 3))))
    count += true(t, M, sig) and stock(t, M, sig)
    check("a stock verifier refuses a changed pad byte of the hints, and one more byte", not stock(t, M, pad_byte(t, sig)) and not stock(t, M, sig + b"\0"))
    for ver in (3, 4):
        t, M = Group(Place(ver, (), FULL), ver=ver), formed(b"", b"a message")
        t.allow(M)
        sig = Lead(t, 2).drive(M)
        count += true(t, M, sig) and stock(t, M, sig)
    check("full size: %d of 9 signatures equal those computed in the clear, and a stock verifier accepts them" % count, count == 9)


def pad_byte(t, sig): at = len(sig) - t.n.z.k - 1; return sig[:at] + b"\1" + sig[at + 1:]


def hints_missed(ver, offsets_of=None):
    """Hints, by HighBits, that (T2) does not count: near both edges of each of the 16 arcs, over all sums S of the masks and dithers on the low part."""
    t = Group(Place())
    c, missed = t.key(ver), 0
    c.off = t.key(offsets_of or ver).off
    S = np.arange(-64 * (c.span // 2), 64 * (c.span - 1 - c.span // 2) + 61)
    for w1, side, e in product(range(16), (1, -1), range(-25, 26)):
        x, u = side * G2 + e, 300 * side      # x is the low part plus c t_0, and u is c t_0
        if FI.high_bits(np.array([2 * G2 * w1 + x]))[0] != w1:
            missed += int((~c.counted(16 * (x - u) + S, u)).sum())
    return missed


LIES = {"silent in step 8": lambda n, w, v, e: {} if w == "eight" else v,
        "false value": lambda n, w, v, e: ((v[0] + 1) % Q, v[1]) if w == "show" else v,
        "no facts": lambda n, w, v, e: [] if w == "facts" else v,
        "false MACs": lambda n, w, v, e: [(f, c, {x: bytes(32) for x in m}) for f, c, m in v] if w == "facts" else v,
        "false final": lambda n, w, v, e: v + [e["told"](("final", 0, 0))] if w == "facts" else v,
        "a fact of another form": lambda n, w, v, e: [e["told"](("g", 0, b"x"))] + v if w == "facts" else v,
        "a value missing ahead": lambda n, w, v, e: v and {k: x for k, x in v.items() if k != "psi"} if w == "ahead" else v,
        "false values ahead": lambda n, w, v, e: v and dict(v, psi=(v["psi"] + 8) % Q) if w == "ahead" else v,
        "false copies": lambda n, w, v, e: moved(n, w, v),
        "false seeds": lambda n, w, v, e: {x: bytes(32) for x in v} if w == "seeds" else v,
        "false vote": lambda n, w, v, e: dict(v, sig=bytes(32)) if w == "vote" else v,
        "false signature": lambda n, w, v, e: v and v[:60] + bytes([v[60] ^ 1]) + v[61:] if w == "sig" else v}


def beside_a_cheater():
    count = done = calm = lied = 0
    for i, (name, lie) in enumerate(LIES.items()):
        for J in FOUR:
            for source in ("clock", "cert", "votes"):
                t = Group(Place(100 * i + J), source, J)
                changed = set()
                t.p[J].lie = lambda what, v, **e: (lambda x: changed.update([r] if H(x) != H(v) else []) or x)(lie(t.n, what, v, e))
                for r, voters in ((1, t.good), (2, FOUR)):
                    sig, c = a_round(t, Lead(t, r), r, voters)
                    count, done, calm = count + 1, done + true(t, round_of(r), sig), calm + c
                lied += len(changed)
    check("beside one cheater, who lied in %d: %d of %d rounds end with the signature computed in the clear, %d of them from the votes alone" % (lied, done, count, calm), done == count)


def lead(name, source, false):
    """The coordinator keeps the offer that it took for two sweeps."""
    def play(n):
        t, L, M = held(n, source, "out")
        t.tick(3)
        good = t.cert(3) if source == "cert" else dict(sigs=t.votes(M, t.good))
        return L.drive(M, "open", L.pick(name, M, 3, [false(t, M, good), good]), sweeps=2) is None
    return play


def false_end(last, it=None):
    """The cheater reports the final fact on an attempt that its own facts show to be another one."""
    def play(n):
        t, M = Group(n, "clock", 1), round_of(0)
        false = lambda fs: it or ((0, 0) if ("low", 0, 0) in fs or last and ("final", 0, 0) not in fs else (0, 1))
        t.p[1].lie = lambda what, v, **e: [e["told"](("final",) + false([f for f, _, _ in v]))] + v if what == "facts" and e["kind"] == "attempts" and e["last"] == last else v
        t.allow(M)
        return Lead(t).drive(M, "hold") not in (None, t.clear(M)[1])
    return play


def never_ends(n):
    t, M = Group(n), round_of(3)
    t.allow(M)
    L = Lead(t)
    return L.drive(M, "hold", sweeps=2) is None and L.failed == 8


def plain(n, as_, ver=1):
    t = Group(n, J=3, ver=ver)
    t.roles = roles_for(3, as_)
    return t, [formed(b"", b"message %d" % i) for i in range(60)]


def two_options(option):
    """Both options on one nonce. The cheater tries the second request under either option. On a pass, psi shows the sum of the dithers u modulo 8, and so the hidden one."""
    def play(n):
        t, words = plain(n, "E2")
        J = t.p[3]
        for M in words:
            t.allow(M)
            got, mu = {}, t.pub.mu(M)
            for o, J.follows in ((OPTIONS[1], False), (option, False), (option, True)):
                J.seen.clear()
                Lead(t).drive(M, order=[t.roles], options=o)
                c = Key(n, J.disk[0], 1, OPTIONS[1] if J.follows else o)
                for it in [k[2] for k in J.seen if k[0] == "value" and k[3] == n.z.top[0] and c.high(psi(t, M, k[2])) is None]:
                    (g, _, ct), own = J.seen["w1", mu, it], sum(c.nonce(k, mu, it[0]) % 8 for k in J.disk[0]["seed"].values())
                    got.setdefault(it[0], {})[ct] = psi(t, M, it) - own - (psi(t, M, it) + g - own) % 8
            for both in (list(v.items()) for v in got.values() if len(v) > 1):
                return two(t, both[0][::-1], both[1][::-1])
    return play


def seed_of_u(n):
    t, (M, *_) = plain(n, "E1", 4)
    t.allow(M)
    sig, c, mu, J = Lead(t).drive(M, order=[t.roles]), t.key(), t.pub.mu(M), t.p[3]
    it = next(k[2] for k in J.seen if k[0] == "rest")
    s = J.seen["rest", mu, it][:32]
    xi = 8 * draw(s, n.z.hi, Q, "Y") + c.dither(s) + sum(c.nonce(k, mu, it[0]) for k in J.disk[0]["seed"].values())
    return divide(t, ball(n.z, sig[:48]), inv(8) * ((psi(t, M, it) - xi) % Q) % Q)


def seed_of_m(n):
    (t, words), rows = plain(n, "E1", 4), []
    c, J = t.key(), t.p[3]
    for M in words[:rounds(n)]:
        t.allow(M)
        L, mu = Lead(t), t.pub.mu(M)
        sig = L.drive(M, order=[t.roles])
        nu, a = star = next(k[2] for k in J.seen if k[:2] == ("rest", mu))
        items = [(nu, a + i) for i in range(16)]
        t.run(M, "attempts", t.roles, items, L.facts(M, t.roles, items))
        m = lambda it: c.short(J.seen["rest", mu, star][32:], it[1]) + sum(c.masks(k, mu, it)[0] for k in J.disk[0]["seed"].values())
        rows += [noisy(t, M, sig, star, it, m(star) - m(it)) for it in items[1:]]
    return squares(t, rows)


def calm(source, J=None, **more):
    def run(n):
        t = Group(n, source, J, **more)
        return all(true(t, round_of(r), a_round(t, Lead(t, r), r)[0]) for r in (1, 2)) and not n.twice()
    return run


def lost(n):
    """The coordinator restarts after the work ahead."""
    t, L, M = held(n, "clock", "out")
    t.tick(3)
    return true(t, M, Lead(t).drive(M, "open", {}))


new = lambda n, t: Group(n, "clock", t.J, first=5, old=t)
nine = lambda r: formed(CTX, r.to_bytes(9, "little"))
circle = lambda t: [lose(t, a, b) for a, b in ((0, 1), (1, 2), (2, 0))]
lacks = {0: 1, 1: 2, 2: 0}
opens, value2, key = ": the value opens early", ": a second value", ": the key"
TABLE = [
    ("at rest", "A, the digest at load" + opens, [early("clock", "E1", before=flipped), nobody("clock", flipped, "open", {})]),
    ("terms held", "A, keys with no terms" + opens, [no_terms("E1"), no_terms("E2"), nobody("votes", stripped, None)]),
    ("form", "A, the form follows from M'" + opens, [early("clock", "E1", flag=None, form="plain")]),
    ("prehashed, verifier forms", "A, prehashed forms take the table, with the verifier's M'" + value2, both(3, hashed, True, None)),
    ("one form, verifier forms", "A, one form of a round, with the verifier's M'" + value2, both(3, nine, True)),
    ("first round", "A, the first round" + value2, both(3, group=new)),
    ("last round", "A, the last round" + value2, both(6, group=new)),
    ("terms version", "A, the version of the terms" + value2, both(3, ver=2)),
    ("view flag", "A, the view absorbs the flag: one pad hides two texts", [one_pad("D"), one_pad("out")]),
    ("wait at E2", "A, the wait at E2" + opens, [early(x, "E1") for x in ("clock", "cert", "votes")]),
    ("wait at E1", "A, the wait at E1" + opens, [early(x, "E2") for x in ("clock", "cert", "votes")]),
    ("at a replay", "A, the test at a replay" + opens, [early("clock", "E2", skip=[(1, 3)])]),
    ("source", "A, the source from the terms" + opens, [early("cert", "E1", lambda t, M: dict(source="clock"), before=lambda t: t.tick(3))]),
    ("clock", "A, the clock has reached the round" + opens, [early("clock", "E1"), early("clock", "E2")]),
    ("own clock", "A, the own clock" + opens, [early("clock", "E1", lambda t, M: dict(time=999))]),
    ("cert count", "A, the count of signers" + opens, [cert((3, 4))]),
    ("cert bar", "A, the count from the terms" + opens, [cert((3, 4), lambda t, a: dict(a, count=2))]),
    ("cert distinct", "A, distinct signers" + opens, [cert((3, 3, 4))]),
    ("cert range", "A, the range of signers" + opens, [cert((3, 4, 3), lambda t, a: dict(sigs=a["sigs"][:2] + [dict(a["sigs"][2], i=8)]))]),
    ("cert valid", "A, each signature" + opens, [cert((3, 4, 3), lambda t, a: dict(sigs=a["sigs"][:2] + [dict(a["sigs"][2], i=0)]))]),
    ("cert keys", "A, keys from the terms" + opens, [early("cert", "E1", lambda t, M: own_keys(t, 5, lambda sk, i: dict(i=i, sig=signed(t.n, sk, "main", 3))))]),
    ("cert kind", "A, the kind of a certificate" + opens, [cert((0, 1, 2), kind="proposal")]),
    ("cert chain", "A, the name of the chain" + opens, [cert((0, 1, 2), chain="side")]),
    ("cert round", "A, the round in a certificate" + opens, [cert((0, 1, 2), r=2)]),
    ("no masks", "A, no masks under hold at E2" + opens, [lambda n: (lambda t, L, M: true(t, M, t.it))(*held(n, "clock", "E1"))]),
    ("T3 at E2", "A, (T3) at E2 under hold: a rejected response opens", [false_final("E1", rejected)]),
    ("lower at E2", "A, lower nonces at E2 under hold" + value2, [false_final("E1", above)]),
    ("no release", "A, no masks under hold at E1" + opens, [masks_under_hold]),
    ("final attempt", "A, the attempt at E1 under hold" + key, [other_attempt]),
    ("final lower", "A, lower nonces at E1 under hold" + value2, [false_final("E2", above)]),
    ("final tag", "A, the tag at E1 under hold: a rejected response opens", [false_final("E2", rejected, True)]),
    ("final T3", "A, (T3) at E1 under hold: a rejected response opens", [false_final("E2", rejected)]),
    ("fact kind", "A, a kind for the final fact" + key, [final_as_failed]),
    ("final equal", "A, equal reports: the work ahead ends on a false attempt", [false_end(True)]),
    ("final ends", "A, the final fact ends the work ahead: each triple fails", [never_ends]),
    ("lead tests cert", "A, the coordinator tests a certificate: a stall", [lead("cert", "cert", lambda t, M, good: t.cert(2))]),
    ("verify", "A, Verify at a verifier: a false value", [bytes_again(lambda t, s: s[:60] + bytes([s[60] ^ 1]) + s[61:])]),
    ("length", "A, the length of a signature" + value2, [bytes_again(lambda t, s: s + b"\0")]),
    ("one form of hints", "A, one form of the hints" + value2, [bytes_again(pad_byte)]),
    ("final fact", "B, the final fact" + key, [many_masks]),
    ("two macs", "B, two MACs" + value2, [false_proof(lambda t, M, it, j: macs(t, M, it, j, 3))]),
    ("macs distinct", "B, distinct senders" + value2, [false_proof(lambda t, M, it, j: macs(t, M, it, j, 3, 3))]),
    ("macs range", "B, the range of senders" + value2, [false_proof(lambda t, M, it, j: macs(t, M, it, j, 3, 7))]),
    ("macs valid", "B, each MAC" + value2, [false_proof(lambda t, M, it, j: macs(t, M, it, j, (j + 1) % 3, 3))]),
    ("macs held", "B, MACs under keys that it holds" + value2, [false_proof(lambda t, M, it, j: macs(t, M, it, j, lacks[j], 3, key=bytes(32)), circle)]),
    ("fact mu", "B, the fact names mu" + value2, [fact_of_another_round]),
    ("part kind", "B, a kind for the parts" + opens, [one_vote((0, 3))]),
    ("part place", "B, a place for each part" + opens, [one_vote((1, 3)), one_vote((2, 3))]),
    ("part mu", "B, parts read mu" + opens, [one_vote((1, 3), earlier=True, same=True)]),
    ("seed mu", "B, seeds read mu" + opens, [one_vote((3,), earlier=True)]),
    ("hash kind", "B, two kinds for stream and hash" + opens, [one_vote((3,))]),
    ("seed held", "B, no seed under a missing key" + opens, [one_vote((0, 3), lambda t: lose(t, 1, 2))]),
    ("vote word", "B, the caller's word to vote: the value opens with no word", [one_vote((3,), who=(0, 1))]),
    ("votes count", "B, three votes" + opens, [votes(lambda t, M, vs, mine: dict(sigs=vs))]),
    ("votes bar", "B, the count from the terms" + opens, [votes(lambda t, M, vs, mine: dict(sigs=vs, count=2))]),
    ("votes distinct", "B, distinct voters" + opens, [votes(lambda t, M, vs, mine: dict(sigs=vs + vs[1:]))]),
    ("votes range", "B, the range of voters" + opens, [votes(lambda t, M, vs, mine: dict(sigs=vs + [mine(7)]))]),
    ("votes valid", "B, each signature" + opens, [votes(lambda t, M, vs, mine: dict(sigs=vs + [mine(1)]))]),
    ("votes keys", "B, stored keys" + opens, [early("votes", "E1", lambda t, M: own_keys(t, 4, lambda sk, i: vote_by(t, M, sk, i)))]),
    ("vote mu", "B, mu in a vote" + opens, [votes(lambda t, M, vs, mine: elsewhere(t, round_of(2), t))]),
    ("reader verifies", "B, Verify at a reader: a false value", [reader(moved, lambda t, M, s: s is not None and not true(t, M, s))]),
    ("four tries", "B, four tries: three honest votes open nothing", [reader(moved, lambda t, M, s: s is None)]),
    ("lead tests votes", "B, the coordinator tests votes: a stall", [lead("votes", "votes", lambda t, M, good: dict(sigs=good["sigs"][:2] + [dict(t.votes(M, (t.J,))[0], sig=bytes(32))]))]),
    ("options", "C, the version names the options" + key, [two_options(OPTIONS[3]), two_options(OPTIONS[4])]),
    ("nonce apart", "C, the seed of u gives nothing else" + key, [seed_of_u]),
    ("mask seed attempt", "C, the seed of m reads the attempt" + key, [seed_of_m]),
]
IDLE = [
    ("prehashed", "the table for prehashed forms", [second(3, hashed, True, None, J=3)]),
    ("one form", "one form of a round", [second(3, nine, True, J=3)]),
    ("verifier forms", "the verifier's M'", [second(3, hashed, True, None, J=3), second(3, nine, True, J=3)]),
    ("final last", "the place of the report", [false_end(False)]),
    ("final listed", "a listed attempt in the report", [false_end(True, (0, 99))]),
    ("source votes", "votes as the source, at publish and vote", [other_source]),
    ("part item", "the attempt in the parts", [one_vote((1, 3), earlier=True), one_vote((0, 3))]),
    ("seed kd", "kd in a seed", [one_vote((1, 3), more=lambda t: elsewhere(t, round_of(1003), twin(t))["sigs"])]),
    ("vote kd", "kd in a vote", [votes(lambda t, M, vs, mine: elsewhere(t, round_of(1003), twin(t)))]),
    ("vote version", "the version in a vote", [votes(lambda t, M, vs, mine: elsewhere(t, round_of(1003), twin(t, 2)))]),
    ("vote kind", "the kind of a vote", [votes(lambda t, M, vs, mine: dict(sigs=vs + [dict(i=1, seeds=any_seeds(1), sig=signed(t.n, t.ids[1][0], "main", 3))]))]),
    ("hash picks", "the hash of a seed at a reader", [reader(lambda n, w, v: {x: H(k) for x, k in v.items()} if w == "seeds" else v, lambda t, M, s: s is None, FOUR), reader(moved, lambda t, M, s: s is None),
                                                      reader(moved, lambda t, M, s: s is None, before=lambda t: lose(t, 2, 3, H("new")))]),
    ("low masks apart", "m' apart from the seed of m", [seed_of_m]),
]
AGAIN = ("wait at E2", "T3 at E2", "lower at E2", "fact kind", "final fact", "part kind", "nonce apart", "mask seed attempt")


def at_full_size():
    for rules, text, plays in (row for row in TABLE if row[0] in AGAIN):
        gone, kept = (bool(plays[0](Place(0, drop, FULL))) for drop in ((rules,), ()))
        check("full size, %s: %d of 1, and %d under the rule" % (text, gone, kept), gone and not kept)


if __name__ == "__main__":
    full()
    check("(T2) counts each true hint: %d missed at 18 values, %d at 27" % (hints_missed(1), hints_missed(3)), not hints_missed(1) + hints_missed(3))
    check("with the narrow offsets at 27 values it misses %d edge cases" % hints_missed(3, 1), hints_missed(3, 1) > 0)
    beside_a_cheater()
    controls(each, TABLE, IDLE, [calm(x, J) for x in ("clock", "cert", "votes") for J in (None, 0, 3)] + [calm("votes", ver=3), calm("cert", ver=4), lost], Place)
    at_full_size()
    print("%d rows, %d plays; %d rules with no play found" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE)))
    print("all checks hold" if not bad else "FAILED: %d" % len(bad))
    sys.exit(bool(bad))
