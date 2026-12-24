"""Plays on the key and the pool for pick_hard_toy.py. Signer 0 cheats, signer 1 may be copied, and the last signer is never copied and never falls."""
from _pick_hard_world import *

SMALL = (1, 1, 1)
shows = lambda w, *what: any(w.judge.look().get(x) for x in what)
both = lambda a, b: {**a, **b}
OTHER, SALT = H("other"), H("salt")


def second_statement(how):
    """A copy after Input gets another request for Prove, which differs at the place of the cheater."""
    def play(net):
        w = World(net, counts=SMALL); br, r = w.pool(to="input"); (twos, d), _ = w.request("prove", r)
        side, other = w.fork(br, {1}), (both(twos, {0: OTHER}), d)
        if how == "plain":
            side[1].plain(common=other, private=None, bytes=b"x" * 32)
        elif how == "both":
            first = w.deliver({2: br[2]}, other, go=False); w.deliver(side, other)
        w.deliver(br, (twos, d))
        if how == "borrowed":      # a new process of the good signer, in a second pool, gates the request that the copy needs
            w.deliver({2: w.pool(to="input")[0][2]}, other, go=False)
        if how in ("after", "borrowed"):
            w.deliver(side, other)
        return shows(w, "two proofs on one list") and shows(w, "a sum on hidden values")
    return play


def other_part(listed):
    def play(net):
        w = World(net, counts=SMALL); br, r = w.pool(to="nonces"); common, private = w.request("slot", r); side = w.fork(br, {1})
        w.deliver(br, common, private); digests = {i: H("part", i, private[i] + (listed and i == 1)) for i in w.S}
        node = side[1].take(common=common, digests=digests, private=private[1] + 1)
        w.passes(side, {1: (node or {}).get("node")})
        return shows(w, "a sum on hidden values")
    return play


def two_builds(net):
    w = World(net, counts=SMALL); br = {i: w.new(i) for i in w.S}; br[9] = w.new(1, br[1].bytes, build=1)
    strings = {i: br[i].u for i in w.S}; node = {i: (p.strings(strings=strings) or {}).get("node") for i, p in br.items()}
    run = lambda node: {i: p.go(key=(w.keys({p.i: p}, node[i], p.i) or [b""])[0]) for i, p in br.items() if node[i]}
    r = run(node)
    for name in ("nonces", "slot"):
        common, private = w.request(name, {i: r[i]["reply"] for i in w.S}); private = private or {i: None for i in w.S}
        r = run({i: (p.take(common=common, digests={j: H("part", j, private[j]) for j in w.S}, private=private[p.i]) or {}).get("node") for i, p in br.items()})
    return shows(w, "a sum on hidden values")


def known_bytes(zero):
    """The adversary supplies the bytes of the good signer and computes the seed of its first nonce."""
    def play(net):
        w = World(net, counts=SMALL); b = bytes(64) if zero else net.rng.bytes(64); br = {i: w.new(i, b if i == 2 else None) for i in w.S}
        if br[2].v is None:
            return False
        br, _ = w.pool(br); cms, _ = w.commit(br, 0)
        ghost = Signer(w, 2, True); ghost.store = dict(own=bytes(32)); ghost.open(task=w.rec["task"], count=0, bytes=b)
        return cms[2] == H("pad-commit", br[0].p["sid"], 2, 0, H("seed", flow(64, "commit", (br[0].p["sid"], 2, 0), flow(64, "coins", ghost.v, (br[0].node, 0))[:32])))
    return play


def old_strings(kind):
    """Signer 1 starts again on old bytes, beside a new process of the good signer, or the good signer is shown two lists."""
    def play(net):
        w = World(net, counts=SMALL); br = {i: w.new(i) for i in w.S}; old = {i: p.u for i, p in br.items()}
        if kind == "two":
            side = w.fork(br, {1}); other = both(old, {0: OTHER * 2})
            node = {i: (p.strings(strings=other) or {}).get("node") for i, p in both(side, {2: br[2]}).items()}; w.passes(side, node)
            br, r = w.begin(br)
            for name in STEPS[1:STEPS.index("prove") + 1] if len(r) == 3 else ():      # the copy gets each request too
                request = w.request(name, r); r = w.deliver(br, *request); w.deliver(side, *request)
        else:
            w.pool(br, to="prove"); new = {i: w.new(i, br[i].bytes if i < 2 else None) for i in w.S}
            node = {i: (p.strings(strings=old if kind == "old" else {j: q.u for j, q in new.items()}) or {}).get("node") for i, p in new.items()}
            w.pool(new, w.passes(new, node), to="prove")
        return shows(w, "a sum on hidden values", "two proofs on one list", "two values under one pad")
    return play


def old_chain(net):
    """Signer 1 starts again on old bytes, and a new process of the good signer follows the old requests and gates another private part."""
    w = World(net, counts=SMALL); br = {i: w.new(i) for i in w.S}; old = {i: p.u for i, p in br.items()}
    br, first = w.begin(br); common, private = w.request("slot", w.deliver(br, first)); w.deliver(br, common, private)
    new = {i: w.new(i, br[i].bytes if i < 2 else None) for i in w.S}
    for strings in (old, {j: q.u for j, q in new.items()}):
        node = {i: (p.strings(strings=strings) or {}).get("node") for i, p in new.items()}
        if node[2]:
            w.passes(new, node); break
        new.update({i: w.new(i, br[i].bytes) for i in (0, 1)})
    w.deliver(new, first); w.deliver(new, common, both(private, {1: 99}))
    return shows(w, "a sum on hidden values")


def foreign_entry(moved):
    """The list after List holds a foreign entry at the place of signer 1, for all or, in private parts, for the good signer alone."""
    def play(net):
        w = World(net, counts=SMALL); br, r = w.pool(to="delivery"); alien = both(r, {1: (OTHER, H("toss-commit", br[0].p["sid"], 1, SALT))})
        w.deliver(br, *((b"moved", {0: r, 1: r, 2: alien}) if moved else (alien,)))
        return shows(w, "a secret on a foreign list")
    return play


def same_request(net):
    w = World(net, counts=SMALL); br, r = w.pool(to="toss"); side = w.fork(br, {1})
    w.deliver(br, r); w.deliver(side, r)
    return shows(w, "a sum on hidden values")


def two_pools(net):
    w = World(net, counts=SMALL); br, _ = w.pool(); new, _ = w.pool({i: w.new(i, br[i].bytes if i == 1 else None) for i in w.S})
    w.approve(b"m"); w.commit(new, 0); w.start(br, 0, b"m")
    return shows(w, "one seed on two nonces")


def no_echo(net):
    w = World(net, counts=SMALL); br, r = w.pool(to="slot"); side = w.fork(br, {1}); common, _ = w.request("echo", r)
    r = w.deliver(br, common); q = w.deliver(side, [common[0] + 1])
    return len(w.deliver(side, b"", {i: {j: OTHER for j in w.S if j != i} for i in w.S})) > 1


def late_secret(at):
    """The cheater, or the coordinator in the name of the good signer, names a secret after the others have shown, and so picks the toss."""
    def play(net):
        w = World(net, counts=SMALL); br, r = w.pool(to="toss")
        pick = next(x for x in (both(r, {at: bytes([b]) * 32}) for b in range(256)) if H("toss", H("view", br[0].p["view"], x))[0] < 8)
        return 2 in w.deliver(br, pick)
    return play


def false_input(how):
    """A pool that becomes ready at the good signer on a latent that no proof holds."""
    def play(net):
        w = World(net, counts=SMALL); br, r = w.pool(to="input"); (twos, d), _ = w.request("prove", r); d[0] = (d[0] + 10 ** 6) % P
        if how == "digest":
            twos = both(twos, {2: OTHER}); w.fall(1)      # nobody else tests the proof of the good signer
        r = w.deliver(br, (twos, d))
        if len(r) < 3:
            return False
        ts, proofs = w.request("check", r); at = {"proof": 0, "sums": 2}.get(how)
        if at is not None:
            ts[at] = [(t + ws[0] * 10 ** 6) % P for t, ws in zip(ts[at], br[0].p["weights"])]
        if how == "sums":      # signer 1 is corrupt too, so that nobody else tests the proof of the good signer
            w.fall(1)
        br, r = w.pool(br, w.deliver(br, ts, proofs), since="pledge", to="pledge")
        if how == "listed" and len(r) == 3:      # both others are corrupt, so they can fix the opening that they list for the good signer
            w.fall(1); r[2] = H("pledge", br[0].p["sid"], 2, (SALT, [-sum(br[j].p["opening"][1][v] for j in (0, 1)) % P for v in range(3)]))
        r = w.deliver(br, r) if len(r) == 3 else {}
        if how == "listed" and len(r) == 3:
            r[2] = (SALT, r[2][1])
        if len(r) == 3 and how in ("opening", "own", "listed"):
            at = 0 if how == "opening" else 2; r[at] = (r[at][0], [-sum(r[j][1][v] for j in w.S if j != at) % P for v in range(3)])
        return len(r) == 3 and 2 in w.deliver(br, r)
    return play


def foreign_digest(net):
    """Both others are corrupt, the latents are true, and the request for Prove holds a foreign digest at the place of the good signer. Gives whether its pool got ready, and what shows after three nonces."""
    w = World(net, counts=(3, 3, 2)); w.fall(1); w.approve(b"m"); br, r = w.pool(to="input"); (twos, d), _ = w.request("prove", r)
    br, r = w.pool(br, w.deliver(br, (both(twos, {2: OTHER}), d)), since="check")
    [w.sign(br, n, b"m", w.free(br, "search"), w.free(br, "spare") or 0) for n in (range(3) if len(r) == 3 else ())]
    return len(r) == 3, w.judge.look()


def pledge_of_another(net):
    """Under all rules: the list for Open holds a foreign commitment at the place of signer 1, which stands. The good signer opens, signer 1 falls, and the pool does not get ready."""
    w = World(net, counts=SMALL); br, r = w.pool(to="pledge"); opening = (SALT, [1, 2, 3])
    out = w.deliver(br, both(r, {1: H("pledge", br[0].p["sid"], 1, opening)})); w.fall(1)
    return sorted(out) == [0, 2] and 2 not in w.deliver(br, both(out, {1: opening})) and (2, "go", "zero") in net.refused and not w.judge.look()


POOL = [("form", "70, 72: a plain call gives a copy a second proof and sums under one link mask", [second_statement("plain")]),
        ("build", "75: two builds on equal bytes send two values under one pad", [two_builds]),
        ("own key", "77: known bytes give the seed of a nonce before Reveal", [known_bytes(False)]),
        ("one request", "79: the good signer gates two requests, and a copy proves twice", [second_statement("both")]),
        ("lengths", "79: the list after List travels in private parts, and a secret opens on a foreign entry", [foreign_entry(True)]),
        ("own part", "80: another private part under the listed digests", [other_part(False)]),
        ("parts in node", "80, 82: another private part under its own digest", [other_part(True)]),
        ("own entry", "81: a secret of the toss opens on a foreign entry", [foreign_entry(False)]),
        ("gate names node", "82: an old gate serves a second request", [second_statement("after")]),
        ("gate names ends", "82: the gate of the copy serves as the gate for it", [second_statement("after")]),
        ("parent in node", "82: a process of the good signer in another pool gates the second request of a copy", [second_statement("borrowed")] * 2),
        ("common in node", "82: the gates of one request serve another", [second_statement("after")]),
        ("gates", "83: a copy proves twice", [second_statement("after")]),
        ("pool coins", "84: two copies on one node send two inputs under one pad", [same_request]),
        ("trunk in coins, names in commit", "86 and the names in the hash of Commit: one seed serves a nonce of two pools", [two_pools]),
        ("strings in node, own nonce", "19, 78: a new process of the good signer follows an old chain", [old_chain]),
        ("own string, own nonce", "19, 78: the same, on the old strings", [old_chain]),
        ("secrets", "27: the cheater picks the toss", [late_secret(0)]),
        ("proofs", "34: a pool is ready on a false latent", [false_input("proof")]),
        ("own sums", "33: the same, by a shift of the sums of the good signer", [false_input("sums")]),
        ("zero", "39: the same, with sums that are not zero", [false_input("zero")]),
        ("openings", "39: the same, by an opening that misses its commitment", [false_input("opening")]),
        ("own pledge, own opening", "38, 39: the same, by an opening in the name of the good signer", [false_input("listed")])]
POOL_IDLE = [("some bytes", "76, bytes that are not all zero", [known_bytes(True)]),
             ("own string", "78, the own string", [old_strings("old"), old_chain]), ("one list", "78, one list of strings", [old_strings("two")]),
             ("strings in node", "78, strings in the first node", [old_strings("new"), old_strings("old"), old_chain]),
             ("trunk in coins", "85, 86, the trunk", [two_pools]), ("round in node", "82, the round", [second_statement("borrowed"), second_statement("after")]), ("echo", "20, the echo, behind the gates", [no_echo]), ("entry", "26, the own entry, behind row 81", [foreign_entry(False)]),
             ("own secret", "27, the own secret, beside its commitment", [late_secret(2)]), ("own digest", "30, the own second digest", [false_input("digest"), lambda net: foreign_digest(net)[1]]),
             ("own pledge", "38, the own commitment", [false_input("listed")]), ("own opening", "39, the own opening, beside its commitment", [false_input("own")])]
