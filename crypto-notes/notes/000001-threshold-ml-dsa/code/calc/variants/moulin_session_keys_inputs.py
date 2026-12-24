"""Unaided Moulin with named origins and session keys: parties take messages and make the tests of Table 4 (proofs/resets-lift-moulin-unaided.md, section 8).

Run: python3 moulin_session_keys_inputs.py
Models: key generation, batches, resharings and three of the four online rounds as messages, at the true moduli on rings of degree 32, with real coins, pair keys, digests, tags, pads,
dealt points, uploads, key steps, one toss in place of tosses 1 to 3, toss 4, one response of the final check, loadings and covers. Key generation and resharing have the lists for C9 and C11
and two calls of Reveal, on one row each. Hidden slots go to the ranks that the layout gives, as in section 4.3 of specs/moulin-unaided-engine.md. Processes can be copied, restarted and read.
Ideal: the KEM, products, the final check and the rows of the cover. The key is the sum of the dealt masks, and a resharing loads the shares modulo q directly.
Not modelled: the program, C7, C10, the last echo, AssertZero on the key rows, products by carries, the rejection test, key files and stock signatures.
A play reads messages, corrupt parties and what a read shows. It gets a pad or makes a tag only under a key that follows from these, or that its search found.
"""
import bisect

from _inputs_kit import controls
from _moulin_session_versions import *


def side(net, kind="batch", form=None, memory=False, bad=(), late=False, old=()):
    """A copy of signer 1 sends its key step on a false reply, under true ciphertexts. The true branch runs to the loading, or a second copy runs it after the reads."""
    hosts, name = world(net, bad=old)
    r = Run(net, kind, hosts, [1, 2, 3], name, committee(net, 2, 3, "AB", bad) if kind == "move" else None, form).upto(1)
    Ko = twin(r.p[1]).keyed(**dict(r.reply(1, 1), Ka=NONE, Kb=BIG))
    x = twin(r.upto(2).p[1])
    load = r.upto(4).out[4][1]
    disks = reads(hosts, 1, memory, not late)
    if late:
        load = walk(net, r, x, "checked", "loaded")
    return wins(net, 0, whole(net, r, 1, secret(net, Ko), load, disks))


def online(net, form=None, memory=False, spend=True, how=None, bad=()):
    """The play of Proposition 5. A copy of signer 1 answers a second challenge. Signer 2 is good, and signer 3 is good or corrupt."""
    hosts, name = world(net, bad=bad)
    good = [j for j in (2, 3) if j not in bad]
    if how == "known":
        for j in good:
            hosts[j].next = net.show(net.rng.bytes(64))
    r = Run(net, "batch", hosts, [1, 2, 3], name, form=form).upto(5)
    old = {j: hosts[j].last for j in good}
    W = r.first(0, b"m")
    x, W2 = twin(r.p[1]), (W + 1) % P
    if how == "stored":
        for j in good:
            hosts[j].disk["saved"].append(copy.deepcopy(r.p[j].m))
    delta, z = r.rest(W)
    x.sign2(W=W2)
    two = x.sign3(delta=delta)
    if spend:
        r.rest(r.first(1, b"n"))
    disks = reads(hosts, 1, memory, spend is not None)
    if how in ("returns", "new"):
        for j in good:
            hosts[j].next = old[j] if how == "returns" else None
            p = hosts[j].proc()
            p.start(task=r.task), p.named(**r.reply(0, j)), p.keyed(**r.reply(1, j))
            hosts[j].read(True)
    piece = over(cen(z[1] - net.strip(z[1]) - two + net.strip(two), P), challenge(b"m", W) - challenge(b"m", W2))
    return H(piece) in net.pads and wins(net, 1, (piece - net.strip(piece) + sum(lag(j, r.S, q) * d["shares"][name]["sq"] for j, d in disks.items())) % q)


def own_keys(net):
    """The coordinator gives signer 1 its own encapsulation keys and ciphertexts, and plays all peers toward it before any read."""
    hosts, name = world(net)
    r = Run(net, "batch", hosts, [1, 2, 3], name)
    dk, ek = net.pair("kem")
    net.tell(dk)
    x = r.p[1]
    r.out[1] = {1: x.named(**r.reply(0, 1), eks={2: ek, 3: ek})}
    (one, two), cts = posed(net, r, x, r.out[1][1]), made(net, hosts[1].ek)
    Ko = twin(x).keyed(**dict(one, cts=cts, Ka=NONE, Kb=BIG))
    load = onward(net, r, x, two, x.keyed(**one, cts=cts))[2]
    return wins(net, 0, whole(net, r, 1, secret(net, Ko), load, reads(hosts, 1)))


def waits(net, bad=()):
    """A copy of signer 1 takes the true ciphertexts beside uploads of the coordinator. After the reads it gives a second response of the final check, and the recorded loading is opened."""
    hosts, name = world(net, bad=bad)
    r = Run(net, "batch", hosts, [1, 2, 3], name).upto(1)
    x, sid = twin(r.p[1]), r.p[1].m["sid"]
    one, two = posed(net, r, x, r.out[1][1])
    sent = x.keyed(**dict(r.reply(1, 1), **one))
    r.upto(4)
    disks = reads(hosts, 1, wait=False)
    an, c, _ = onward(net, r, x, two, sent)
    return an is not None and wins(net, 0, whole(net, r, 1, escrow(r.out[1][1]["Ub"], r.an(1), challenge(sid, r.reply(2, 1)["pieces"]), an, c), r.out[4][1], disks))


def told(net):
    """Party 1 is told the base form, and the others session keys. True if a key is stored on which no batch passes."""
    hosts = committee(net, 3, 3, "B")
    hosts[1].disk["com"] = dict(hosts[1].disk["com"], form="")
    name = Run(net, "keygen", hosts, [1, 2, 3]).upto(4).name()
    return name and not Run(net, "batch", hosts, [1, 2, 3], name).upto(5).ok


def many(net, copies):
    """The coordinator alone opens batches across restarts, or copies after round 0 take other nonces. True if a key gets more ciphertexts than the caps of its two peers allow."""
    hosts, name = world(net, cap=4)
    for _ in range(8):
        r = Run(net, "batch", hosts, [1, 2, 3], name) if not copies or not _ else r
        for j in (2, 3):
            twin(r.p[j]).named(nonces={**r.out[0], 1: net.rng.bytes(64)})
        for h in hosts.values():
            h.procs.clear()
    return len(net.made[hosts[1].ek]) > 2 * 4


def burn(net, how=None, form="AB", old=()):
    """Tasks and nonces with no consent spend the counts. True if an honest batch or move, with all words and consents, is then refused.
    With how, others take the word, copies run on the consent of the move, or two moves are aborted first. With "locked" two moves are aborted, and both a batch and a move must be refused."""
    hosts, name = world(net, form=form, bad=old, cap=8, reserve=2)
    for _ in range(8):
        Run(net, "batch", hosts, [1, 2, 3], name).upto(1)
    move = lambda: Run(net, "move", hosts, [1, 2, 3], name, committee(net, 2, 3, form)).word()
    if how in ("aborts", "locked"):
        move().upto(1), move().upto(1)
    if how == "locked":
        return not Run(net, "batch", hosts, [1, 2, 3], name).word().upto(5).ok and not move().upto(5).ok
    r = Run(net, "batch", hosts, [1, 2, 3], name).word() if how in (None, "taken") else move()
    for j in r.S:
        if how == "taken":
            x = Run(net, "batch", hosts, [1, 2, 3], name)
            x.p[j].named(nonces={a: v if a == j else net.rng.bytes(64) for a, v in x.out[0].items()})
        for _ in range(2 * (how == "copies")):
            twin(r.p[j]).named(nonces={a: v if a == j else net.rng.bytes(64) for a, v in r.out[0].items()})
    return not (r.upto(5).ok and (r.kind == "move" or move().upto(5).ok))


def spent(net):
    """The callers give a word for each batch. True if a key gets more ciphertexts than the caps allow."""
    hosts, name = world(net, cap=4, reserve=2)
    for _ in range(8):
        Run(net, "batch", hosts, [1, 2, 3], name).word().upto(1)
    return len(net.made[hosts[1].ek]) > 2 * 4


def hurried(net, waits, race=False):
    """The nonces of a move come before the callers have given a word, or after. With race the move starts above the reserve, and a batch takes the count.
    True if the move is refused and its consents are spent."""
    hosts, name = world(net, cap=2 + race, reserve=1)
    r = Run(net, "move", hosts, [1, 2, 3], name, committee(net, 2, 3, "AB"))
    if race:
        Run(net, "batch", hosts, [1, 2, 3], name).upto(5)
    return not (r.word() if waits else r).upto(5).ok and not any(c[0] == "move" for p in r.p.values() for c in p.h.consents)


def stalls(net, old, new):
    hosts, name = world(net, form=old)
    return not Run(net, "move", hosts, [1, 2, 3], name, committee(net, 2, 3, new)).upto(5).ok


def search(net, on="tags", kind="keygen", form="A", told=None, copies=256, tries=16000):
    """Pair keys of 20 bits, at 2 of 3 with party 3 corrupt. Copies of party 1 take changed ciphertexts from 2 on one digest. The adversary tries keys at the input that most copies share.
    True if a copy then passes the echo on a tag that party 2 did not make."""
    net.bits = 20
    hosts, name = world(net, 2, 3, form, {3}) if kind != "keygen" else (committee(net, 2, 3, form, {3}), None)
    r = Run(net, kind, hosts, [1, 2, 3], name, committee(net, 2, 3, "A") if kind == "move" else None, told).upto(1)
    base, true, groups = r.p[1], r.reply(1, 1), {}
    first = twin(base)
    r.upto(2)
    k3 = r.p[3].tool(1, "tags")[0]
    for _ in range(copies):
        msg = dict(true, cts={j: net.encaps(hosts[1].ek, net.rng.bytes(32))[0] if j == 2 else c for j, c in true["cts"].items()}, origin={j: b"" for j in true["cts"]})
        x, y = twin(first), twin(first)
        out = x.keyed(**msg)
        if on == "tags":
            groups.setdefault(tail(*x.tool(2, "tags", "echo", "toss-1", 1, 2, x.m["dg"], out["piece"])[1]), []).append((out["tags"][2], x))
        else:
            Ko = y.keyed(**dict(msg, Ka=NONE, Kb=NONE))["Ko"]
            part = lambda j: y.tool(j, "prep", "prep", 1, j, y.m["dg"])[1]
            groups.setdefault(tail(*part(2)), []).append((((Ko << 41) - vals(k3, Q2, n, *part(3))) % Q2, x))
    end, group = max(groups.items(), key=lambda g: len(g[1]))
    shown = dict(group) if on == "tags" else sorted(((int(a[0]), t) for t, (a, _) in enumerate(group)))
    for v in net.rng.choice(2 ** 20, tries, replace=False):
        k, hit = int(v).to_bytes(32, "little"), None
        head = hashlib.shake_256(k + end).digest(32)
        if on == "tags":
            hit = shown.get(head)
        else:
            a = int.from_bytes(head, "little") % Q2
            for _, t in shown[max(0, bisect.bisect(shown, (a - 2 ** 104, 0))):bisect.bisect(shown, (a + 2 ** 104, 0))]:
                if all(abs(d) < 2 ** 104 for d in cen(group[t][0] - cut(hashlib.shake_256(k + end).digest(32 * n), Q2, n), Q2)):
                    hit = group[t][1]
        if hit:
            tags = {j: prf(key, 32, *hit.tool(j, "tags", "echo", "toss-1", j, 1, hit.m["dg"], r.out[2][j]["piece"])[1]) for j, key in ((2, k), (3, k3))}
            return hit.checked(**dict(r.reply(2, 1), tags={**r.hand(2, 1, "tags"), **tags})) is not None
    return False


def changed(net, mac=None, then=None, replay=False, kind="batch", restart=False):
    """A copy of signer 1, or a restart on its old string, takes ciphertexts of the coordinator, or old true ones whose strings are known. It gives: sk showed, the key showed."""
    net.mac = mac
    hosts, name = world(net)
    if replay:
        for j in (2, 3):
            hosts[j].next = net.show(net.rng.bytes(64))
        early = Run(net, "batch", hosts, [1, 2, 3], name).upto(1).reply(1, 1)
    r = Run(net, kind, hosts, [1, 2, 3], name, committee(net, 2, 3, "AB") if kind == "move" else None)
    new = {j: twin(r.p[j]) for j in r.R}
    r.upto(1)
    old, sk, kept = hosts[1].last, r.p[1].m["sk"], [twin(r.p[1]) for _ in range(3)]
    false = dict(r.reply(1, 1), Ka=NONE, Kb=BIG, **({f: early[f] for f in ("cts", "macs")} if replay else dict(cts={**r.reply(1, 1)["cts"], **made(net, hosts[1].ek)})))
    if restart:
        hosts[1].next, kept[2] = old, hosts[1].proc()
        kept[2].start(task=r.task), kept[2].named(**r.reply(0, 1))
    Ko = kept[2].keyed(**false) if then not in ("twice", "once") else None
    if then == "waits":
        one, two = posed(net, r, kept[0], r.out[1][1])
        went = kept[0].keyed(**dict(r.reply(1, 1), **one, cts=made(net, hosts[1].ek)))
    load = r.upto(2 if then == "twice" else 4).out.get(4, {}).get(1)
    disks = reads(hosts, 1, wait=False)
    if then == "waits":
        load = went and onward(net, r, kept[0], two, went)[2]
    elif then:
        for j in disks:
            hosts[j].corrupt = True
    if then == "twice":
        x = played(net, r, kept[0], r.out[1][1], 1, new)
        Ko, load = kept[1].keyed(**dict(x.reply(1, 1), Ka=NONE, Kb=BIG)), x.upto(4).out[4][1]
    if then in ("old string", "new string"):
        hosts[1].next = old if then == "old string" else None
        p = hosts[1].proc()
        hosts[1].consents.update([("move", name, r.task["new"])] * (kind == "move"))
        nonce = p.start(task=r.task)
        r.out[0] = {**r.out[0], 1: nonce}
        x = played(net, r, p, p.named(**r.reply(0, 1)), new=new)
        load = x.out[4][1]
    got = secret(net, Ko)
    if then == "once":
        x = played(net, r, kept[0], r.out[1][1], new=new)
    if then == "once" or then == "old string" and Ko is None:      # two responses on one mask
        got, load = escrow(r.out[1][1]["Ub"], *(v for y in (r, x) for v in (y.an(1), challenge(H("sid", r.task, r.out[0]), y.reply(2, 1)["pieces"])))), x.out[4][1]
    return got is not None and bool((got == sk).all()), wins(net, 0, whole(net, r, 1, got, load, disks))


def lone(net): return changed(net)[1]


def stored(net, fresh, runs=6):
    """Copies of a key generation with named origins. It gives the number of keys that party 1 stores for party 2."""
    hosts = committee(net, 2, 3, "A", {3})
    r = Run(net, "keygen", hosts, [1, 2, 3]).upto(1)
    first = twin(r.p[1])
    shares = [hosts[1].disk["shares"][r.upto(4).name()]]
    for t in range(1, runs):
        if fresh:
            for h in hosts.values():
                h.disk["shares"] = {}
            shares.append(hosts[1].disk["shares"][Run(net, "keygen", hosts, [1, 2, 3]).upto(4).name()])
        else:
            shares.append(version(net, r, first, made(net, hosts[1].ek, [2] * (t % 2))))
    assert fresh or [s is None for s in shares] == [t % 2 == 1 for t in range(runs)]
    return len({s["keys"][2] for s in shares if s})


def planted(net):
    """Single faults in the replies of a key generation. For each: no party stores, and the first refusal comes in the step of the test that is named.
    The false sum of the second Reveal is true modulo q, so C11 passes it."""
    def run(step, field, change, at):
        r, start = Run(net, "keygen", committee(net, 2, 3, "AB"), [1, 2, 3]), len(net.refused)
        true = r.reply
        r.reply = lambda k, j: dict(true(k, j), **({field: change(true(k, j)[field], j)} if k == step else {}))
        return not r.upto(4).ok and net.refused[start][1] == at
    point = lambda t: lambda dealt, j: {**dealt, 2: [(x + (u == t)) % m for u, (x, m) in enumerate(zip(dealt[2], (P, q)))]} if j == 1 else dealt
    more = lambda x, j: (x + 1) % P
    return (run("checked", "Ko", lambda x, j: x + (UPS >> 41), "proved"), run("checked", "dealt", point(0), "answered"), run("commit-seed", "y", more, "second"),
            run("commit-last", "y", lambda x, j: (x + q) % P, "closed"), run("checked", "dealt", point(1), "closed"))


def honest(T, N, S, old, new):
    def run(net):
        hosts, name = world(net, T, N, old)
        ok = True
        for form in (new, None):
            r = Run(net, "batch", hosts, S, name).upto(5)
            for a in range(ATTEMPTS):
                y = sum(r.p[j].m["left"][a][0] for j in S)
                W = r.first(a, b"m")
                ok &= bool(((sum(r.rest(W)[1].values()) % P - y - mul(challenge(b"m", W), net.key[1])) % q == 0).all())
            if form is not None:
                to = committee(net, T, N, form)
                name = Run(net, "move", hosts, S, name, to).upto(5).name()
                ok &= not any(p.m for h in hosts.values() for p in h.procs)
                hosts = to
                ok &= all(wins(net, t, x) for t, x in enumerate(held(hosts, name, list(hosts)[-T:])))
        return ok and not net.refused and not any(p.m for h in hosts.values() for p in h.procs)
    return run


def G(f, *a, **kw): return lambda net: f(net, *a, **kw)
SIDE, ON = [G(side), G(side, "move"), G(side, old={3}), G(side, "move", old={3})], [G(online), G(online, bad={3})]
ALL = SIDE + ON + [G(side, late=True), G(side, "move", late=True), G(side, late=True, old={3}), G(waits), G(waits, {3})]
TABLE = [("the hash names the variants", "the hash of a committee names the variants: a key is stored on which no batch passes", [told]),
         ("variants from the record", "variants come from the record: the key", [G(side, form=""), G(side, "move", form=""), G(online, form="")]),
         ("variants from the record", "the same: a search over the keys of copies passes an echo", [G(search, told="")] * 2),
         ("new pairs follow the new committee", "pairs with a new party follow the new committee: an honest resharing stalls", [G(stalls, "", "A"), G(stalls, "AB", "B")]),
         ("count, reserve", "the count, with the reserve: a key gets ciphertexts beyond the caps, with no consent", [G(many, False), G(many, True)]),
         ("count", "the count: the same, on words of the callers", [spent]),
         ("reserve", "the word below the reserve: tasks alone bar later batches and moves", [burn]),
         ("the word names the session", "the word names the session: another run takes it, and the honest batch is refused", [G(burn, "taken")]),
         ("each kind needs a word", "each kind needs a word: copies after round 0 run on one consent, and the honest move is refused", [G(burn, "copies")]),
         ("pairs inside S", "pairs inside S of a resharing take session keys: the key", SIDE[1::2]),
         ("number of a seed", "the number of a seed: the key, beside one corrupt new party", [G(side, "move", bad={1}), G(side, "move", bad={1}, old={3})]),
         ("keys from the record, the stored key enters", "encapsulation keys from the record, with the stored key: the key", [own_keys]),
         ("both secrets", "a session key reads both secrets: the key", SIDE + ON),
         ("the stored key enters", "the stored key: the key, from a known version after the reads", [known]),
         ("secrets stay in the session", "no secret is kept outside the memory of the session: the key, at a read of memory", [G(side, memory=True), G(online, memory=True)]),
         ("memory only", "session keys stay off the disk: the key", SIDE + ON),
         ("prep, load", "the pads prep and load read the session key: the key", SIDE),
         ("tags, load", "tags and the pad load read the session key: the key", [G(waits), G(waits, {3})]),
         ("share, online", "the pads share and online read the session key: the key", ON),
         ("load", "the pad load: the key, from one copy on changed ciphertexts in a batch", [lone]),
         ("share", "the pad share: the key, from versions under one pad", [versions, G(versions, {3})]),
         ("prep", "the pad prep: the key, in a resharing with copies of new parties", [G(masks, "true"), G(masks, "true", {3})]),
         ("tags", "tags: the same", [G(masks, "waits"), G(masks, "waits", {3})]),
         ("the end erases", "the end erases: the key, at a read of memory", [G(online, memory=True), G(side, memory=True)]),
         ("time limit", "the time limit: the key, at a read of memory", [G(online, memory=True, spend=False), G(side, memory=True), G(side, "move", memory=True)]),
         ("origin in tags", "the origin in tags: a search passes an echo", [G(search), G(search, kind="batch", form="AB")]),
         ("origin in pads", "the origin in pads: the same", [G(search, "pads"), G(search, "pads", kind="batch", form="AB")]),
         ("origin in encrypt", "the origin in Encrypt: the same", [points] * 2),
         ("origin formed", "the origin is formed: the same", [G(search), G(search, "pads")]),
         ("origin names both ciphertexts", "it names both ciphertexts: the same", [G(search), G(search, "pads")])]
MORE = ALL + [versions, G(masks, "true"), G(masks, "waits"), known, own_keys, lone]
IDLE = [(x, "the session key in %s only" % x, MORE) for x in ("online", "nonce-pad", "reveal", "check")] + [("keys from the record", "keys from the record only", MORE),
        ("origin in stored", "the origin in stored keys", [G(search), G(search, "pads"), points])]
LIMITS = [("changed ciphertexts in a batch: the key step opens, and the key stays", G(changed), (True, False)),
          ("the same from a restart on the old string", G(changed, restart=True), (True, False)),
          ("control: a MAC under the stored key", G(changed, "sid"), (False, False)),
          ("an old ciphertext on a known string, under a MAC that names no session", G(changed, "plain", replay=True), (True, False)),
          ("control: the MAC names the session", G(changed, "sid", replay=True), (False, False)),
          ("a changed ciphertext beside a branch under the true keys: the pad of this branch shows", beside, True),
          ("control: true ciphertexts", G(beside, False), False),
          ("changed ciphertexts in a resharing, with copies of new parties after the reads: the key", G(masks, "changed", {3}), True),
          ("control: true ciphertexts, where the loading of the copied signer shows and the key stays", G(masks, "true", {3}, both=True), (True, False)),
          ("control: the MAC", G(masks, "changed", {3}, "sid"), False),
          ("changed ciphertexts, then one run on the old string after the reads: the key", G(changed, then="old string"), (True, True)),
          ("control: a new string", G(changed, then="new string"), (True, False)),
          ("the same under the MAC, which refuses the changed ciphertexts: the key, from the recorded response", G(changed, "sid", then="old string"), (True, True)),
          ("the same run in a resharing, beside copies of the new parties: the key", G(changed, then="old string", kind="move"), (True, True)),
          ("control: a new string", G(changed, then="new string", kind="move"), (True, False)),
          ("changed ciphertexts, and a second copy waits on such ciphertexts until the reads: the key", G(changed, then="waits"), (True, True)),
          ("control: the MAC", G(changed, "sid", then="waits"), (False, False)),
          ("a copy takes its ciphertexts after the reads, beside a recorded response: the key", G(changed, then="once"), (True, True)),
          ("the same under the MAC: the key", G(changed, "sid", then="once"), (True, True)),
          ("two copies take their ciphertexts after the reads: the key", G(changed, then="twice"), (True, True)),
          ("the same under the MAC: the key", G(changed, "sid", then="twice"), (True, True)),
          ("both in a resharing under the MAC, beside copies of the new parties: the key", lambda net: tuple(changed(net, "sid", x, kind="move")[1] for x in ("once", "twice")), (True, True)),
          ("control: a copy that holds the true keys runs after the reads", G(side, late=True, old={3}), False),
          ("control: the same, on uploads of the coordinator", G(waits, {3}), False),
          ("two batches, each with another good signer, and early copies of the key generation after the reads: the key", cross, True),
          ("the same under the MAC: the key", G(cross, mac="sid"), True),
          ("control: true ciphertexts in the key generation", G(cross, "keygen"), False),
          ("control: true ciphertexts of both peers at the restarts", G(cross, "batch"), False),
          ("the string of the good signer has 12 bits: the key", G(guessed, 12), True),
          ("control: 60 bits", G(guessed, 60), False),
          ("the string of the good signer is known: the key", G(online, how="known", bad={3}), True),
          ("its disk holds a copy of its memory: the key", G(online, how="stored", bad={3}), True),
          ("its memory is read while the batch lives: the key", G(online, memory=True, spend=None, bad={3}), True),
          ("its string returns unseen, and its memory is read: the key", G(online, how="returns", bad={3}), True),
          ("control: a new string", G(online, how="new", bad={3}), False),
          ("as many aborted moves as the reserve: the next move is refused", G(burn, "aborts"), True),
          ("the same: neither a batch nor a move passes", G(burn, "locked"), True),
          ("control: no session keys", G(burn, "aborts", "A"), False),
          ("below the reserve the nonces come before the word: the move is refused", G(hurried, False), True),
          ("control: the coordinator waits for the callers", G(hurried, True), False),
          ("a move starts above the reserve, and a batch takes the count: the move is refused", G(hurried, False, True), True),
          ("control: a word for the move", G(hurried, True, True), False),
          ("session keys with no named origins: a search in a batch passes an echo", G(search, kind="batch", form="B"), True),
          ("control: the base form, which has one key", G(search, kind="batch", form=""), False),
          ("a move from session keys only to named origins: a search passes an echo", G(search, kind="move", form="B"), True),
          ("control: a move from both variants", G(search, kind="move", form="AB"), False),
          ("both variants, and versions with other stored keys after the reads: a search gives the key", related, True),
          ("control: one version", G(related, 1), False),
          ("named origins: keys stored for one pair, from copies on new strings", G(stored, True), 6),
          ("control: from copies on one identifier", G(stored, False), 1),
          ("control: a false key step, point modulo P, sum of each Reveal and point modulo q fail the final check, C9, C6, C6 and C11", planted, (True,) * 5),
          ("a copy on true keys stores a shifted version under the name of the true share", shifted, True),
          ("control: its list for C11 is not fitted", G(shifted, fits=("nine", "open")), False),
          ("the same on a changed ciphertext from a signer that was read, beside a true key to one that stands", G(shifted, other=2), True),
          ("control: its list for C9 is not fitted", G(shifted, other=2, fits=("list", "open")), False),
          ("control: its check shares are not fitted", G(shifted, other=2, fits=("nine", "list")), False),
          ("control: four signers, where its hidden slots reach two of the three coordinates of the first check share", G(shifted, 4, other=2), False),
          ("control: the same with signers 3 and 4 corrupt, since the name fixes the check share", G(shifted, 4, {3, 4}, 2), False),
          ("six signers, the copy at rank 0, four peers read: four lists of 16,384 changed ciphertexts fit the third coordinate, and a version is stored", sought, True),
          ("control: no search", G(sought, 0), False),
          ("four signers and true keys: a version is stored", G(shifted, 4), True),
          ("four signers, a new party of a resharing, which sends no check share, on a changed ciphertext from a signer: a version is stored", G(shifted, 4, other=2, move=True, fits=("nine", "list")), True),
          ("the same on a changed ciphertext from another new party: a version with another stored key", G(shifted, 4, other=130, move=True, fits=("nine", "list")), True),
          ("control: its lists are not fitted", G(shifted, 4, other=2, move=True, fits=()), False)]


def check(text, ok):
    print("ok  " if ok else "FAIL", text)


if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(2, 3, [1, 3], "", "A"), honest(3, 3, [1, 2, 3], "B", "AB"), honest(3, 4, [1, 2, 4], "AB", ""), honest(2, 4, [1, 2, 3], "A", "B")], World)
    for text, play, wanted in LIMITS:
        got = [play(World(seed)) for seed in range(3)]
        check("under all rules, %s: %s" % (text, [tuple(map(int, g)) if isinstance(g, tuple) else int(g) for g in got]), all(g == wanted for g in got))
    for call, which in (("seed", "first"), ("last", "second")):
        free = lambda own: sum(solve([d for _, d in own], unit(k)) is not None for k in range(3))
        print("key generation, coordinates of the %s check share that the hidden slots of each rank reach, by number of signers:" % which,
              {size: [free(reach(size, t, call, weights(b"", b""))) for t in range(size)] for size in range(2, 9)})
    print("log2 of the attempts in full batches of 17 signers that 2^38 ciphertexts bear: %.3f" % np.log2(2 ** 38 // (17 * 16) * 32))
